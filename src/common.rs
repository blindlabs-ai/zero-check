//! Shared constant scalar type metadata and ASCII lexical helpers.

/// Compile-time metadata for a primitive Rust scalar integer or boolean type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScalarMeta {
    pub name: &'static str,
    pub bits: u8,
    pub bytes: usize,
    pub unsigned: bool,
    pub lo: i64,
    pub hi: i64,
}

/// Canonical table of the 11 integer and boolean scalar types modeled by `zero-check`.
pub const SCALAR_METAS: [ScalarMeta; 11] = [
    ScalarMeta { name: "bool", bits: 1, bytes: 1, unsigned: true, lo: 0, hi: 1 },
    ScalarMeta { name: "u8", bits: 8, bytes: 1, unsigned: true, lo: 0, hi: 255 },
    ScalarMeta { name: "u16", bits: 16, bytes: 2, unsigned: true, lo: 0, hi: 65_535 },
    ScalarMeta { name: "u32", bits: 32, bytes: 4, unsigned: true, lo: 0, hi: 4294967295 },
    ScalarMeta { name: "u64", bits: 64, bytes: 8, unsigned: true, lo: 0, hi: i64::MAX },
    ScalarMeta { name: "usize", bits: 64, bytes: 8, unsigned: true, lo: 0, hi: i64::MAX },
    ScalarMeta { name: "i8", bits: 8, bytes: 1, unsigned: false, lo: -128, hi: 127 },
    ScalarMeta { name: "i16", bits: 16, bytes: 2, unsigned: false, lo: -32_768, hi: 32_767 },
    ScalarMeta { name: "i32", bits: 32, bytes: 4, unsigned: false, lo: -2147483648, hi: 2147483647 },
    ScalarMeta { name: "i64", bits: 64, bytes: 8, unsigned: false, lo: i64::MIN, hi: i64::MAX },
    ScalarMeta { name: "isize", bits: 64, bytes: 8, unsigned: false, lo: i64::MIN, hi: i64::MAX },
];

/// Look up compile-time scalar metadata by Rust type name.
#[must_use]
pub const fn lookup_scalar_meta(name: &str) -> Option<ScalarMeta> {
    match name.as_bytes() {
        b"bool" => Some(SCALAR_METAS[0]),
        b"u8" => Some(SCALAR_METAS[1]),
        b"u16" => Some(SCALAR_METAS[2]),
        b"u32" => Some(SCALAR_METAS[3]),
        b"u64" => Some(SCALAR_METAS[4]),
        b"usize" => Some(SCALAR_METAS[5]),
        b"i8" => Some(SCALAR_METAS[6]),
        b"i16" => Some(SCALAR_METAS[7]),
        b"i32" => Some(SCALAR_METAS[8]),
        b"i64" => Some(SCALAR_METAS[9]),
        b"isize" => Some(SCALAR_METAS[10]),
        _ => None,
    }
}

/// Returns `true` if `b` can start an ASCII Rust identifier (`[A-Za-z_]`).
/// @domain b: 0..=255
#[must_use]
pub const fn is_ident_start(b: u8) -> bool {
    let lo = b | 32;
    (lo >= 97 && lo <= 122) || b == 95
}

/// Returns `true` if `b` can continue an ASCII Rust identifier (`[A-Za-z0-9_]`).
/// @domain b: 0..=255
#[must_use]
pub const fn is_ident_continue(b: u8) -> bool {
    let lo = b | 32;
    (lo >= 97 && lo <= 122) || (b >= 48 && b <= 57) || b == 95
}

/// Strip an optional Rust integer radix prefix (`0x`/`0X`, `0b`/`0B`, `0o`/`0O`)
/// and return `(radix, digits_and_suffix)`.
#[must_use]
pub fn strip_int_radix(s: &str) -> (u32, &str) {
    if let Some(rest) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        (16, rest)
    } else if let Some(rest) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        (2, rest)
    } else if let Some(rest) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        (8, rest)
    } else {
        (10, s)
    }
}

/// Shared Rust binary operator precedence table (`1..=9`).
#[must_use]
pub(crate) fn rust_bin_prec(sym: &str) -> Option<u8> {
    match sym {
        "||" => Some(1),
        "&&" => Some(2),
        "==" | "!=" | "<" | "<=" | ">" | ">=" => Some(3),
        "|" => Some(4),
        "^" => Some(5),
        "&" => Some(6),
        "<<" | ">>" => Some(7),
        "+" | "-" => Some(8),
        "*" | "/" | "%" => Some(9),
        _ => None,
    }
}

pub(crate) fn prog_mk_bool(
    prog: &mut crate::abstract_eval::Program,
    cond: usize,
    pol: bool,
) -> usize {
    if pol {
        cond
    } else {
        let z = prog.push(crate::abstract_eval::Op::Const(0));
        prog.push(crate::abstract_eval::Op::Cmp(crate::abstract_eval::CmpKind::Eq, cond, z))
    }
}

pub(crate) fn prog_and_guard(
    prog: &mut crate::abstract_eval::Program,
    old: Option<(usize, bool)>,
    add: (usize, bool),
) -> Option<(usize, bool)> {
    let Some((g0, p0)) = old else {
        return Some(add);
    };
    let b0 = prog_mk_bool(prog, g0, p0);
    let b1 = prog_mk_bool(prog, add.0, add.1);
    let z = prog.push(crate::abstract_eval::Op::Const(0));
    Some((prog.push(crate::abstract_eval::Op::Select { cond: b0, t_val: b1, f_val: z }), true))
}

pub(crate) fn emit_int_bounds_check(
    prog: &mut crate::abstract_eval::Program,
    guard: Option<(usize, bool)>,
    val: usize,
    unsigned: bool,
    lo: i64,
    hi: i64,
) {
    use crate::abstract_eval::{CmpKind, Op};
    if !unsigned {
        let lok = prog.push(Op::Const(lo));
        let ge = prog.push_guarded(Op::Cmp(CmpKind::Ge, val, lok), guard);
        prog.push_guarded(Op::PanicIfZero(ge, 4), guard);
    }
    let hik = prog.push(Op::Const(hi));
    let le = prog.push_guarded(Op::Cmp(CmpKind::Le, val, hik), guard);
    prog.push_guarded(Op::PanicIfZero(le, 4), guard);
}

/// Deterministic work-stealing parallel indexed map over `std::thread::scope`.
/// Preserves exact input index order (`0..items.len()`) and runs inline when `items.len() <= 1`.
#[must_use]
pub fn parallel_map_indexed<T: Sync, U: Send, F: Fn(usize, &T) -> U + Sync>(
    items: &[T],
    f: F,
) -> Vec<U> {
    let n = items.len();
    if n <= 1 {
        return items.iter().enumerate().map(|(i, x)| f(i, x)).collect();
    }
    let threads = std::thread::available_parallelism()
        .map_or(4, |p| (usize::from(p) / 2).max(2))
        .min(n)
        .min(6);
    if threads <= 1 {
        return items.iter().enumerate().map(|(i, x)| f(i, x)).collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut chunks: Vec<Vec<(usize, U)>> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            handles.push(s.spawn(|| {
                let mut local = Vec::new();
                loop {
                    let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(item) = items.get(idx) else {
                        break;
                    };
                    local.push((idx, f(idx, item)));
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });
    let mut flat: Vec<(usize, U)> = Vec::with_capacity(n);
    for c in &mut chunks {
        flat.append(c);
    }
    flat.sort_by_key(|(idx, _)| *idx);
    flat.into_iter().map(|(_, u)| u).collect()
}
