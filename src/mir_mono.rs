//! Stage I Concrete Trait, Const-Generic, and Protocol Newtype Monomorphizer (`mir_mono`).
//!
//! Specializes `<const FLAG: bool>`, `<const N: usize>`, `impl Trait` / GAT parameters
//! (`Lease<[u8]>`, `LeaseMut<[u8]>`, `Vector<u8>`, `ArrayVector`, `Wrapper`, `Stream`),
//! and protocol scalar wrappers into concrete `zero-check` buffer/scalar carriers.

use crate::common::lookup_scalar_meta;
use crate::perf_lint::{find_top_sym, id_at, is_id, is_sym, lex_rust_lines, skip_pair, tk, LT, TK};
use std::fmt::Write as _;

/// Concrete projection class for generic/trait/newtype protocol parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProtocolWrapperKind {
    /// Fixed-length or immutable byte/element slice lease (`Lease<[T]>`, `AsRef<[T]>`, `Wrapper`).
    ImmutableSlice,
    /// Fixed-length mutable byte/element slice lease (`LeaseMut<[T]>`, `AsMut<[T]>`).
    MutableSlice,
    /// Dynamically resizable vector/ring buffer (`Vec<T>`, `Vector<T>`, `BufStreamReader`).
    ResizableBuffer,
    /// Fixed-capacity stack vector (`ArrayVector<T, N>`, `ArrayStr<u8, N>`).
    BoundedArrayBuffer,
    /// Non-zero or newtype bounded integer (`NonZeroUsize`, `NonZeroU32`, `ShortU16`).
    BoundedScalar(&'static str, i64, i64),
    /// Opaque transport, stream, RNG, codec, or callback handle (`StreamReader`, `TlsCtx`, `Rng`).
    OpaqueTransport,
}

/// Concrete parameter specialization emitted by Stage I monomorphization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonoParamBinding {
    pub name: String,
    pub concrete_ty: String,
    pub is_resizable_buf: bool,
}

/// Summary of one monomorphized generic or `impl Trait` Rust function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonoFnSpec {
    pub fn_name: String,
    pub const_generics: Vec<(String, String, i64)>,
    pub trait_projections: Vec<MonoParamBinding>,
    pub monomorphized_sig: String,
}

struct WrapperRow {
    ident: &'static str,
    kind: ProtocolWrapperKind,
}

const WRAPPER_TABLE: &[WrapperRow] = &[
    WrapperRow { ident: "Lease", kind: ProtocolWrapperKind::ImmutableSlice },
    WrapperRow { ident: "AsRef", kind: ProtocolWrapperKind::ImmutableSlice },
    WrapperRow { ident: "Borrow", kind: ProtocolWrapperKind::ImmutableSlice },
    WrapperRow { ident: "TlsDecodeWrapper", kind: ProtocolWrapperKind::ImmutableSlice },
    WrapperRow { ident: "Wrapper", kind: ProtocolWrapperKind::ImmutableSlice },
    WrapperRow { ident: "ArrayWrapper", kind: ProtocolWrapperKind::ImmutableSlice },
    WrapperRow { ident: "LeaseMut", kind: ProtocolWrapperKind::MutableSlice },
    WrapperRow { ident: "AsMut", kind: ProtocolWrapperKind::MutableSlice },
    WrapperRow { ident: "BorrowMut", kind: ProtocolWrapperKind::MutableSlice },
    WrapperRow { ident: "MaybeUninitSlice", kind: ProtocolWrapperKind::MutableSlice },
    WrapperRow { ident: "Vec", kind: ProtocolWrapperKind::ResizableBuffer },
    WrapperRow { ident: "Vector", kind: ProtocolWrapperKind::ResizableBuffer },
    WrapperRow { ident: "VectorUsize", kind: ProtocolWrapperKind::ResizableBuffer },
    WrapperRow { ident: "BytesMut", kind: ProtocolWrapperKind::ResizableBuffer },
    WrapperRow { ident: "BufStreamReader", kind: ProtocolWrapperKind::ResizableBuffer },
    WrapperRow { ident: "ShortBoxSliceU16", kind: ProtocolWrapperKind::ResizableBuffer },
    WrapperRow { ident: "ArrayVector", kind: ProtocolWrapperKind::BoundedArrayBuffer },
    WrapperRow { ident: "ArrayVectorU8", kind: ProtocolWrapperKind::BoundedArrayBuffer },
    WrapperRow { ident: "ArrayVectorU16", kind: ProtocolWrapperKind::BoundedArrayBuffer },
    WrapperRow { ident: "ArrayVectorCopy", kind: ProtocolWrapperKind::BoundedArrayBuffer },
    WrapperRow { ident: "ArrayStr", kind: ProtocolWrapperKind::BoundedArrayBuffer },
    WrapperRow {
        ident: "NonZeroUsize",
        kind: ProtocolWrapperKind::BoundedScalar("usize", 1, i64::MAX),
    },
    WrapperRow {
        ident: "NonZeroU64",
        kind: ProtocolWrapperKind::BoundedScalar("u64", 1, i64::MAX),
    },
    WrapperRow {
        ident: "NonZeroU32",
        kind: ProtocolWrapperKind::BoundedScalar("u32", 1, 4_294_967_295),
    },
    WrapperRow {
        ident: "NonZeroU16",
        kind: ProtocolWrapperKind::BoundedScalar("u16", 1, 65_535),
    },
    WrapperRow {
        ident: "NonZeroU8",
        kind: ProtocolWrapperKind::BoundedScalar("u8", 1, 255),
    },
    WrapperRow { ident: "Stream", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "StreamReader", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "StreamWriter", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "TlsStreamReader", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "TlsStreamBridge", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "TlsCtx", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "Rng", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "CryptoRng", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "WebSocketCompression", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "WebSocketDecompression", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "IntoIterator", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "Iterator", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "FnMutFut", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "FnMut", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "FnOnce", kind: ProtocolWrapperKind::OpaqueTransport },
    WrapperRow { ident: "Fn", kind: ProtocolWrapperKind::OpaqueTransport },
];

/// Classify a Rust or `wtx` wrapper/trait identifier into its concrete verification carrier.
#[must_use]
pub fn classify_protocol_wrapper_ty(ty_name: &str) -> Option<ProtocolWrapperKind> {
    let base = ty_name.rsplit("::").next().unwrap_or(ty_name);
    WRAPPER_TABLE
        .iter()
        .find(|row| row.ident == base)
        .map(|row| row.kind)
}

/// Canonical concrete specialization value for a `const NAME: TY` generic parameter.
/// Boolean flags default to `1` (`true`) when concrete-specialized (and symbolic `[0, 1]` in IR);
/// integer capacities default to `16` (or explicit default if provided).
#[must_use]
pub fn resolve_const_generic_default(ty_name: &str, explicit_default: Option<i64>) -> Option<i64> {
    if let Some(v) = explicit_default {
        return Some(v);
    }
    if ty_name == "bool" {
        return Some(1);
    }
    let meta = lookup_scalar_meta(ty_name)?;
    Some(16i64.min(meta.hi))
}

fn find_elem_scalar_in_lt(toks: &[LT], s: usize, e: usize) -> &'static str {
    for k in s..e {
        if let Some(w) = id_at(toks, k) {
            if let Some(meta) = lookup_scalar_meta(w) {
                return meta.name;
            }
        }
    }
    "u8"
}

fn extract_const_generics_lt(
    toks: &[LT],
    gs: usize,
    ge: usize,
) -> (Vec<(String, String, i64)>, Vec<(String, ProtocolWrapperKind)>) {
    let mut consts = Vec::new();
    let mut ty_bounds = Vec::new();
    let mut k = gs + 1;
    let lim = ge.saturating_sub(1);
    while k < lim {
        let nxt = find_top_sym(toks, k, lim, ",").unwrap_or(lim);
        if is_id(toks, k, "const") {
            if let (Some(nm), Some(col)) = (id_at(toks, k + 1), find_top_sym(toks, k + 2, nxt, ":")) {
                let ty = id_at(toks, col + 1).unwrap_or("usize");
                let eq_val = find_top_sym(toks, col + 1, nxt, "=").and_then(|eq| match tk(toks, eq + 1) {
                    Some(TK::Int(v, _)) => i64::try_from(*v).ok(),
                    Some(TK::Id(b)) if b == "true" => Some(1),
                    Some(TK::Id(b)) if b == "false" => Some(0),
                    _ => None,
                });
                if let Some(val) = resolve_const_generic_default(ty, eq_val) {
                    consts.push((nm.to_string(), ty.to_string(), val));
                }
            }
        } else if let (Some(gp), Some(col)) = (id_at(toks, k), find_top_sym(toks, k + 1, nxt, ":")) {
            for p in (col + 1)..nxt {
                if let Some(tr) = id_at(toks, p).and_then(classify_protocol_wrapper_ty) {
                    ty_bounds.push((gp.to_string(), tr));
                    break;
                }
            }
        }
        k = (nxt + 1).min(lim);
    }
    (consts, ty_bounds)
}

fn scan_where_bounds_lt(
    toks: &[LT],
    ws: usize,
    we: usize,
    ty_bounds: &mut Vec<(String, ProtocolWrapperKind)>,
) {
    let mut k = ws;
    while k < we {
        let nxt = find_top_sym(toks, k, we, ",").unwrap_or(we);
        if let (Some(gp), Some(col)) = (id_at(toks, k), find_top_sym(toks, k + 1, nxt, ":")) {
            for p in (col + 1)..nxt {
                if let Some(tr) = id_at(toks, p).and_then(classify_protocol_wrapper_ty) {
                    if !ty_bounds.iter().any(|(n, _)| n == gp) {
                        ty_bounds.push((gp.to_string(), tr));
                    }
                    break;
                }
            }
        }
        k = (nxt + 1).min(we);
    }
}

fn project_param_lt(
    toks: &[LT],
    ts: usize,
    te: usize,
    ty_bounds: &[(String, ProtocolWrapperKind)],
) -> Option<(String, bool)> {
    let mut p = ts;
    let mut is_ref = false;
    let mut is_mut_ref = false;
    if is_sym(toks, p, "&") {
        is_ref = true;
        p += 1;
        if is_id(toks, p, "mut") {
            is_mut_ref = true;
            p += 1;
        }
    }
    if is_id(toks, p, "impl") {
        p += 1;
    }
    let head = id_at(toks, p)?;
    let elem = find_elem_scalar_in_lt(toks, p + 1, te);
    let kind = classify_protocol_wrapper_ty(head)
        .or_else(|| ty_bounds.iter().find(|(g, _)| g == head).map(|(_, k)| *k))?;
    match kind {
        ProtocolWrapperKind::ImmutableSlice => Some((format!("&[{elem}]"), false)),
        ProtocolWrapperKind::MutableSlice => Some((format!("&mut [{elem}]"), false)),
        ProtocolWrapperKind::ResizableBuffer | ProtocolWrapperKind::BoundedArrayBuffer => {
            let prefix = if is_mut_ref { "&mut " } else if is_ref { "&" } else { "" };
            Some((format!("{prefix}Vec<{elem}>"), true))
        }
        ProtocolWrapperKind::BoundedScalar(sty, _, _) => {
            let prefix = if is_mut_ref { "&mut " } else if is_ref { "&" } else { "" };
            Some((format!("{prefix}{sty}"), false))
        }
        ProtocolWrapperKind::OpaqueTransport => Some(("usize".to_string(), false)),
    }
}

/// Analyze and specialize generic / `impl Trait` / protocol-wrapper Rust functions into
/// concrete `MonoFnSpec` descriptors.
#[must_use]
pub fn monomorphize_rust_source(src: &str) -> Vec<MonoFnSpec> {
    let toks = lex_rust_lines(src);
    let mut specs = Vec::new();
    let mut i = 0usize;
    while i < toks.len() {
        if !is_id(&toks, i, "fn") {
            i += 1;
            continue;
        }
        let Some(fn_name) = id_at(&toks, i + 1) else {
            i += 1;
            continue;
        };
        let mut cur = i + 2;
        let (mut const_generics, mut ty_bounds) = (Vec::new(), Vec::new());
        if is_sym(&toks, cur, "<") {
            let ge = skip_pair(&toks, cur, "<", ">");
            let (cg, tb) = extract_const_generics_lt(&toks, cur, ge);
            const_generics = cg;
            ty_bounds = tb;
            cur = ge;
        }
        if !is_sym(&toks, cur, "(") {
            i += 1;
            continue;
        }
        let pe = skip_pair(&toks, cur, "(", ")");
        let mut body_pos = pe;
        while body_pos < toks.len() && !matches!(tk(&toks, body_pos), Some(TK::Sym("{" | ";"))) {
            if is_id(&toks, body_pos, "where") {
                let mut we = body_pos + 1;
                while we < toks.len() && !matches!(tk(&toks, we), Some(TK::Sym("{" | ";"))) {
                    we += 1;
                }
                scan_where_bounds_lt(&toks, body_pos + 1, we, &mut ty_bounds);
                body_pos = we;
                break;
            }
            body_pos += 1;
        }
        let mut projections = Vec::new();
        let mut rendered_params = Vec::new();
        let mut pk = cur + 1;
        let pend = pe.saturating_sub(1);
        while pk < pend {
            let nxt = find_top_sym(&toks, pk, pend, ",").unwrap_or(pend);
            if let Some(col) = find_top_sym(&toks, pk, nxt, ":") {
                let pname = id_at(&toks, col.saturating_sub(1)).unwrap_or("_");
                if let Some((cty, resizable)) = project_param_lt(&toks, col + 1, nxt, &ty_bounds) {
                    rendered_params.push(format!("{pname}: {cty}"));
                    projections.push(MonoParamBinding {
                        name: pname.to_string(),
                        concrete_ty: cty,
                        is_resizable_buf: resizable,
                    });
                } else if let Some(raw_ty) = id_at(&toks, col + 1) {
                    rendered_params.push(format!("{pname}: {raw_ty}"));
                }
            }
            pk = (nxt + 1).min(pend);
        }
        if !const_generics.is_empty() || !projections.is_empty() {
            let mut sig = String::new();
            for (cn, cty, cval) in &const_generics {
                if cty == "bool" {
                    let _ = writeln!(sig, "const {cn}: bool = {};", if *cval != 0 { "true" } else { "false" });
                } else {
                    let _ = writeln!(sig, "const {cn}: {cty} = {cval};");
                }
            }
            let _ = write!(sig, "fn {fn_name}({})", rendered_params.join(", "));
            specs.push(MonoFnSpec {
                fn_name: fn_name.to_string(),
                const_generics,
                trait_projections: projections,
                monomorphized_sig: sig,
            });
        }
        i = if is_sym(&toks, body_pos, "{") {
            skip_pair(&toks, body_pos, "{", "}")
        } else {
            body_pos + 1
        };
    }
    specs
}
