//! Stage II Cache-Line Pinned `PollMealy` Coroutine Desugarer & Bounded Mealy Loop Prover.
//!
//! Enforces Cousot Cross-Yield Soundness across `.await` suspension boundaries and extracts
//! bounded synchronous/coroutine Mealy loops into `abstract_eval::Program` obligations verified
//! through `crate::verify_program` (`<= 14` GPRs / `<= 16` YMMs on x86_64 AVX2, zero OOB,
//! zero div-by-zero, zero shift overflow).

use crate::abstract_eval::{ArchProfile, CmpKind, Domain, Op, Program, VerifyError};
use crate::common::lookup_scalar_meta;
use crate::perf_lint::{
    eval_const, find_top_sym, id_at, is_id, is_sym, parse_const_array_span, skip_pair, skip_stmt,
    skip_to_lbrace, strip_lt_parens, tk, ConstMap, FnRec, LT, TK,
};
use crate::rust_fe::{RustFeOptions, RustProofReport, MAX_SYM_SLICE_LEN};
use crate::simd_fuzz::RefineConfig;
use crate::verify_program;
use std::collections::{BTreeMap, BTreeSet};

/// Maximum scalar state registers carried in a single 64-byte L1D cache-line `PollMealyFrame`.
pub const MAX_POLL_MEALY_REGS: usize = 7;

/// L1D cache line size in bytes for `PollMealyFrame<W>`.
pub const POLL_MEALY_CACHE_LINE_BYTES: usize = 64;

/// Cache-line-aligned pinned coroutine state frame (`8 + 8 * W` bytes; `64 B` at `W = 7`).
#[repr(C, align(64))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PollMealyFrame<const W: usize> {
    pub state_tag: u32,
    pub io_credit: u32,
    pub regs: [u64; W],
}

const _: () = assert!(core::mem::size_of::<PollMealyFrame<MAX_POLL_MEALY_REGS>>() == 64);
const _: () = assert!(core::mem::align_of::<PollMealyFrame<MAX_POLL_MEALY_REGS>>() == 64);

impl<const W: usize> PollMealyFrame<W> {
    /// Construct a cold-start `PollMealyFrame` at `state_tag = 0`.
    #[must_use]
    pub const fn new(io_credit: u32) -> Self {
        Self {
            state_tag: 0,
            io_credit,
            regs: [0u64; W],
        }
    }

    /// True iff `8 + 8 * W <= 64`, guaranteeing single-cache-line residency with zero heap spills.
    #[must_use]
    pub const fn fits_single_cache_line() -> bool {
        W <= MAX_POLL_MEALY_REGS
    }
}

/// Deterministic Mealy transition output of a single non-blocking `poll` step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PollStep {
    YieldIo {
        next_tag: u32,
        op_kind: u16,
        buf_len: u16,
    },
    ReadyOk {
        ret_bits: u64,
    },
    ReadyErr {
        err_code: u32,
    },
}

/// Static Cousot cross-yield summary of a desugared `async fn` `PollMealy` state machine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedCoroutineSummary {
    pub fn_name: String,
    pub segment_count: usize,
    pub await_points: usize,
    pub state_scalars: usize,
    pub frame_bytes: usize,
    pub fits_cache_line: bool,
    pub invalidated_across_yield: Vec<String>,
    pub preserved_guards: Vec<String>,
}

/// Combined coroutine summary and `verify_program` proof report for a Rust source unit.
#[derive(Clone, Debug)]
pub struct PollMealyReport {
    pub summaries: Vec<PinnedCoroutineSummary>,
    pub proof_report: RustProofReport,
}

fn collect_await_boundaries_lt(
    toks: &[LT],
    bs: usize,
    be: usize,
    mut_borrowed_at_yield: &mut BTreeSet<String>,
) -> Vec<usize> {
    let mut awaits = Vec::new();
    let mut i = bs;
    while i + 1 < be {
        if is_sym(toks, i, ".") && is_id(toks, i + 1, "await") {
            awaits.push(i);
            let look_back = bs.max(i.saturating_sub(28));
            for k in look_back..i {
                if is_sym(toks, k, "&") && is_id(toks, k + 1, "mut") {
                    let vpos = k + 2 + usize::from(is_sym(toks, k + 2, "*"));
                    if let Some(nm) = id_at(toks, vpos) {
                        mut_borrowed_at_yield.insert(nm.to_string());
                    }
                } else if is_sym(toks, k, ".")
                    && matches!(id_at(toks, k + 1), Some("clear" | "resize" | "truncate" | "read_buf"))
                    && k > bs
                {
                    if let Some(recv) = id_at(toks, k - 1) {
                        mut_borrowed_at_yield.insert(recv.to_string());
                    }
                }
            }
        }
        i += 1;
    }
    awaits
}

fn collect_guarded_vars_before(toks: &[LT], s: usize, e: usize) -> BTreeSet<String> {
    let mut guarded = BTreeSet::new();
    let mut i = s;
    while i < e {
        if is_id(toks, i, "if") {
            let hb = skip_to_lbrace(toks, i + 1, e);
            for k in (i + 1)..hb {
                if let Some(w) = id_at(toks, k) {
                    if !matches!(w, "let" | "Some" | "Ok" | "Err" | "None" | "len" | "is_empty") {
                        guarded.insert(w.to_string());
                    }
                }
            }
            i = hb + 1;
            continue;
        }
        if matches!(id_at(toks, i), Some("assert" | "debug_assert")) && is_sym(toks, i + 1, "!") {
            let pe = skip_pair(toks, i + 2, "(", ")").min(e);
            for k in (i + 3)..pe.saturating_sub(1) {
                if let Some(w) = id_at(toks, k) {
                    if !matches!(w, "len" | "is_empty") {
                        guarded.insert(w.to_string());
                    }
                }
            }
            i = pe;
            continue;
        }
        i += 1;
    }
    guarded
}

fn count_live_scalars_across_awaits(toks: &[LT], bs: usize, be: usize, awaits: &[usize]) -> usize {
    let Some(&first_await) = awaits.first() else {
        return 0;
    };
    let Some(&last_await) = awaits.last() else {
        return 0;
    };
    let mut defined_pre = BTreeSet::new();
    for k in bs..first_await {
        if is_id(toks, k, "let") {
            let vpos = k + 1 + usize::from(is_id(toks, k + 1, "mut"));
            if let Some(nm) = id_at(toks, vpos) {
                if nm != "_" {
                    defined_pre.insert(nm);
                }
            }
        }
    }
    let mut live_post = BTreeSet::new();
    for k in (last_await + 2)..be {
        if let Some(nm) = id_at(toks, k) {
            if defined_pre.contains(nm) {
                live_post.insert(nm);
            }
        }
    }
    live_post.len()
}

/// Summarize all `async fn` coroutines in `src` into `PinnedCoroutineSummary` records and
/// formally verify every function and cross-yield obligation through `rust_fe` + `verify_program`.
#[must_use]
pub fn verify_poll_mealy_source(
    file: &str,
    src: &str,
    profile: ArchProfile,
    cfg: RefineConfig,
    opts: RustFeOptions,
) -> PollMealyReport {
    let files = [(file.to_string(), src.to_string())];
    let (all_toks, _, col) = crate::perf_lint::collect_crate_items(&files, opts.skip_cfg_test);
    let toks = all_toks.first().map_or(&[][..], Vec::as_slice);
    let mut summaries = Vec::new();

    for f in col.fns {
        let pre_start = f.sig.0.saturating_sub(6);
        let is_async = (pre_start..f.sig.0).any(|k| is_id(toks, k, "async"));
        if !is_async {
            continue;
        }
        let mut invalidated_set = BTreeSet::new();
        let awaits = collect_await_boundaries_lt(toks, f.body.0, f.body.1, &mut invalidated_set);
        let first_cut = awaits.first().copied().unwrap_or(f.body.1);
        let guarded_pre = collect_guarded_vars_before(toks, f.body.0, first_cut);
        let preserved_guards: Vec<String> = guarded_pre
            .into_iter()
            .filter(|v| !invalidated_set.contains(v))
            .collect();
        let invalidated_across_yield: Vec<String> = invalidated_set.into_iter().collect();
        let state_scalars = count_live_scalars_across_awaits(toks, f.body.0, f.body.1, &awaits);
        let raw_bytes = 8usize.saturating_add(state_scalars.saturating_mul(8));
        let frame_bytes = raw_bytes.div_ceil(POLL_MEALY_CACHE_LINE_BYTES) * POLL_MEALY_CACHE_LINE_BYTES;
        summaries.push(PinnedCoroutineSummary {
            fn_name: f.full_name,
            segment_count: awaits.len() + 1,
            await_points: awaits.len(),
            state_scalars,
            frame_bytes,
            fits_cache_line: state_scalars <= MAX_POLL_MEALY_REGS,
            invalidated_across_yield,
            preserved_guards,
        });
    }

    let proof_report = crate::rust_fe::verify_rust_functions_mono(file, src, profile, cfg, opts);
    PollMealyReport {
        summaries,
        proof_report,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MealyTy {
    Int { bits: u8, unsigned: bool, lo: i64, hi: i64 },
    Float,
}

impl MealyTy {
    fn from_name(name: &str) -> Option<Self> {
        if let Some(m) = lookup_scalar_meta(name) {
            return Some(Self::Int { bits: m.bits, unsigned: m.unsigned, lo: m.lo, hi: m.hi });
        }
        matches!(name, "f32" | "f64" | "u128" | "i128").then(|| {
            if matches!(name, "f32" | "f64") {
                Self::Float
            } else if name == "u128" {
                Self::Int { bits: 64, unsigned: true, lo: 0, hi: i64::MAX }
            } else {
                Self::Int { bits: 64, unsigned: false, lo: i64::MIN, hi: i64::MAX }
            }
        })
    }

    fn domain(self) -> Domain {
        match self {
            Self::Int { lo, hi, .. } => Domain::range(lo, hi),
            Self::Float => Domain::range(-1_048_576, 1_048_576),
        }
    }

    fn is_unsigned(self) -> bool {
        matches!(self, Self::Int { unsigned: true, .. })
    }

    fn is_float(self) -> bool {
        matches!(self, Self::Float)
    }
}

#[derive(Clone, Copy, Debug)]
enum BufLen {
    Fixed(usize),
    Fixed2D(usize, usize),
    Sym(usize),
}

#[derive(Clone, Copy, Debug)]
struct MealyBuf {
    id: u8,
    len: BufLen,
    elem: MealyTy,
    mutable: bool,
}

#[derive(Clone, Copy, Debug)]
enum MealyPay {
    Scalar(usize, Option<MealyTy>),
    Buf(MealyBuf),
    Unit,
}

#[derive(Clone, Copy, Debug)]
enum MealyVal {
    Pay(MealyPay),
    Opt { is_some: usize, payload: MealyPay },
    Tuple([MealyPay; 8], u8),
}

impl MealyVal {
    const fn scalar(id: usize, ty: Option<MealyTy>) -> Self {
        Self::Pay(MealyPay::Scalar(id, ty))
    }

    const fn buf(mb: MealyBuf) -> Self {
        Self::Pay(MealyPay::Buf(mb))
    }

    const fn unit() -> Self {
        Self::Pay(MealyPay::Unit)
    }

    const fn opt(is_some: usize, payload: MealyPay) -> Self {
        Self::Opt { is_some, payload }
    }

    fn tuple2(a: MealyPay, b: MealyPay) -> Self {
        let mut arr = [MealyPay::Unit; 8];
        arr[0] = a;
        arr[1] = b;
        Self::Tuple(arr, 2)
    }

    const fn as_pay(self) -> MealyPay {
        match self {
            Self::Pay(p) | Self::Opt { payload: p, .. } => p,
            Self::Tuple(..) => MealyPay::Unit,
        }
    }
}

struct MealyLower<'a> {
    toks: &'a [LT],
    consts: &'a ConstMap,
    arr_consts: &'a BTreeMap<String, usize>,
    ctor_arrs: &'a BTreeMap<(String, usize), usize>,
    self_short: &'a str,
    proven_callees: &'a BTreeSet<String>,
    unverified_fns: &'a BTreeSet<String>,
    prog: Program,
    vars: BTreeMap<&'a str, MealyVal>,
    field_bufs: BTreeMap<(&'a str, &'a str), MealyBuf>,
    field_scalars: BTreeMap<(&'a str, &'a str), (usize, MealyTy)>,
    scratch_arrs: Vec<(usize, MealyTy, MealyBuf)>,
    resized: BTreeSet<&'a str>,
    stores: Vec<usize>,
    cur_guard: Option<(usize, bool)>,
    next_region: u16,
    depth: u8,
    cur_line: usize,
    node_lines: Vec<usize>,
    fail_span: Option<(usize, usize, &'static str)>,
}

impl<'a> MealyLower<'a> {
    fn set_line(&mut self, pos: usize) {
        let prev = self.cur_line;
        self.node_lines.resize(self.prog.nodes.len(), prev);
        self.cur_line = crate::perf_lint::line_at(self.toks, pos, prev);
    }

    fn field_key_at(&self, pos: usize) -> Option<&'a str> {
        match tk(self.toks, pos)? {
            TK::Id(w) => Some(w.as_str()),
            TK::Int(0, None) => Some("0"),
            TK::Int(1, None) => Some("1"),
            TK::Int(2, None) => Some("2"),
            TK::Int(3, None) => Some("3"),
            _ => None,
        }
    }

    fn is_vec_init(&self, rs: usize, re: usize) -> bool {
        let (rs, re) = strip_lt_parens(self.toks, rs, re);
        (is_id(self.toks, rs, "Vec") && is_sym(self.toks, rs + 1, "::"))
            || find_collect_dot_pos(self.toks, rs, re).is_some()
            || (rs..re).any(|k| {
                (is_id(self.toks, k, "vec") && is_sym(self.toks, k + 1, "!"))
                    || (is_sym(self.toks, k, ".") && matches!(id_at(self.toks, k + 1), Some("to_vec" | "clone")))
            })
    }
    fn push_g(&mut self, op: Op<usize>) -> usize {
        self.prog.push_guarded(op, self.cur_guard)
    }

    fn and_guard(&mut self, old: Option<(usize, bool)>, add: (usize, bool)) -> Option<(usize, bool)> {
        crate::common::prog_and_guard(&mut self.prog, old, add)
    }

    fn alloc_buf(&mut self, name: &str, len: BufLen, elem: MealyTy, mutable: bool) -> MealyBuf {
        let reg = self.next_region;
        self.next_region = self.next_region.saturating_add(1);
        let cap = match len {
            BufLen::Fixed(n) => n.max(1),
            BufLen::Fixed2D(r, c) => r.saturating_mul(c).max(1).min(MAX_SYM_SLICE_LEN),
            BufLen::Sym(_) => MAX_SYM_SLICE_LEN,
        };
        let id = self.prog.add_buf(name, cap, mutable, reg, 0, elem.domain());
        MealyBuf { id, len, elem, mutable }
    }

    fn buf_len_node(&mut self, mb: MealyBuf) -> usize {
        match mb.len {
            BufLen::Fixed(n) | BufLen::Fixed2D(n, _) => self.prog.push(Op::Const(n as i64)),
            BufLen::Sym(ln) => ln,
        }
    }

    fn check_idx(&mut self, mb: MealyBuf, idx: usize, ity: Option<MealyTy>) -> usize {
        if !ity.is_some_and(MealyTy::is_unsigned) {
            let z = self.prog.push(Op::Const(0));
            let ge = self.push_g(Op::Cmp(CmpKind::Ge, idx, z));
            self.push_g(Op::PanicIfZero(ge, 2));
        }
        match mb.len {
            BufLen::Fixed(n) | BufLen::Fixed2D(n, _) => self.push_g(Op::BoundsCheck { idx, limit: n }),
            BufLen::Sym(ln) => self.push_g(Op::DynBoundsCheck(idx, ln)),
        }
    }

    fn resolve_atom_buf(&mut self, s: usize) -> Option<MealyBuf> {
        if is_sym(self.toks, s, "@") {
            let ln = self.prog.add_named_param("__bslit_len", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            return Some(self.alloc_buf("__bslit", BufLen::Sym(ln), MealyTy::from_name("u8")?, false));
        }
        let nm = id_at(self.toks, s)?;
        if let Some(&MealyVal::Pay(MealyPay::Buf(mb))) = self.vars.get(nm) {
            return Some(mb);
        }
        let &len = self.arr_consts.get(nm)?;
        let mb = self.alloc_buf(nm, BufLen::Fixed(len), MealyTy::from_name("u8")?, false);
        self.vars.insert(nm, MealyVal::buf(mb));
        Some(mb)
    }

    fn resolve_buf_expr(&mut self, s: usize, e: usize) -> Option<MealyBuf> {
        self.resolve_buf_expr_mode(s, e, true)
    }

    fn resolve_buf_expr_mode(&mut self, s: usize, e: usize, create_field_buf: bool) -> Option<MealyBuf> {
        let (mut s, e) = strip_lt_parens(self.toks, s, e);
        while s < e && (is_sym(self.toks, s, "&") || is_id(self.toks, s, "mut") || is_sym(self.toks, s, "*")) {
            s += 1;
        }
        if s >= e {
            return None;
        }
        if e == s + 1 {
            return self.resolve_atom_buf(s);
        }
        if is_sym(self.toks, s, "[") && skip_pair(self.toks, s, "[", "]") == e {
            if let Some(MealyVal::Pay(MealyPay::Buf(mb))) = self.eval_array_lit(s, e) {
                return Some(mb);
            }
        }
        if e == s + 3 && is_sym(self.toks, s + 1, ".") {
            let (obj, fld) = (id_at(self.toks, s)?, self.field_key_at(s + 2)?);
            if let Some(&MealyVal::Tuple(xs, cnt)) = self.vars.get(obj) {
                if let Some(idx) = fld.bytes().next().and_then(|b| b.checked_sub(b'0')).filter(|&i| fld.len() == 1 && i < cnt) {
                    return match xs[usize::from(idx)] {
                        MealyPay::Buf(mb) => Some(mb),
                        _ => None,
                    };
                }
            }
            if let Some(&mb) = self.field_bufs.get(&(obj, fld)) {
                return Some(mb);
            }
            if !create_field_buf {
                return None;
            }
            let usize_ty = MealyTy::from_name("usize")?;
            let ln = self.prog.add_named_param("__fld_slen", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            let mb = self.alloc_buf(fld, BufLen::Sym(ln), usize_ty, false);
            self.field_bufs.insert((obj, fld), mb);
            return Some(mb);
        }
        if let Some(lb) = find_closing_delim_open(self.toks, s, e, "[", "]") {
            let base = self.resolve_buf_expr(s, lb)?;
            return self.eval_subslice_or_row(base, lb + 1, e - 1);
        }
        if e >= s + 4 && is_sym(self.toks, e - 1, ")") {
            return self.resolve_buf_adapter(s, e);
        }
        None
    }

    fn resolve_buf_adapter(&mut self, s: usize, e: usize) -> Option<MealyBuf> {
        for k in (s..e).rev() {
            if !is_sym(self.toks, k, ".") || skip_pair(self.toks, k + 2, "(", ")") != e {
                continue;
            }
            let m = id_at(self.toks, k + 1)?;
            if matches!(
                m,
                "as_slice" | "as_bytes" | "as_mut_slice" | "lease" | "lease_mut" | "iter" | "iter_mut" | "into_iter" | "copied" | "cloned" | "rev"
            ) {
                return self.resolve_buf_expr(s, k);
            }
            if matches!(m, "to_le_bytes" | "to_be_bytes" | "to_ne_bytes") && k + 3 == e {
                let (_, sty) = self.eval_scalar(s, k)?;
                let n = match sty {
                    Some(MealyTy::Int { bits, .. }) if bits >= 8 => usize::from(bits / 8),
                    _ => 4,
                };
                let u8_ty = MealyTy::from_name("u8")?;
                return Some(self.reuse_or_alloc_scratch_arr("__le_bytes", n, u8_ty));
            }
        }
        None
    }

    fn eval_subslice_or_row(&mut self, base: MealyBuf, is_: usize, ie: usize) -> Option<MealyBuf> {
        let dot = find_top_sym(self.toks, is_, ie, "..=").or_else(|| find_top_sym(self.toks, is_, ie, ".."));
        if let Some(dp) = dot {
            let inc = is_sym(self.toks, dp, "..=");
            let len_n = self.buf_len_node(base);
            let lo = if dp == is_ {
                self.prog.push(Op::Const(0))
            } else {
                let (l, lty) = self.eval_scalar(is_, dp)?;
                if !lty.is_some_and(MealyTy::is_unsigned) {
                    let z = self.prog.push(Op::Const(0));
                    let ge = self.push_g(Op::Cmp(CmpKind::Ge, l, z));
                    self.push_g(Op::PanicIfZero(ge, 2));
                }
                l
            };
            let hi = if dp + 1 == ie && !inc {
                len_n
            } else {
                let (h, _) = self.eval_scalar(dp + 1, ie)?;
                if inc {
                    let one = self.prog.push(Op::Const(1));
                    self.push_g(Op::WrapAdd(h, one))
                } else {
                    h
                }
            };
            let le1 = self.push_g(Op::Cmp(CmpKind::Le, lo, hi));
            let le2 = self.push_g(Op::Cmp(CmpKind::Le, hi, len_n));
            self.push_g(Op::PanicIfZero(le1, 2));
            self.push_g(Op::PanicIfZero(le2, 2));
            let sub_len = self.push_g(Op::WrapSub(hi, lo));
            return Some(MealyBuf { len: BufLen::Sym(sub_len), ..base });
        }
        if let BufLen::Fixed2D(rows, cols) = base.len {
            let (r, rty) = self.eval_scalar(is_, ie)?;
            let _ = self.check_idx(MealyBuf { len: BufLen::Fixed(rows), ..base }, r, rty);
            return Some(MealyBuf { len: BufLen::Fixed(cols), ..base });
        }
        None
    }

    fn eval_scalar(&mut self, s: usize, e: usize) -> Option<(usize, Option<MealyTy>)> {
        match self.eval_val(s, e)? {
            MealyVal::Pay(MealyPay::Scalar(id, ty)) => Some((id, ty)),
            _ => None,
        }
    }
}

fn find_closing_delim_open(toks: &[LT], s: usize, e: usize, open: &str, close: &str) -> Option<usize> {
    if !is_sym(toks, e.saturating_sub(1), close) {
        return None;
    }
    let (mut pos, mut d) = (e - 1, 1usize);
    while pos > s && d > 0 {
        pos -= 1;
        if is_sym(toks, pos, close) {
            d += 1;
        } else if is_sym(toks, pos, open) {
            d -= 1;
        }
    }
    (d == 0 && pos > s).then_some(pos)
}

fn span_has_hazard_tok(toks: &[LT], s: usize, e: usize) -> bool {
    (s..e).any(|k| {
        matches!(tk(toks, k), Some(TK::Sym("[" | "/" | "%" | "/=" | "%=" | "<<" | ">>" | "<<=" | ">>=")))
            || matches!(
                id_at(toks, k),
                Some("unwrap" | "expect" | "panic" | "todo" | "unimplemented" | "unreachable" | "swap_remove" | "remove" | "copy_from_slice" | "split_at" | "split_at_mut")
            )
    })
}

fn is_unary_prefix_pos(toks: &[LT], s: usize, k: usize, sym: &str) -> bool {
    if !matches!(sym, "-" | "&" | "*") {
        return false;
    }
    if k == s {
        return true;
    }
    matches!(
        tk(toks, k.saturating_sub(1)),
        Some(TK::Sym("+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "&" | "|" | "^" | "<<" | ">>" | "="))
    )
}

fn find_lowest_prec_op(toks: &[LT], s: usize, e: usize) -> Option<(usize, &'static str, u8)> {
    if matches!(tk(toks, s), Some(TK::Sym("|" | "||"))) {
        return None;
    }
    let mut best: Option<(usize, &'static str, u8)> = None;
    let mut d = 0usize;
    for k in s..e {
        match tk(toks, k) {
            Some(TK::Sym("(" | "[" | "{")) => d += 1,
            Some(TK::Sym(")" | "]" | "}")) => d = d.saturating_sub(1),
            Some(TK::Sym(sym)) if d == 0 && !is_unary_prefix_pos(toks, s, k, sym) => {
                if let Some(p) = crate::common::rust_bin_prec(sym) {
                    if best.is_none_or(|(_, _, bp)| p <= bp) {
                        best = Some((k, *sym, p));
                    }
                }
            }
            _ => {}
        }
    }
    best
}

impl<'a> MealyLower<'a> {
    fn emit_narrow_check(&mut self, val: usize, ty: Option<MealyTy>) {
        if let Some(MealyTy::Int { bits, unsigned, lo, hi }) = ty {
            if bits > 1 && bits < 64 {
                crate::common::emit_int_bounds_check(&mut self.prog, self.cur_guard, val, unsigned, lo, hi);
            }
        }
    }

    fn apply_shift_bin(
        &mut self,
        op: &str,
        (l, lt): (usize, Option<MealyTy>),
        r: usize,
    ) -> MealyVal {
        let bits = match lt {
            Some(MealyTy::Int { bits, .. }) if bits > 1 => usize::from(bits),
            _ => 64,
        };
        let r_chk = if bits < 64 {
            self.push_g(Op::BoundsCheck { idx: r, limit: bits })
        } else {
            r
        };
        let res = match self.prog.nodes.get(r).copied() {
            Some(Op::Const(cv)) if cv >= 0 && (cv as usize) < bits => {
                self.push_g(if op == "<<" { Op::Shl(l, cv as u8) } else { Op::Shr(l, cv as u8) })
            }
            _ => self.push_g(if op == "<<" { Op::ShlVar(l, r_chk) } else { Op::ShrVar(l, r_chk) }),
        };
        MealyVal::scalar(res, lt)
    }

    fn apply_bin(
        &mut self,
        op: &str,
        (l, lt): (usize, Option<MealyTy>),
        (r, rt): (usize, Option<MealyTy>),
    ) -> Option<MealyVal> {
        let ty = lt.or(rt);
        let is_flt = ty.is_some_and(MealyTy::is_float);
        match op {
            "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let ck = match op {
                    "==" => CmpKind::Eq,
                    "!=" => CmpKind::Ne,
                    "<" => CmpKind::Lt,
                    "<=" => CmpKind::Le,
                    ">" => CmpKind::Gt,
                    _ => CmpKind::Ge,
                };
                Some(MealyVal::scalar(self.push_g(Op::Cmp(ck, l, r)), MealyTy::from_name("bool")))
            }
            "|" | "^" | "&" => {
                let n = match op {
                    "|" => Op::BitOr(l, r),
                    "^" => Op::BitXor(l, r),
                    _ => Op::BitAnd(l, r),
                };
                Some(MealyVal::scalar(self.push_g(n), ty))
            }
            "+" => Some(MealyVal::scalar(self.push_g(Op::WrapAdd(l, r)), ty)),
            "*" => Some(MealyVal::scalar(self.push_g(Op::WrapMul(l, r)), ty)),
            "-" => {
                if !is_flt && ty.is_some_and(MealyTy::is_unsigned) {
                    let ge = self.push_g(Op::Cmp(CmpKind::Ge, l, r));
                    self.push_g(Op::PanicIfZero(ge, 4));
                }
                Some(MealyVal::scalar(self.push_g(Op::WrapSub(l, r)), ty))
            }
            "/" | "%" => {
                if is_flt {
                    return Some(MealyVal::scalar(self.push_g(Op::WrapAdd(l, r)), ty));
                }
                let res = self.push_g(if op == "/" { Op::Div(l, r) } else { Op::Rem(l, r) });
                if op == "/" && matches!(ty, Some(MealyTy::Int { unsigned: false, .. })) {
                    self.emit_narrow_check(res, ty);
                }
                Some(MealyVal::scalar(res, ty))
            }
            "<<" | ">>" => Some(self.apply_shift_bin(op, (l, lt), r)),
            _ => None,
        }
    }

    fn eval_call_args(&mut self, lp: usize, rp: usize) -> Option<usize> {
        let mut k = lp + 1;
        let lim = rp.saturating_sub(1);
        let mut acc: Option<usize> = None;
        while k < lim {
            let nxt = find_top_sym(self.toks, k, lim, ",").unwrap_or(lim);
            if nxt > k {
                acc = self.eval_one_arg(k, nxt, acc)?;
            }
            k = (nxt + 1).min(lim);
        }
        Some(acc.unwrap_or_else(|| self.prog.push(Op::Const(0))))
    }

    fn eval_one_arg(&mut self, k: usize, nxt: usize, acc: Option<usize>) -> Option<Option<usize>> {
        if let Some((id, _)) = self.eval_scalar(k, nxt) {
            let combined = match acc {
                Some(prev) => self.push_g(Op::WrapAdd(prev, id)),
                None => id,
            };
            return Some(Some(combined));
        }
        if self.resolve_buf_expr(k, nxt).is_some() || self.eval_val(k, nxt).is_some() {
            return Some(acc);
        }
        if span_has_hazard_tok(self.toks, k, nxt) {
            return None;
        }
        Some(acc)
    }

    fn eval_buf_method(&mut self, mb: MealyBuf, m: &str, a_s: usize, a_e: usize) -> Option<MealyVal> {
        match m {
            "len" if a_s == a_e => Some(MealyVal::scalar(self.buf_len_node(mb), MealyTy::from_name("usize"))),
            "is_empty" if a_s == a_e => {
                let ln = self.buf_len_node(mb);
                let z = self.prog.push(Op::Const(0));
                Some(MealyVal::scalar(self.push_g(Op::Cmp(CmpKind::Eq, ln, z)), MealyTy::from_name("bool")))
            }
            "get" | "get_mut" => self.eval_buf_get(mb, a_s, a_e),
            "first" | "last" if a_s == a_e => {
                let ln = self.buf_len_node(mb);
                let z = self.prog.push(Op::Const(0));
                let ok = self.push_g(Op::Cmp(CmpKind::Gt, ln, z));
                let pay = self.prog.add_named_param("__elem", mb.elem.domain());
                Some(MealyVal::opt(ok, MealyPay::Scalar(pay, Some(mb.elem))))
            }
            "swap_remove" | "remove" => {
                let (idx, ity) = self.eval_scalar(a_s, a_e)?;
                let ci = self.check_idx(mb, idx, ity);
                Some(MealyVal::scalar(self.push_g(Op::Load { buf: mb.id, idx: ci }), Some(mb.elem)))
            }
            "copy_from_slice" => {
                let src_b = self.resolve_buf_expr(a_s, a_e)?;
                let dl = self.buf_len_node(mb);
                let sln = self.buf_len_node(src_b);
                let eq = self.push_g(Op::Cmp(CmpKind::Eq, dl, sln));
                self.push_g(Op::PanicIfZero(eq, 2));
                Some(MealyVal::unit())
            }
            "pop" if a_s == a_e => {
                let ok = self.prog.add_named_param("__pop_ok", Domain::range(0, 1));
                let pay = self.prog.add_named_param("__pop_v", mb.elem.domain());
                Some(MealyVal::opt(ok, MealyPay::Scalar(pay, Some(mb.elem))))
            }
            "try_into" if a_s == a_e => {
                let ok = self.prog.add_named_param("__buf_try_ok", Domain::range(0, 1));
                Some(MealyVal::opt(ok, MealyPay::Buf(mb)))
            }
            "fill" => {
                let _ = self.eval_val(a_s, a_e)?;
                Some(MealyVal::unit())
            }
            "push" | "clear" | "truncate" | "resize" | "extend" | "extend_from_slice" => {
                let _ = self.eval_call_args(a_s.saturating_sub(1), a_e + 1)?;
                Some(MealyVal::unit())
            }
            "contains" => {
                let _ = self.eval_val(a_s, a_e)?;
                let b = self.prog.add_named_param("__buf_has", Domain::range(0, 1));
                Some(MealyVal::scalar(b, MealyTy::from_name("bool")))
            }
            "clone" | "to_vec" if a_s == a_e => {
                Some(MealyVal::buf(self.alloc_buf("__vec_clone", mb.len, mb.elem, true)))
            }
            _ => None,
        }
    }

    fn eval_buf_get(&mut self, mb: MealyBuf, a_s: usize, a_e: usize) -> Option<MealyVal> {
        let dot_r = find_top_sym(self.toks, a_s, a_e, "..=").or_else(|| find_top_sym(self.toks, a_s, a_e, ".."));
        if let Some(dp) = dot_r {
            let inc = is_sym(self.toks, dp, "..=");
            let ln = self.buf_len_node(mb);
            let lo = if dp == a_s { self.prog.push(Op::Const(0)) } else { self.eval_scalar(a_s, dp)?.0 };
            let hi = if dp + 1 == a_e && !inc {
                ln
            } else {
                let (h, _) = self.eval_scalar(dp + 1, a_e)?;
                if inc {
                    let one = self.prog.push(Op::Const(1));
                    self.push_g(Op::WrapAdd(h, one))
                } else {
                    h
                }
            };
            let z = self.prog.push(Op::Const(0));
            let g0 = self.push_g(Op::Cmp(CmpKind::Ge, lo, z));
            let g1 = self.push_g(Op::Cmp(CmpKind::Le, lo, hi));
            let g2 = self.push_g(Op::Cmp(CmpKind::Le, hi, ln));
            let g01 = self.push_g(Op::Select { cond: g0, t_val: g1, f_val: z });
            let ok = self.push_g(Op::Select { cond: g01, t_val: g2, f_val: z });
            let sub_ln = self.push_g(Op::WrapSub(hi, lo));
            return Some(MealyVal::opt(ok, MealyPay::Buf(MealyBuf { len: BufLen::Sym(sub_ln), ..mb })));
        }
        let (idx, ity) = self.eval_scalar(a_s, a_e)?;
        let ln = self.buf_len_node(mb);
        let ok = self.push_g(Op::Cmp(CmpKind::Lt, idx, ln));
        let old_g = self.cur_guard;
        self.cur_guard = self.and_guard(old_g, (ok, true));
        let ci = self.check_idx(mb, idx, ity);
        let ld = self.push_g(Op::Load { buf: mb.id, idx: ci });
        self.cur_guard = old_g;
        Some(MealyVal::opt(ok, MealyPay::Scalar(ld, Some(mb.elem))))
    }

    fn eval_opt_method(&mut self, is_some: usize, payload: MealyPay, m: &str, a_s: usize, a_e: usize) -> Option<MealyVal> {
        match m {
            "unwrap" | "expect" => {
                self.push_g(Op::PanicIfZero(is_some, 1));
                Some(MealyVal::Pay(payload))
            }
            "unwrap_or" => {
                let def = self.eval_val(a_s, a_e)?.as_pay();
                self.select_pay(is_some, payload, def).map(MealyVal::Pay)
            }
            "unwrap_or_default" if a_s == a_e => {
                let z = self.prog.push(Op::Const(0));
                let def = match payload {
                    MealyPay::Scalar(_, ty) => MealyPay::Scalar(z, ty),
                    MealyPay::Buf(mb) => MealyPay::Buf(MealyBuf { len: BufLen::Sym(z), ..mb }),
                    MealyPay::Unit => return None,
                };
                self.select_pay(is_some, payload, def).map(MealyVal::Pay)
            }
            "copied" | "cloned" if a_s == a_e => Some(MealyVal::opt(is_some, payload)),
            "is_some" | "is_ok" if a_s == a_e => Some(MealyVal::scalar(is_some, MealyTy::from_name("bool"))),
            "is_none" | "is_err" if a_s == a_e => {
                let z = self.prog.push(Op::Const(0));
                Some(MealyVal::scalar(self.push_g(Op::Cmp(CmpKind::Eq, is_some, z)), MealyTy::from_name("bool")))
            }
            "and_then" | "map" | "or_else" => {
                let _ = self.eval_val(a_s, a_e)?;
                let ok2 = self.prog.add_named_param("__opt_comb", Domain::range(0, 1));
                Some(MealyVal::opt(ok2, payload))
            }
            "is_some_and" | "is_ok_and" => {
                let _ = self.eval_val(a_s, a_e)?;
                let b = self.prog.add_named_param("__opt_pred", Domain::range(0, 1));
                Some(MealyVal::scalar(b, MealyTy::from_name("bool")))
            }
            "map_or" | "map_or_else" => {
                let _ = self.eval_call_args(a_s.saturating_sub(1), a_e + 1)?;
                let v = self.prog.add_named_param("__opt_map_or", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
                Some(MealyVal::scalar(v, None))
            }
            _ => None,
        }
    }

    fn select_pay(&mut self, cond: usize, t_pay: MealyPay, f_pay: MealyPay) -> Option<MealyPay> {
        match (t_pay, f_pay) {
            (MealyPay::Scalar(a, ta), MealyPay::Scalar(b, tb)) => Some(MealyPay::Scalar(
                self.push_g(Op::Select { cond, t_val: a, f_val: b }),
                ta.or(tb),
            )),
            (MealyPay::Buf(ba), MealyPay::Buf(bb)) => {
                let la = self.buf_len_node(ba);
                let lb = self.buf_len_node(bb);
                let ml = self.push_g(Op::Select { cond, t_val: la, f_val: lb });
                Some(MealyPay::Buf(MealyBuf { len: BufLen::Sym(ml), ..ba }))
            }
            (MealyPay::Unit, MealyPay::Unit) => Some(MealyPay::Unit),
            _ => None,
        }
    }

    fn eval_scalar_method(&mut self, base: usize, bty: Option<MealyTy>, m: &str, a_s: usize, a_e: usize) -> Option<MealyVal> {
        match m {
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "saturating_add" | "saturating_sub" => {
                let (r, rt) = self.eval_scalar(a_s, a_e)?;
                let op = if m.ends_with("add") {
                    Op::WrapAdd(base, r)
                } else if m.ends_with("sub") {
                    Op::WrapSub(base, r)
                } else {
                    Op::WrapMul(base, r)
                };
                Some(MealyVal::scalar(self.push_g(op), bty.or(rt)))
            }
            "wrapping_shl" | "wrapping_shr" => {
                let (r, _) = self.eval_scalar(a_s, a_e)?;
                let mask = self.prog.push(Op::Const(63));
                let s = self.push_g(Op::BitAnd(r, mask));
                let op = if m == "wrapping_shl" { Op::ShlVar(base, s) } else { Op::ShrVar(base, s) };
                Some(MealyVal::scalar(self.push_g(op), bty))
            }
            "min" | "max" => {
                let (r, rt) = self.eval_scalar(a_s, a_e)?;
                let cmp = self.push_g(Op::Cmp(if m == "min" { CmpKind::Lt } else { CmpKind::Gt }, base, r));
                Some(MealyVal::scalar(self.push_g(Op::Select { cond: cmp, t_val: base, f_val: r }), bty.or(rt)))
            }
            "div_ceil" => {
                let (r, rt) = self.eval_scalar(a_s, a_e)?;
                let one = self.prog.push(Op::Const(1));
                let rm1 = self.push_g(Op::WrapSub(r, one));
                let num = self.push_g(Op::WrapAdd(base, rm1));
                Some(MealyVal::scalar(self.push_g(Op::Div(num, r)), bty.or(rt)))
            }
            "trailing_zeros" | "leading_zeros" | "count_ones" if a_s == a_e => {
                let max_b = match bty {
                    Some(MealyTy::Int { bits, .. }) => i64::from(bits),
                    _ => 64,
                };
                let res = self.prog.add_named_param("__bit_cnt", Domain::range(0, max_b));
                Some(MealyVal::scalar(res, MealyTy::from_name("u32")))
            }
            "into" if a_s == a_e => Some(MealyVal::scalar(base, bty)),
            "try_into" if a_s == a_e => {
                let ok = self.prog.add_named_param("__try_ok", Domain::range(0, 1));
                Some(MealyVal::opt(ok, MealyPay::Scalar(base, MealyTy::from_name("usize"))))
            }
            "checked_add" | "checked_sub" | "checked_mul" | "checked_div" => {
                let (r, rt) = self.eval_scalar(a_s, a_e)?;
                let ok = if m == "checked_div" {
                    let z = self.prog.push(Op::Const(0));
                    self.push_g(Op::Cmp(CmpKind::Ne, r, z))
                } else {
                    self.prog.add_named_param("__chk_ok", Domain::range(0, 1))
                };
                let pay = self.prog.add_named_param("__chk_v", bty.or(rt).map_or_else(Domain::top, MealyTy::domain));
                Some(MealyVal::opt(ok, MealyPay::Scalar(pay, bty.or(rt))))
            }
            "mul_add" => {
                let args = self.eval_call_args(a_s.saturating_sub(1), a_e + 1)?;
                Some(MealyVal::scalar(self.push_g(Op::WrapAdd(base, args)), Some(MealyTy::Float)))
            }
            "then_some" | "then" => {
                let pay = self.eval_val(a_s, a_e)?.as_pay();
                Some(MealyVal::opt(base, pay))
            }
            _ if m.starts_with("is_ascii") && a_s == a_e => {
                let b = self.prog.add_named_param("__ascii_p", Domain::range(0, 1));
                Some(MealyVal::scalar(b, MealyTy::from_name("bool")))
            }
            _ => None,
        }
    }

    fn buf_known_max_len(&self, mb: MealyBuf) -> Option<usize> {
        match mb.len {
            BufLen::Fixed(n) | BufLen::Fixed2D(n, _) => Some(n),
            BufLen::Sym(ln) => match self.prog.nodes.get(ln).copied() {
                Some(Op::Param(p)) => self
                    .prog
                    .param_domains
                    .get(usize::from(p))
                    .and_then(|d| usize::try_from(d.hi).ok()),
                _ => None,
            },
        }
    }

    fn eval_chain_arg_group(
        &mut self,
        lp: usize,
        rp: usize,
        hint: (Option<usize>, Option<usize>),
    ) -> Option<()> {
        let (enum_len, win_fixed) = hint;
        if (enum_len.is_some_and(|n| n > 0 && n <= 64) || win_fixed.is_some())
            && matches!(tk(self.toks, lp + 1), Some(TK::Sym("|" | "||")))
        {
            let el = enum_len.filter(|&n| n > 0 && n <= 64);
            let _ = self.eval_closure(lp + 1, rp.saturating_sub(1), (el, win_fixed))?;
            return Some(());
        }
        let _ = self.eval_call_args(lp, rp)?;
        Some(())
    }

    fn eval_iter_chain_method(&mut self, recv_s: usize, dot: usize, m: &str, lp: usize, e: usize) -> Option<MealyVal> {
        let iter_dot = (recv_s..dot).find(|&k| {
            is_sym(self.toks, k, ".")
                && matches!(
                    id_at(self.toks, k + 1),
                    Some("iter" | "iter_mut" | "into_iter" | "windows" | "chunks" | "chunks_mut" | "chunks_exact")
                )
        })?;
        let base_mb = self.resolve_buf_expr(recv_s, iter_dot)?;
        let max_len = self.buf_known_max_len(base_mb);
        let (mut saw_enum, mut win_fixed) = (false, None);
        if matches!(id_at(self.toks, iter_dot + 1), Some("windows" | "chunks_exact")) && is_sym(self.toks, iter_dot + 2, "(") {
            let pe = skip_pair(self.toks, iter_dot + 2, "(", ")").min(dot);
            win_fixed = eval_const(self.toks, iter_dot + 3, pe.saturating_sub(1), self.consts)
                .and_then(|v| usize::try_from(v).ok())
                .filter(|&n| n > 0 && n <= 256);
        }
        let mut k = iter_dot + 2;
        while k < dot {
            if id_at(self.toks, k) == Some("enumerate") {
                saw_enum = true;
            }
            if is_sym(self.toks, k, "(") {
                let pe = skip_pair(self.toks, k, "(", ")").min(dot);
                if k > iter_dot + 2 {
                    let h = (saw_enum.then_some(max_len).flatten(), (!saw_enum).then_some(win_fixed).flatten());
                    self.eval_chain_arg_group(k, pe, h)?;
                }
                k = pe;
            } else {
                k += 1;
            }
        }
        let h_end = (saw_enum.then_some(max_len).flatten(), (!saw_enum).then_some(win_fixed).flatten());
        self.eval_chain_arg_group(lp, e, h_end)?;
        let usize_ty = MealyTy::from_name("usize");
        match m {
            "count" => {
                let cnt = self.prog.add_named_param("__it_cnt", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
                Some(MealyVal::scalar(cnt, usize_ty))
            }
            "for_each" => Some(MealyVal::unit()),
            "any" | "all" => {
                let b = self.prog.add_named_param("__it_bool", Domain::range(0, 1));
                Some(MealyVal::scalar(b, MealyTy::from_name("bool")))
            }
            "position" | "rposition" => {
                let raw_ok = self.prog.add_named_param("__it_pos_ok", Domain::range(0, 1));
                let pay = self.prog.add_named_param("__it_pos_v", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
                let base_ln = self.buf_len_node(base_mb);
                let in_b = self.push_g(Op::Cmp(CmpKind::Lt, pay, base_ln));
                let z = self.prog.push(Op::Const(0));
                let ok = self.push_g(Op::Select { cond: in_b, t_val: raw_ok, f_val: z });
                Some(MealyVal::opt(ok, MealyPay::Scalar(pay, usize_ty)))
            }
            "find" | "find_map" | "min_by_key" | "max_by_key" | "min" | "max" => {
                let ok = self.prog.add_named_param("__it_opt_ok", Domain::range(0, 1));
                let pay = self.prog.add_named_param("__it_opt_v", base_mb.elem.domain());
                Some(MealyVal::opt(ok, MealyPay::Scalar(pay, Some(base_mb.elem))))
            }
            _ => None,
        }
    }

    fn havoc_resized_recv(&mut self, recv_s: usize, dot: usize, mb: MealyBuf, m: &str) {
        let is_resz = matches!(
            m,
            "push" | "pop" | "remove" | "swap_remove" | "retain" | "clear" | "truncate" | "resize" | "extend" | "extend_from_slice"
        );
        if !is_resz || dot != recv_s + 1 {
            return;
        }
        if let Some(nm) = id_at(self.toks, recv_s) {
            let nln = self.prog.add_named_param("__post_resz", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            self.vars.insert(nm, MealyVal::buf(MealyBuf { len: BufLen::Sym(nln), ..mb }));
        }
    }

    fn eval_method(&mut self, recv_s: usize, dot: usize, m: &str, lp: usize, e: usize) -> Option<MealyVal> {
        let (a_s, a_e) = (lp + 1, e.saturating_sub(1));
        let is_ref_remove = m == "remove" && is_sym(self.toks, a_s, "&");
        let buf_cand = match m {
            "len" | "is_empty" | "first" | "last" | "pop" if a_s == a_e => Some(true),
            "remove" if !is_ref_remove => Some(true),
            "get" | "get_mut" | "swap_remove" | "copy_from_slice" | "fill" | "push" | "clear"
            | "truncate" | "resize" | "extend" | "extend_from_slice" | "contains" => Some(true),
            "try_into" | "clone" | "to_vec" if a_s == a_e => Some(false),
            _ => None,
        };
        if let Some(create_fb) = buf_cand {
            if let Some(mb) = self.resolve_buf_expr_mode(recv_s, dot, create_fb) {
                if let Some(res) = self.eval_buf_method(mb, m, a_s, a_e) {
                    self.havoc_resized_recv(recv_s, dot, mb, m);
                    return Some(res);
                }
            }
        }
        if let Some(res) = self.eval_iter_chain_method(recv_s, dot, m, lp, e) {
            return Some(res);
        }
        let recv_v = self.eval_val(recv_s, dot);
        if let Some(MealyVal::Opt { is_some, payload }) = recv_v {
            if let Some(res) = self.eval_opt_method(is_some, payload, m, a_s, a_e) {
                return Some(res);
            }
        }
        if let Some(MealyVal::Pay(MealyPay::Scalar(base, bty))) = recv_v {
            if let Some(res) = self.eval_scalar_method(base, bty, m, a_s, a_e) {
                return Some(res);
            }
        }
        if !is_ref_remove
            && matches!(m, "unwrap" | "expect" | "swap_remove" | "remove" | "copy_from_slice" | "split_at" | "split_at_mut")
        {
            return None;
        }
        if span_has_hazard_tok(self.toks, recv_s, dot) && recv_v.is_none() {
            return None;
        }
        let _ = self.eval_call_args(lp, e)?;
        let ret = self.prog.add_named_param("__mcall", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        Some(MealyVal::scalar(ret, None))
    }
}

impl<'a> MealyLower<'a> {
    fn eval_val(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        if self.depth >= 48 {
            return None;
        }
        let saved_ln = self.cur_line;
        if s < e {
            self.set_line(s);
        }
        self.depth += 1;
        let res = self.eval_val_inner(s, e);
        self.depth -= 1;
        self.node_lines.resize(self.prog.nodes.len(), self.cur_line);
        self.cur_line = saved_ln;
        res
    }

    fn merge_mealy_vals(&mut self, c: usize, tv: MealyVal, fv: MealyVal) -> MealyVal {
        match (tv, fv) {
            (MealyVal::Pay(pa), MealyVal::Pay(pb)) => {
                self.select_pay(c, pa, pb).map_or_else(MealyVal::unit, MealyVal::Pay)
            }
            (MealyVal::Tuple(xs, nx), MealyVal::Tuple(ys, ny)) if nx == ny => {
                let mut out = [MealyPay::Unit; 8];
                let cnt = usize::from(nx).min(8);
                for idx in 0..cnt {
                    out[idx] = self.select_pay(c, xs[idx], ys[idx]).unwrap_or(MealyPay::Unit);
                }
                MealyVal::Tuple(out, nx)
            }
            _ => MealyVal::unit(),
        }
    }

    fn eval_tuple_lit(&mut self, s0: usize, e_in: usize) -> Option<MealyVal> {
        if s0 + 2 == e_in {
            return Some(MealyVal::unit());
        }
        let end = e_in.saturating_sub(1);
        find_top_sym(self.toks, s0 + 1, end, ",")?;
        let (mut k, lim, mut items, mut n) = (s0 + 1, end, [MealyPay::Unit; 8], 0usize);
        while k < lim {
            let nxt = find_top_sym(self.toks, k, lim, ",").unwrap_or(lim);
            if nxt > k && n < 8 {
                items[n] = self.eval_val(k, nxt)?.as_pay();
                n += 1;
            }
            k = (nxt + 1).min(lim);
        }
        Some(MealyVal::Tuple(items, n as u8))
    }

    fn reuse_or_alloc_scratch_arr(&mut self, name: &str, len: usize, elem: MealyTy) -> MealyBuf {
        if let Some(&(_, _, mb)) = self.scratch_arrs.iter().find(|&&(l, t, _)| l == len && t == elem) {
            return mb;
        }
        let mb = self.alloc_buf(name, BufLen::Fixed(len), elem, true);
        self.scratch_arrs.push((len, elem, mb));
        mb
    }

    fn eval_array_lit(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        if s + 2 == e {
            let u8_ty = MealyTy::from_name("u8")?;
            return Some(MealyVal::buf(self.alloc_buf("__empty_arr", BufLen::Fixed(0), u8_ty, false)));
        }
        if let Some(mb) = self.parse_local_array_init(s, e) {
            return Some(MealyVal::buf(mb));
        }
        let (mut k, lim, mut elems, mut count, mut all_scalar) = (s + 1, e.saturating_sub(1), Vec::new(), 0usize, true);
        while k < lim {
            let nxt = find_top_sym(self.toks, k, lim, ",").unwrap_or(lim);
            if nxt > k {
                match self.eval_val(k, nxt)? {
                    MealyVal::Pay(MealyPay::Scalar(id, t)) if all_scalar => elems.push((id, t)),
                    _ => all_scalar = false,
                }
                count += 1;
            }
            k = (nxt + 1).min(lim);
        }
        if count == 0 || count > 256 {
            return None;
        }
        if !all_scalar {
            let u64_ty = MealyTy::from_name("u64")?;
            return Some(MealyVal::buf(self.reuse_or_alloc_scratch_arr("__arr_tup", count, u64_ty)));
        }
        let ety = elems
            .iter()
            .find_map(|&(_, t)| t)
            .unwrap_or(MealyTy::Int { bits: 64, unsigned: false, lo: i64::MIN, hi: i64::MAX });
        let mb = self.reuse_or_alloc_scratch_arr("__arr_lit", elems.len(), ety);
        for (idx, &(vid, _)) in elems.iter().enumerate() {
            let ic = self.prog.push(Op::Const(idx as i64));
            let st = self.push_g(Op::Store { buf: mb.id, idx: ic, val: vid });
            self.stores.push(st);
        }
        Some(MealyVal::buf(mb))
    }

    fn eval_logic_or_bin(&mut self, s: usize, op_k: usize, sym: &str, e: usize) -> Option<MealyVal> {
        if sym == "&&" || sym == "||" {
            let (l, _) = self.eval_scalar(s, op_k)?;
            let old_g = self.cur_guard;
            self.cur_guard = self.and_guard(old_g, (l, sym == "&&"));
            let (r, _) = self.eval_scalar(op_k + 1, e)?;
            self.cur_guard = old_g;
            let k = self.prog.push(Op::Const(i64::from(sym == "||")));
            let sel = if sym == "&&" {
                Op::Select { cond: l, t_val: r, f_val: k }
            } else {
                Op::Select { cond: l, t_val: k, f_val: r }
            };
            return Some(MealyVal::scalar(self.prog.push_guarded(sel, old_g), MealyTy::from_name("bool")));
        }
        if let (Some(lhs), Some(rhs)) = (self.eval_scalar(s, op_k), self.eval_scalar(op_k + 1, e)) {
            self.set_line(op_k);
            return self.apply_bin(sym, lhs, rhs);
        }
        if matches!(sym, "==" | "!=") {
            let _ = self.eval_val(s, op_k)?;
            let _ = self.eval_val(op_k + 1, e)?;
            let b = self.prog.add_named_param("__eq_val", Domain::range(0, 1));
            return Some(MealyVal::scalar(b, MealyTy::from_name("bool")));
        }
        None
    }

    fn eval_cast_expr(&mut self, s: usize, k: usize) -> Option<MealyVal> {
        let (v, sty) = self.eval_scalar(s, k)?;
        let dname = id_at(self.toks, k + 1)?;
        let dty = MealyTy::from_name(dname)?;
        let nv = match dty {
            MealyTy::Int { bits, unsigned: true, hi, .. } if bits < 64 => {
                let m = self.prog.push(Op::Const(hi));
                self.push_g(Op::BitAnd(v, m))
            }
            MealyTy::Int { bits: 64, unsigned: true, .. } if !sty.is_some_and(MealyTy::is_unsigned) => {
                self.push_g(Op::BoundsCheck { idx: v, limit: (i64::MAX as usize).saturating_add(1) })
            }
            _ => v,
        };
        Some(MealyVal::scalar(nv, Some(dty)))
    }

    fn eval_closure(
        &mut self,
        s: usize,
        e: usize,
        (enum_len, win_fixed): (Option<usize>, Option<usize>),
    ) -> Option<MealyVal> {
        let body_s = if is_sym(self.toks, s, "||") {
            s + 1
        } else {
            let cl = ((s + 1)..e).find(|&p| is_sym(self.toks, p, "|"))?;
            cl + 1
        };
        let mut saved: Vec<(&'a str, Option<MealyVal>)> = Vec::new();
        if is_sym(self.toks, s, "|") {
            let mut p_idx = 0usize;
            for p in (s + 1)..body_s.saturating_sub(1) {
                let Some(w) = id_at(self.toks, p) else { continue };
                if is_closure_param_ident(self.toks, p, w) {
                    saved.push((w, self.vars.get(w).copied()));
                    if p_idx == 0 {
                        if let Some(wf) = win_fixed {
                            let usize_ty = MealyTy::from_name("usize")?;
                            let mb = self.alloc_buf("__win_clos", BufLen::Fixed(wf), usize_ty, false);
                            self.vars.insert(w, MealyVal::buf(mb));
                            p_idx += 1;
                            continue;
                        }
                    }
                    let first_enum = (p_idx == 0).then_some(enum_len).flatten();
                    let hi = first_enum.map_or(65_535, |n| n.saturating_sub(1)) as i64;
                    let ty = first_enum.and_then(|_| MealyTy::from_name("usize"));
                    let pid = self.prog.add_named_param(w, Domain::range(0, hi));
                    self.vars.insert(w, MealyVal::scalar(pid, ty));
                    p_idx += 1;
                }
            }
        }
        let old_g = self.cur_guard;
        if enum_len.is_none() {
            let cg = self.prog.add_named_param("__clos_g", Domain::range(0, 1));
            self.cur_guard = self.and_guard(old_g, (cg, true));
        }
        let b_start = if is_sym(self.toks, body_s, "->") {
            skip_to_lbrace(self.toks, body_s + 1, e)
        } else {
            body_s
        };
        let res = if is_sym(self.toks, b_start, "{") {
            let be = skip_pair(self.toks, b_start, "{", "}").min(e);
            self.exec_block(b_start + 1, be.saturating_sub(1))
        } else {
            self.exec_stmt(b_start, e)
        };
        self.cur_guard = old_g;
        for (w, prev) in saved.into_iter().rev() {
            match prev {
                Some(v) => {
                    self.vars.insert(w, v);
                }
                None => {
                    self.vars.remove(w);
                }
            }
        }
        res
    }

    fn bind_peeled_opt_pat(
        &mut self,
        ps: usize,
        pe: usize,
        val: MealyVal,
        saved: &mut Vec<(&'a str, Option<MealyVal>)>,
    ) -> usize {
        for p in ps..pe {
            if let Some(w) = id_at(self.toks, p) {
                if !matches!(w, "Some" | "Ok" | "Err" | "mut" | "ref" | "_")
                    && !w.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
                {
                    saved.push((w, self.vars.get(w).copied()));
                }
            }
        }
        let (ok, inner) = match val {
            MealyVal::Opt { is_some, payload } => (is_some, MealyVal::Pay(payload)),
            other => (self.prog.add_named_param("__pat_ok", Domain::range(0, 1)), other),
        };
        let (mut s, e) = strip_lt_parens(self.toks, ps, pe);
        if matches!(id_at(self.toks, s), Some("Some" | "Ok")) && is_sym(self.toks, s + 1, "(") {
            let close = skip_pair(self.toks, s + 1, "(", ")").min(e);
            s += 2;
            self.bind_simple_pat(s, close.saturating_sub(1), inner);
        } else {
            self.bind_simple_pat(s, e, inner);
        }
        ok
    }

    fn restore_saved_vars(&mut self, saved: Vec<(&'a str, Option<MealyVal>)>) {
        for (w, prev) in saved.into_iter().rev() {
            match prev {
                Some(v) => {
                    self.vars.insert(w, v);
                }
                None => {
                    self.vars.remove(w);
                }
            }
        }
    }

    fn eval_if_cond(&mut self, s: usize, hb: usize, saved: &mut Vec<(&'a str, Option<MealyVal>)>) -> Option<usize> {
        if !is_id(self.toks, s + 1, "let") {
            if let Some((c, _)) = self.eval_scalar(s + 1, hb) {
                return Some(c);
            }
            if span_has_hazard_tok(self.toks, s + 1, hb) {
                return None;
            }
            return Some(self.prog.add_named_param("__if_c", Domain::range(0, 1)));
        }
        let eq = find_top_sym(self.toks, s + 2, hb, "=")?;
        let amp = find_top_sym(self.toks, eq + 1, hb, "&&").unwrap_or(hb);
        let rhs = self.eval_val(eq + 1, amp)?;
        let ok = self.bind_peeled_opt_pat(s + 2, eq, rhs, saved);
        if amp < hb {
            let extra = self.eval_if_cond(amp, hb, saved)?;
            let z = self.prog.push(Op::Const(0));
            return Some(self.push_g(Op::Select { cond: ok, t_val: extra, f_val: z }));
        }
        Some(ok)
    }

    fn eval_if_expr(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        let hb = skip_to_lbrace(self.toks, s + 1, e);
        if hb >= e {
            return None;
        }
        let be = skip_pair(self.toks, hb, "{", "}").min(e);
        if be < e && !is_id(self.toks, be, "else") {
            return None;
        }
        let old_g = self.cur_guard;
        let mut saved = Vec::new();
        let c = self.eval_if_cond(s, hb, &mut saved)?;
        self.cur_guard = self.and_guard(old_g, (c, true));
        let tv = self.exec_block(hb + 1, be.saturating_sub(1));
        self.restore_saved_vars(saved);
        let tv = tv?;
        self.cur_guard = old_g;
        if be >= e {
            return Some(MealyVal::unit());
        }
        self.cur_guard = self.and_guard(old_g, (c, false));
        let fv = if is_id(self.toks, be + 1, "if") {
            self.eval_val(be + 1, e)?
        } else if is_sym(self.toks, be + 1, "{") {
            let ee = skip_pair(self.toks, be + 1, "{", "}").min(e);
            if ee != e {
                return None;
            }
            self.exec_block(be + 2, ee.saturating_sub(1))?
        } else {
            MealyVal::unit()
        };
        self.cur_guard = old_g;
        Some(self.merge_mealy_vals(c, tv, fv))
    }

    fn eval_match_expr(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        let hb = skip_to_lbrace(self.toks, s + 1, e);
        if hb >= e {
            return None;
        }
        let be = skip_pair(self.toks, hb, "{", "}").min(e);
        if be != e {
            return None;
        }
        if span_has_hazard_tok(self.toks, s + 1, hb) && self.eval_val(s + 1, hb).is_none() {
            return None;
        }
        self.exec_match_arms(hb + 1, be.saturating_sub(1))?;
        let r = self.prog.add_named_param("__match_v", Domain::range(-65_536, 65_536));
        Some(MealyVal::scalar(r, None))
    }

    fn eval_macro_call(&mut self, s: usize, lp: usize, e: usize) -> Option<MealyVal> {
        let mac = id_at(self.toks, s).unwrap_or("");
        if matches!(mac, "panic" | "todo" | "unimplemented" | "unreachable") {
            let z = self.prog.push(Op::Const(0));
            self.push_g(Op::PanicIfZero(z, 1));
            return Some(MealyVal::unit());
        }
        if mac == "matches" {
            let comma = find_top_sym(self.toks, lp + 1, e - 1, ",")?;
            if span_has_hazard_tok(self.toks, lp + 1, comma) && self.eval_val(lp + 1, comma).is_none() {
                return None;
            }
            let b = self.prog.add_named_param("__matches_b", Domain::range(0, 1));
            return Some(MealyVal::scalar(b, MealyTy::from_name("bool")));
        }
        let _ = self.eval_call_args(lp, e)?;
        let ret = self.prog.add_named_param("__mac_v", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        Some(MealyVal::scalar(ret, None))
    }

    fn eval_call_or_method(&mut self, s: usize, lp: usize, e: usize) -> Option<MealyVal> {
        if lp >= s + 2 && is_sym(self.toks, lp - 2, ".") {
            let m = id_at(self.toks, lp - 1)?;
            return self.eval_method(s, lp - 2, m, lp, e);
        }
        if lp == s + 2 && is_sym(self.toks, s + 1, "!") {
            return self.eval_macro_call(s, lp, e);
        }
        let fn_nm = id_at(self.toks, lp - 1).unwrap_or("");
        if matches!(fn_nm, "Some" | "Ok") {
            let inner = self.eval_val(lp + 1, e - 1)?.as_pay();
            let one = self.prog.push(Op::Const(1));
            return Some(MealyVal::opt(one, inner));
        }
        if lp >= s + 3
            && is_sym(self.toks, lp - 2, "::")
            && id_at(self.toks, s) == Some("Vec")
            && matches!(fn_nm, "new" | "with_capacity")
        {
            let _ = self.eval_call_args(lp, e)?;
            let ln = self.prog.add_named_param("__vec_cap_len", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            let u32_ty = MealyTy::from_name("u32")?;
            return Some(MealyVal::buf(self.alloc_buf("__vec_new", BufLen::Sym(ln), u32_ty, true)));
        }
        if fn_nm == "from_fn" && lp >= s + 3 && is_sym(self.toks, lp - 2, "::") {
            let _ = self.eval_closure(lp + 1, e - 1, (Some(8), None))?;
            let u64_ty = MealyTy::from_name("u64")?;
            return Some(MealyVal::buf(self.alloc_buf("__from_fn", BufLen::Fixed(8), u64_ty, true)));
        }
        if fn_nm == "from" && lp >= s + 3 && is_sym(self.toks, lp - 2, "::") {
            if let Some(dst) = id_at(self.toks, s).and_then(MealyTy::from_name) {
                let (v, _) = self.eval_scalar(lp + 1, e - 1)?;
                return Some(MealyVal::scalar(v, Some(dst)));
            }
        }
        if fn_nm == "try_from" && lp >= s + 3 && is_sym(self.toks, lp - 2, "::") {
            let ok = self.prog.add_named_param("__try_from_ok", Domain::range(0, 1));
            if let Some((v, _)) = self.eval_scalar(lp + 1, e - 1) {
                let dst = id_at(self.toks, s).and_then(MealyTy::from_name);
                return Some(MealyVal::opt(ok, MealyPay::Scalar(v, dst)));
            }
            if let Some(mb) = self.resolve_buf_expr(lp + 1, e - 1) {
                return Some(MealyVal::opt(ok, MealyPay::Buf(mb)));
            }
        }
        if fn_nm == self.self_short
            || (self.unverified_fns.contains(fn_nm) && !self.proven_callees.contains(fn_nm))
        {
            return None;
        }
        let _ = self.eval_call_args(lp, e)?;
        let ret = self.prog.add_named_param("__fcall", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        Some(MealyVal::scalar(ret, None))
    }

    fn eval_atom(&mut self, s: usize) -> Option<MealyVal> {
        match tk(self.toks, s)? {
            TK::Int(v, sz) => {
                let iv = i64::try_from(*v).unwrap_or(i64::MAX);
                let ty = match sz {
                    Some(1) => MealyTy::from_name("u8"),
                    Some(2) => MealyTy::from_name("u16"),
                    Some(4) => MealyTy::from_name("u32"),
                    _ => None,
                };
                Some(MealyVal::scalar(self.prog.push(Op::Const(iv)), ty))
            }
            TK::Sym("@") => {
                let sv = self.prog.add_named_param("__str_lit", Domain::range(0, 65_535));
                Some(MealyVal::scalar(sv, None))
            }
            TK::Id(w) if w == "true" || w == "false" => Some(MealyVal::scalar(
                self.prog.push(Op::Const(i64::from(w == "true"))),
                MealyTy::from_name("bool"),
            )),
            TK::Id(w) if w == "None" => {
                let z = self.prog.push(Op::Const(0));
                Some(MealyVal::opt(z, MealyPay::Scalar(z, None)))
            }
            TK::Id(w) => {
                if let Some(&v) = self.vars.get(w.as_str()) {
                    return Some(v);
                }
                let &(cv, _) = self.consts.get(w.as_str())?;
                let iv = i64::try_from(cv).unwrap_or(i64::MAX);
                Some(MealyVal::scalar(self.prog.push(Op::Const(iv)), None))
            }
            _ => None,
        }
    }

    fn eval_path_or_field(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        if e > s + 3 && is_sym(self.toks, e - 2, ".") && self.field_key_at(e - 1).is_some() {
            let _ = self.eval_val(s, e - 2)?;
            let pid = self.prog.add_named_param("__expr_fld", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            return Some(MealyVal::scalar(pid, MealyTy::from_name("i64")));
        }
        if e != s + 3 {
            return None;
        }
        if is_sym(self.toks, s + 1, ".") {
            let (obj, fld) = (id_at(self.toks, s)?, self.field_key_at(s + 2)?);
            if let Some(&MealyVal::Tuple(xs, cnt)) = self.vars.get(obj) {
                if let Some(idx) = fld.bytes().next().and_then(|b| b.checked_sub(b'0')).filter(|&i| fld.len() == 1 && i < cnt) {
                    return Some(MealyVal::Pay(xs[usize::from(idx)]));
                }
            }
            if let Some(&(id, ty)) = self.field_scalars.get(&(obj, fld)) {
                return Some(MealyVal::scalar(id, Some(ty)));
            }
            let ty = MealyTy::from_name("i64")?;
            let pid = self.prog.add_named_param(fld, Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            self.field_scalars.insert((obj, fld), (pid, ty));
            return Some(MealyVal::scalar(pid, Some(ty)));
        }
        if is_sym(self.toks, s + 1, "::") {
            let (base, sub) = (id_at(self.toks, s)?, id_at(self.toks, s + 2)?);
            if let Some(m) = lookup_scalar_meta(base) {
                let c = match sub {
                    "MIN" => Some(m.lo),
                    "MAX" => Some(m.hi),
                    "BITS" => Some(i64::from(m.bits)),
                    _ => None,
                }?;
                return Some(MealyVal::scalar(self.prog.push(Op::Const(c)), MealyTy::from_name(base)));
            }
            let disc = self.prog.add_named_param("__enum_c", Domain::range(0, 255));
            return Some(MealyVal::scalar(disc, MealyTy::from_name("usize")));
        }
        None
    }

    fn eval_val_inner(&mut self, s0: usize, e_in: usize) -> Option<MealyVal> {
        if s0 >= e_in {
            return Some(MealyVal::unit());
        }
        if is_sym(self.toks, s0, "(") && skip_pair(self.toks, s0, "(", ")") == e_in {
            if let Some(tv) = self.eval_tuple_lit(s0, e_in) {
                return Some(tv);
            }
        }
        let (s, e) = strip_lt_parens(self.toks, s0, e_in);
        if s >= e {
            return Some(MealyVal::unit());
        }
        if is_sym(self.toks, s, "[") && skip_pair(self.toks, s, "[", "]") == e {
            return self.eval_array_lit(s, e);
        }
        if is_sym(self.toks, e - 1, "?") {
            let inner = self.eval_val(s, e - 1)?;
            if let MealyVal::Opt { is_some, payload } = inner {
                self.cur_guard = self.and_guard(self.cur_guard, (is_some, true));
                return Some(MealyVal::Pay(payload));
            }
            return Some(inner);
        }
        if matches!(tk(self.toks, s), Some(TK::Sym("|" | "||"))) {
            return self.eval_closure(s, e, (None, None));
        }
        if is_id(self.toks, s, "if") {
            if let Some(iv) = self.eval_if_expr(s, e) {
                return Some(iv);
            }
        }
        if is_id(self.toks, s, "match") {
            if let Some(mv) = self.eval_match_expr(s, e) {
                return Some(mv);
            }
        }
        if let Some((op_k, sym, _)) = find_lowest_prec_op(self.toks, s, e) {
            return self.eval_logic_or_bin(s, op_k, sym, e);
        }
        if e >= s + 3 && is_id(self.toks, e - 2, "as") {
            return self.eval_cast_expr(s, e - 2);
        }
        if matches!(tk(self.toks, s), Some(TK::Sym("-" | "!" | "&" | "*"))) {
            return self.eval_unary_expr(s, e);
        }
        if let Some(mb) = self.resolve_buf_expr_mode(s, e, false) {
            return Some(MealyVal::buf(mb));
        }
        if e == s + 1 {
            return self.eval_atom(s);
        }
        if let Some(lb) = find_closing_delim_open(self.toks, s, e, "[", "]") {
            let mb = self.resolve_buf_expr(s, lb)?;
            let (idx, ity) = self.eval_scalar(lb + 1, e - 1)?;
            self.set_line(lb);
            let ci = self.check_idx(mb, idx, ity);
            return Some(MealyVal::scalar(self.push_g(Op::Load { buf: mb.id, idx: ci }), Some(mb.elem)));
        }
        if let Some(lp) = find_closing_delim_open(self.toks, s, e, "(", ")") {
            return self.eval_call_or_method(s, lp, e);
        }
        if let Some(pf) = self.eval_path_or_field(s, e) {
            return Some(pf);
        }
        if !span_has_hazard_tok(self.toks, s, e) {
            let sym_v = self.prog.add_named_param("__opaque_expr", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            return Some(MealyVal::scalar(sym_v, None));
        }
        None
    }

    fn eval_unary_expr(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        if is_sym(self.toks, s, "-") {
            let (v, ty) = self.eval_scalar(s + 1, e)?;
            let z = self.prog.push(Op::Const(0));
            return Some(MealyVal::scalar(self.push_g(Op::WrapSub(z, v)), ty));
        }
        if is_sym(self.toks, s, "!") {
            let (v, ty) = self.eval_scalar(s + 1, e)?;
            let z = self.prog.push(Op::Const(0));
            let inv = if ty == MealyTy::from_name("bool") {
                self.push_g(Op::Cmp(CmpKind::Eq, v, z))
            } else {
                let m = self.prog.push(Op::Const(-1));
                self.push_g(Op::BitXor(v, m))
            };
            return Some(MealyVal::scalar(inv, ty));
        }
        let step = 1 + usize::from(is_sym(self.toks, s, "&") && is_id(self.toks, s + 1, "mut"));
        self.eval_val(s + step, e)
    }

    fn apply_ctor_arr_overrides(&mut self, ctor: &str, lp: usize, rp: usize) {
        let Some(usize_ty) = MealyTy::from_name("usize") else { return };
        let (mut k, lim, mut pos) = (lp + 1, rp.saturating_sub(1), 0usize);
        while k < lim {
            let nxt = find_top_sym(self.toks, k, lim, ",").unwrap_or(lim);
            let vp = k + usize::from(is_id(self.toks, k, "mut") || is_id(self.toks, k, "ref"));
            if vp + 1 == nxt {
                if let Some(nm) = id_at(self.toks, vp) {
                    if let Some(&len) = self.ctor_arrs.get(&(ctor.to_string(), pos)) {
                        let mb = self.reuse_or_alloc_scratch_arr("__ctor_arr", len, usize_ty);
                        self.vars.insert(nm, MealyVal::buf(mb));
                    }
                }
            }
            pos += 1;
            k = (nxt + 1).min(lim);
        }
    }

    fn scan_pat_ctor_overrides(&mut self, s: usize, e: usize) {
        for p in s..e.saturating_sub(2) {
            if let Some(ctor) = id_at(self.toks, p).filter(|w| w.bytes().next().is_some_and(|b| b.is_ascii_uppercase())) {
                if is_sym(self.toks, p + 1, "(") {
                    let rp = skip_pair(self.toks, p + 1, "(", ")").min(e);
                    self.apply_ctor_arr_overrides(ctor, p + 1, rp);
                }
            }
        }
    }

    fn bind_match_pat_idents(
        &mut self,
        k: usize,
        arrow: usize,
        saved: &mut Vec<(&'a str, Option<MealyVal>)>,
    ) {
        let if_pos = (k..arrow).find(|&p| is_id(self.toks, p, "if")).unwrap_or(arrow);
        for p in k..if_pos {
            let Some(w) = id_at(self.toks, p) else { continue };
            let is_pat_var = !w.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
                && !matches!(w, "ref" | "mut" | "if" | "true" | "false" | "_");
            if is_pat_var {
                saved.push((w, self.vars.get(w).copied()));
                let pid = self.prog.add_named_param(w, Domain::range(0, 65_535));
                self.vars.insert(w, MealyVal::scalar(pid, None));
            }
        }
        self.scan_pat_ctor_overrides(k, if_pos);
    }

    fn exec_match_arms(&mut self, mut k: usize, end: usize) -> Option<()> {
        while k < end {
            let Some(arrow) = find_top_sym(self.toks, k, end, "=>") else {
                break;
            };
            let old_g = self.cur_guard;
            let arm_c = self.prog.add_named_param("__arm_c", Domain::range(0, 1));
            self.cur_guard = self.and_guard(old_g, (arm_c, true));
            let mut saved = Vec::new();
            self.bind_match_pat_idents(k, arrow, &mut saved);
            let body_s = arrow + 1;
            let res = if is_sym(self.toks, body_s, "{") {
                let be = skip_pair(self.toks, body_s, "{", "}").min(end);
                let r = self.exec_block(body_s + 1, be.saturating_sub(1));
                k = be + usize::from(is_sym(self.toks, be, ","));
                r
            } else {
                let ae = find_top_sym(self.toks, body_s, end, ",").unwrap_or(end);
                let r = self.exec_stmt(body_s, ae);
                k = (ae + 1).min(end);
                r
            };
            self.restore_saved_vars(saved);
            self.cur_guard = old_g;
            let _ = res?;
        }
        Some(())
    }
}

fn is_closure_param_ident(toks: &[LT], p: usize, w: &str) -> bool {
    if matches!(w, "mut" | "ref" | "_" | "true" | "false")
        || w.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
        || lookup_scalar_meta(w).is_some()
    {
        return false;
    }
    !(p > 0 && is_sym(toks, p - 1, ":"))
}

fn match_assign_lt(toks: &[LT], k: usize, end: usize) -> Option<(&'static str, usize)> {
    if k >= end {
        return None;
    }
    match tk(toks, k)? {
        TK::Sym(op @ ("=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=")) => Some((*op, k + 1)),
        TK::Sym(op @ ("|" | "&" | "^")) if is_sym(toks, k + 1, "=") => {
            let full = match *op {
                "|" => "|=",
                "&" => "&=",
                _ => "^=",
            };
            Some((full, k + 2))
        }
        _ => None,
    }
}

fn collect_mutated_and_resized_lt<'a>(
    toks: &'a [LT],
    s: usize,
    e: usize,
    mutated: &mut BTreeSet<&'a str>,
    resized: &mut BTreeSet<&'a str>,
) {
    let mut k = s;
    while k < e {
        if is_id(toks, k, "let") {
            let pat_lim = skip_stmt(toks, k, e).min(skip_to_lbrace(toks, k + 1, e));
            if let Some(eq) = find_top_sym(toks, k + 1, pat_lim, "=") {
                k = eq + 1;
                continue;
            }
        }
        if let Some(nm) = id_at(toks, k) {
            if match_assign_lt(toks, k + 1, e).is_some()
                || (k >= s + 2 && is_sym(toks, k - 2, "&") && is_id(toks, k - 1, "mut"))
            {
                mutated.insert(nm);
            }
            if is_sym(toks, k + 1, ".")
                && id_at(toks, k + 2).is_some_and(|m| {
                    matches!(
                        m,
                        "push" | "pop" | "remove" | "swap_remove" | "retain" | "clear" | "truncate" | "resize" | "extend" | "extend_from_slice"
                    )
                })
            {
                mutated.insert(nm);
                resized.insert(nm);
            }
        }
        k += 1;
    }
}

impl<'a> MealyLower<'a> {
    fn bind_simple_pat(&mut self, ps: usize, pe: usize, val: MealyVal) {
        let (mut s, e) = strip_lt_parens(self.toks, ps, pe);
        while s < e && (is_sym(self.toks, s, "&") || is_id(self.toks, s, "mut") || is_id(self.toks, s, "ref")) {
            s += 1;
        }
        if e == s + 1 {
            if let Some(nm) = id_at(self.toks, s).filter(|&w| w != "_") {
                self.vars.insert(nm, val);
            }
            return;
        }
        if let MealyVal::Tuple(xs, cnt) = val {
            let (mut k, mut idx, lim) = (s, 0usize, usize::from(cnt).min(8));
            while k < e && idx < lim {
                let nxt = find_top_sym(self.toks, k, e, ",").unwrap_or(e);
                self.bind_simple_pat(k, nxt, MealyVal::Pay(xs[idx]));
                idx += 1;
                k = (nxt + 1).min(e);
            }
            return;
        }
        for k in s..e {
            let Some(nm) = id_at(self.toks, k) else { continue };
            let is_var = !matches!(nm, "mut" | "ref" | "_" | "Some" | "Ok")
                && !nm.bytes().next().is_some_and(|b| b.is_ascii_uppercase());
            if is_var {
                let pid = self.prog.add_named_param(nm, Domain::range(0, MAX_SYM_SLICE_LEN as i64));
                self.vars.insert(nm, MealyVal::scalar(pid, None));
            }
        }
        self.scan_pat_ctor_overrides(s, e);
    }

    fn exec_store_scalar(&mut self, ls: usize, le: usize, val: usize) -> Option<()> {
        let lb = find_closing_delim_open(self.toks, ls, le, "[", "]")?;
        let mb = self.resolve_buf_expr(ls, lb)?;
        if !mb.mutable {
            return None;
        }
        let (idx, ity) = self.eval_scalar(lb + 1, le - 1)?;
        self.set_line(lb);
        let ci = self.check_idx(mb, idx, ity);
        let st = self.push_g(Op::Store { buf: mb.id, idx: ci, val });
        self.stores.push(st);
        Some(())
    }

    fn exec_store_lhs(&mut self, ls: usize, le: usize, op: &str, rhs_s: usize, rhs_e: usize) -> Option<()> {
        let lb = find_closing_delim_open(self.toks, ls, le, "[", "]")?;
        let mb = self.resolve_buf_expr(ls, lb)?;
        if !mb.mutable {
            return None;
        }
        let (idx, ity) = self.eval_scalar(lb + 1, le - 1)?;
        self.set_line(lb);
        let ci = self.check_idx(mb, idx, ity);
        let (rv, rty) = self.eval_scalar(rhs_s, rhs_e)?;
        let val = if op == "=" {
            rv
        } else {
            let cur = self.push_g(Op::Load { buf: mb.id, idx: ci });
            match self.apply_bin(op.strip_suffix('=')?, (cur, Some(mb.elem)), (rv, rty))? {
                MealyVal::Pay(MealyPay::Scalar(id, _)) => id,
                _ => return None,
            }
        };
        let st = self.push_g(Op::Store { buf: mb.id, idx: ci, val });
        self.stores.push(st);
        Some(())
    }

    fn parse_local_array_init(&mut self, rs: usize, re: usize) -> Option<MealyBuf> {
        let (rs, re) = strip_lt_parens(self.toks, rs, re);
        if !is_sym(self.toks, rs, "[") || skip_pair(self.toks, rs, "[", "]") != re {
            return None;
        }
        let sc = find_top_sym(self.toks, rs + 1, re - 1, ";")?;
        let rows = usize::try_from(eval_const(self.toks, sc + 1, re - 1, self.consts)?).ok()?;
        if rows == 0 || rows > MAX_SYM_SLICE_LEN {
            return None;
        }
        if is_sym(self.toks, rs + 1, "[") && skip_pair(self.toks, rs + 1, "[", "]") == sc {
            let isc = find_top_sym(self.toks, rs + 2, sc - 1, ";")?;
            let cols = usize::try_from(eval_const(self.toks, isc + 1, sc - 1, self.consts)?).ok()?;
            if cols > 0 && rows.saturating_mul(cols) <= MAX_SYM_SLICE_LEN {
                let u32_ty = MealyTy::from_name("u32")?;
                return Some(self.alloc_buf("__arr2d", BufLen::Fixed2D(rows, cols), u32_ty, true));
            }
        }
        let (_, ety) = self.eval_scalar(rs + 1, sc).unwrap_or_else(|| {
            (self.prog.push(Op::Const(0)), MealyTy::from_name("i64"))
        });
        let elem = ety.unwrap_or(MealyTy::Int { bits: 64, unsigned: false, lo: i64::MIN, hi: i64::MAX });
        Some(self.alloc_buf("__arr1d", BufLen::Fixed(rows), elem, true))
    }

    fn try_eval_typed_from_fn(&mut self, ty_s: usize, ty_e: usize, rhs_s: usize, rhs_e: usize) -> Option<MealyBuf> {
        let (es, sc, len, rb) = parse_const_array_span(self.toks, ty_s, self.consts)?;
        if rb != ty_e || len == 0 || len > MAX_SYM_SLICE_LEN {
            return None;
        }
        let lp = find_closing_delim_open(self.toks, rhs_s, rhs_e, "(", ")")?;
        if id_at(self.toks, lp - 1) != Some("from_fn") {
            return None;
        }
        let _ = self.eval_closure(lp + 1, rhs_e - 1, (Some(len), None))?;
        let elem = (sc == es + 1)
            .then(|| id_at(self.toks, es))
            .flatten()
            .and_then(MealyTy::from_name)
            .unwrap_or(MealyTy::Int { bits: 64, unsigned: true, lo: 0, hi: i64::MAX });
        Some(self.alloc_buf("__from_fn_arr", BufLen::Fixed(len), elem, true))
    }

    fn exec_let_else(&mut self, ps: usize, pat_end: usize, val: MealyVal, ebs: usize, ebe: usize) -> Option<MealyVal> {
        let old_g = self.cur_guard;
        let (ok, pay) = match val {
            MealyVal::Opt { is_some, payload } => (is_some, MealyVal::Pay(payload)),
            other => (self.prog.add_named_param("__let_ok", Domain::range(0, 1)), other),
        };
        self.cur_guard = self.and_guard(old_g, (ok, false));
        let _ = self.exec_block(ebs, ebe)?;
        self.cur_guard = self.and_guard(old_g, (ok, true));
        if matches!(id_at(self.toks, ps), Some("Some" | "Ok")) && is_sym(self.toks, ps + 1, "(") {
            let pe = skip_pair(self.toks, ps + 1, "(", ")").min(pat_end);
            self.bind_simple_pat(ps + 2, pe.saturating_sub(1), pay);
        } else {
            self.bind_simple_pat(ps, pat_end, pay);
        }
        Some(MealyVal::unit())
    }

    fn exec_let_stmt(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        let eq = find_top_sym(self.toks, s + 1, e, "=")?;
        let pat_end = find_top_sym(self.toks, s + 1, eq, ":").unwrap_or(eq);
        let hint_ty = (pat_end < eq).then(|| id_at(self.toks, pat_end + 1)).flatten().and_then(MealyTy::from_name);
        let mut rhs_e = e;
        let mut else_blk = None;
        if !is_id(self.toks, eq + 1, "if") {
            for k in (eq + 1)..e {
                if is_id(self.toks, k, "else") && is_sym(self.toks, k + 1, "{") {
                    rhs_e = k;
                    else_blk = Some((k + 2, skip_pair(self.toks, k + 1, "{", "}").min(e).saturating_sub(1)));
                    break;
                }
            }
        }
        if pat_end < eq {
            if let Some(mb) = self.try_eval_typed_from_fn(pat_end + 1, eq, eq + 1, rhs_e) {
                self.bind_simple_pat(s + 1, pat_end, MealyVal::buf(mb));
                return Some(MealyVal::unit());
            }
        }
        if let Some(mb) = self.parse_local_array_init(eq + 1, rhs_e) {
            self.bind_simple_pat(s + 1, pat_end, MealyVal::buf(mb));
            return Some(MealyVal::unit());
        }
        let pat_vp = (s + 1) + usize::from(is_id(self.toks, s + 1, "mut"));
        let non_resized = id_at(self.toks, pat_vp).is_some_and(|vn| pat_vp + 1 == pat_end && !self.resized.contains(vn));
        if non_resized {
            if let Some(mb) = try_parse_same_len_vec(self, eq + 1, rhs_e) {
                self.bind_simple_pat(s + 1, pat_end, MealyVal::buf(mb));
                return Some(MealyVal::unit());
            }
        }
        if self.is_vec_init(eq + 1, rhs_e) {
            let ln = self.prog.add_named_param("__lvec_len", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            let u32_ty = MealyTy::from_name("u32")?;
            let mb = self.alloc_buf("__lvec", BufLen::Sym(ln), u32_ty, true);
            self.bind_simple_pat(s + 1, pat_end, MealyVal::buf(mb));
            return Some(MealyVal::unit());
        }
        let mut val = self.eval_val(eq + 1, rhs_e)?;
        if let (MealyVal::Pay(MealyPay::Scalar(id, None)), Some(ht)) = (val, hint_ty) {
            val = MealyVal::scalar(id, Some(ht));
        }
        if let Some((ebs, ebe)) = else_blk {
            return self.exec_let_else(s + 1, pat_end, val, ebs, ebe);
        }
        self.bind_simple_pat(s + 1, pat_end, val);
        Some(MealyVal::unit())
    }

    fn exec_tuple_assign(&mut self, s: usize, k: usize, rhs_s: usize, e: usize) -> Option<MealyVal> {
        let MealyVal::Tuple(rvals, cnt) = self.eval_val(rhs_s, e)? else {
            return None;
        };
        let (mut lk, llim, mut idx, rlim) = (s + 1, k.saturating_sub(1), 0usize, usize::from(cnt).min(8));
        while lk < llim && idx < rlim {
            let lnxt = find_top_sym(self.toks, lk, llim, ",").unwrap_or(llim);
            let rpay = rvals.get(idx).copied()?;
            if is_sym(self.toks, lnxt.saturating_sub(1), "]") {
                match rpay {
                    MealyPay::Scalar(rv, _) => {
                        self.exec_store_scalar(lk, lnxt, rv)?;
                    }
                    _ => return None,
                }
            } else {
                self.bind_simple_pat(lk, lnxt, MealyVal::Pay(rpay));
            }
            idx += 1;
            lk = (lnxt + 1).min(llim);
        }
        Some(MealyVal::unit())
    }

    fn exec_var_assign(&mut self, nm: &'a str, op: &str, rhs_s: usize, e: usize) -> Option<MealyVal> {
        let rhs = self.eval_val(rhs_s, e)?;
        if op == "=" {
            self.vars.insert(nm, rhs);
            return Some(MealyVal::unit());
        }
        let Some(&MealyVal::Pay(MealyPay::Scalar(old_id, oty))) = self.vars.get(nm) else {
            return None;
        };
        let MealyVal::Pay(MealyPay::Scalar(rid, rty)) = rhs else {
            return None;
        };
        let nv = self.apply_bin(op.strip_suffix('=')?, (old_id, oty), (rid, rty))?;
        self.vars.insert(nm, nv);
        Some(MealyVal::unit())
    }

    fn find_top_assign_pos(&self, s: usize, e: usize) -> Option<(usize, &'static str, usize)> {
        let mut d = 0usize;
        let mut found: Option<(usize, &'static str, usize)> = None;
        for k in s..e {
            match tk(self.toks, k) {
                Some(TK::Sym("(" | "[" | "{")) => d += 1,
                Some(TK::Sym(")" | "]" | "}")) => d = d.saturating_sub(1),
                _ if d == 0 && found.is_none() => {
                    if let Some((op, rhs_s)) = match_assign_lt(self.toks, k, e) {
                        found = Some((k, op, rhs_s));
                    }
                }
                _ => {}
            }
        }
        found
    }

    fn exec_assign_at(&mut self, s: usize, k: usize, op: &str, rhs_s: usize, e: usize) -> Option<MealyVal> {
        if op == "=" && is_sym(self.toks, s, "(") && skip_pair(self.toks, s, "(", ")") == k {
            return self.exec_tuple_assign(s, k, rhs_s, e);
        }
        if is_sym(self.toks, k.saturating_sub(1), "]") {
            self.exec_store_lhs(s, k, op, rhs_s, e)?;
            return Some(MealyVal::unit());
        }
        let ls = s + usize::from(is_sym(self.toks, s, "*"));
        if k == ls + 1 {
            if let Some(nm) = id_at(self.toks, ls) {
                return self.exec_var_assign(nm, op, rhs_s, e);
            }
        }
        let _ = self.eval_val(rhs_s, e)?;
        Some(MealyVal::unit())
    }

    fn exec_stmt(&mut self, s: usize, e: usize) -> Option<MealyVal> {
        if s >= e {
            return Some(MealyVal::unit());
        }
        let saved_ln = self.cur_line;
        self.set_line(s);
        let res = if matches!(id_at(self.toks, s), Some("return" | "break" | "continue")) {
            let mut arg_s = s + 1;
            if arg_s < e && is_sym(self.toks, arg_s, "'") {
                arg_s = (arg_s + 2).min(e);
            }
            if arg_s < e && self.eval_val(arg_s, e).is_none() && span_has_hazard_tok(self.toks, arg_s, e) {
                None
            } else {
                let z = self.prog.push(Op::Const(0));
                self.cur_guard = self.and_guard(self.cur_guard, (z, true));
                Some(MealyVal::unit())
            }
        } else if matches!(id_at(self.toks, s), Some("assert" | "debug_assert")) && is_sym(self.toks, s + 1, "!") {
            let pe = skip_pair(self.toks, s + 2, "(", ")").min(e);
            let ce = find_top_sym(self.toks, s + 3, pe.saturating_sub(1), ",").unwrap_or(pe.saturating_sub(1));
            if let Some((cond, _)) = self.eval_scalar(s + 3, ce) {
                self.push_g(Op::PanicIfZero(cond, 3));
                self.cur_guard = self.and_guard(self.cur_guard, (cond, true));
                Some(MealyVal::unit())
            } else {
                None
            }
        } else if is_id(self.toks, s, "let") {
            self.exec_let_stmt(s, e)
        } else if matches!(id_at(self.toks, s), Some("for" | "while" | "loop")) {
            let hb = skip_to_lbrace(self.toks, s + 1, e);
            if hb >= e {
                None
            } else {
                let be = skip_pair(self.toks, hb, "{", "}").min(e);
                self.exec_loop(s, hb, be, 1).map(|()| MealyVal::unit())
            }
        } else if matches!(id_at(self.toks, s), Some("if" | "match")) {
            self.eval_val(s, e)
        } else if let Some((k, op, rhs_s)) = self.find_top_assign_pos(s, e) {
            self.exec_assign_at(s, k, op, rhs_s, e)
        } else {
            self.eval_val(s, e)
        };
        self.node_lines.resize(self.prog.nodes.len(), self.cur_line);
        self.cur_line = saved_ln;
        match res {
            Some(v) => {
                self.fail_span = None;
                Some(v)
            }
            None => {
                if self.fail_span.is_none() {
                    let tag = if is_id(self.toks, s, "let") {
                        "let stmt"
                    } else if self.find_top_assign_pos(s, e).is_some() {
                        "assign stmt"
                    } else {
                        "stmt"
                    };
                    self.fail_span = Some((s, e, tag));
                }
                None
            }
        }
    }

    fn advance_ctrl_stmt_end(&self, i: usize, hb: usize, be: usize) -> usize {
        let mut end = skip_pair(self.toks, hb, "{", "}").min(be);
        while is_id(self.toks, i, "if") && end < be && is_id(self.toks, end, "else") {
            let ehb = skip_to_lbrace(self.toks, end + 1, be);
            if ehb < be {
                end = skip_pair(self.toks, ehb, "{", "}").min(be);
            } else {
                break;
            }
        }
        if end < be && matches!(tk(self.toks, end), Some(TK::Sym("." | "?"))) {
            end = skip_stmt(self.toks, end, be);
        }
        end
    }

    fn exec_block(&mut self, bs: usize, be: usize) -> Option<MealyVal> {
        let mut i = bs;
        let mut last = MealyVal::unit();
        while i < be {
            if matches!(id_at(self.toks, i), Some("if" | "for" | "while" | "loop" | "match")) {
                let hb = skip_to_lbrace(self.toks, i + 1, be);
                if hb < be {
                    let end = self.advance_ctrl_stmt_end(i, hb, be);
                    last = self.exec_stmt(i, end)?;
                    i = end + usize::from(is_sym(self.toks, end, ";"));
                    continue;
                }
            }
            let se = skip_stmt(self.toks, i, be);
            if se > i {
                last = self.exec_stmt(i, se)?;
            }
            i = (se + 1).min(be);
        }
        Some(last)
    }

    fn havoc_loop_muts(&mut self, muts: &BTreeSet<&'a str>) {
        for &v in muts {
            if self.resized.contains(v) {
                continue;
            }
            if let Some(&MealyVal::Pay(MealyPay::Scalar(_, oty))) = self.vars.get(v) {
                let dom = match oty {
                    Some(t) if t.is_unsigned() => Domain::range(0, MAX_SYM_SLICE_LEN as i64),
                    Some(t) => t.domain(),
                    None => Domain::range(0, MAX_SYM_SLICE_LEN as i64),
                };
                let hv = self.prog.add_named_param("__loop_st", dom);
                self.vars.insert(v, MealyVal::scalar(hv, oty));
            }
        }
    }

    fn exec_for_range(&mut self, ps: usize, pe: usize, rs: usize, dp: usize, re: usize) -> Option<()> {
        let old_g = self.cur_guard;
        let inc = is_sym(self.toks, dp, "..=");
        let (lo, lty) = self.eval_scalar(rs, dp)?;
        let (hi, hty) = self.eval_scalar(dp + 1, re)?;
        let ity = lty.or(hty).or_else(|| MealyTy::from_name("usize"));
        let dom = match ity {
            Some(t) if t.is_unsigned() => Domain::range(0, MAX_SYM_SLICE_LEN as i64),
            Some(t) => t.domain(),
            None => Domain::top(),
        };
        let iv = self.prog.add_named_param("__for_i", dom);
        let ge = self.push_g(Op::Cmp(CmpKind::Ge, iv, lo));
        let lt = self.push_g(Op::Cmp(if inc { CmpKind::Le } else { CmpKind::Lt }, iv, hi));
        let g1 = self.and_guard(old_g, (ge, true));
        self.cur_guard = self.and_guard(g1, (lt, true));
        self.bind_simple_pat(ps, pe, MealyVal::scalar(iv, ity));
        Some(())
    }

    fn exec_for_array(
        &mut self,
        ps: usize,
        pe: usize,
        rs: usize,
        re: usize,
        body_s: usize,
        body_e: usize,
    ) -> Option<()> {
        let (mut k, lim, mut items) = (rs + 1, re.saturating_sub(1), Vec::new());
        while k < lim {
            let nxt = find_top_sym(self.toks, k, lim, ",").unwrap_or(lim);
            if nxt > k {
                items.push(self.eval_val(k, nxt)?);
            }
            k = (nxt + 1).min(lim);
        }
        if items.is_empty() {
            return Some(());
        }
        if items.len() <= 8 {
            for it in items {
                self.bind_simple_pat(ps, pe, it);
                let _ = self.exec_block(body_s, body_e)?;
            }
            return Some(());
        }
        let MealyVal::Pay(MealyPay::Scalar(mut cur_id, mut cur_ty)) = items[0] else {
            return None;
        };
        let sel = self.prog.add_named_param("__arr_sel", Domain::range(0, (items.len() - 1) as i64));
        for (idx_e, &it) in items.iter().enumerate().skip(1) {
            let MealyVal::Pay(MealyPay::Scalar(eid, ety)) = it else {
                return None;
            };
            let kc = self.prog.push(Op::Const(idx_e as i64));
            let eq = self.push_g(Op::Cmp(CmpKind::Eq, sel, kc));
            cur_id = self.push_g(Op::Select { cond: eq, t_val: eid, f_val: cur_id });
            cur_ty = cur_ty.or(ety);
        }
        self.bind_simple_pat(ps, pe, MealyVal::scalar(cur_id, cur_ty));
        let _ = self.exec_block(body_s, body_e)?;
        Some(())
    }

    fn exec_for_loop(&mut self, lp: usize, hb: usize, be: usize) -> Option<()> {
        let old_g = self.cur_guard;
        let in_pos = (lp + 1..hb).find(|&k| is_id(self.toks, k, "in"))?;
        let (mut rs, mut re) = strip_lt_parens(self.toks, in_pos + 1, hb);
        if re >= rs + 4
            && is_sym(self.toks, re - 4, ".")
            && is_id(self.toks, re - 3, "rev")
            && is_sym(self.toks, re - 2, "(")
            && is_sym(self.toks, re - 1, ")")
        {
            let (ns, ne) = strip_lt_parens(self.toks, rs, re - 4);
            rs = ns;
            re = ne;
        }
        let (body_s, body_e) = (hb + 1, be.saturating_sub(1));
        let dot = find_top_sym(self.toks, rs, re, "..=").or_else(|| find_top_sym(self.toks, rs, re, ".."));
        if let Some(dp) = dot {
            self.exec_for_range(lp + 1, in_pos, rs, dp, re)?;
            let _ = self.exec_block(body_s, body_e)?;
            self.cur_guard = old_g;
            return Some(());
        }
        if is_sym(self.toks, rs, "[") && skip_pair(self.toks, rs, "[", "]") == re {
            self.exec_for_array(lp + 1, in_pos, rs, re, body_s, body_e)?;
            self.cur_guard = old_g;
            return Some(());
        }
        self.bind_iter_header(lp + 1, in_pos, rs, re)?;
        let _ = self.exec_block(body_s, body_e)?;
        self.cur_guard = old_g;
        Some(())
    }

    fn is_zero_init_var(&self, nm: &str) -> bool {
        let Some(&MealyVal::Pay(MealyPay::Scalar(id, _))) = self.vars.get(nm) else {
            return false;
        };
        matches!(self.prog.nodes.get(id), Some(&Op::Const(0)))
    }

    fn detect_stride_while(&mut self, cs: usize, hb: usize, bs: usize, be: usize) -> Option<(&'a str, usize)> {
        let le_pos = find_top_sym(self.toks, cs, hb, "<=")?;
        let plus_pos = find_top_sym(self.toks, cs, le_pos, "+")?;
        if plus_pos != cs + 1 {
            return None;
        }
        let iv_nm = id_at(self.toks, cs)?;
        let k_val = eval_const(self.toks, plus_pos + 1, le_pos, self.consts)?;
        if k_val == 0 || k_val > MAX_SYM_SLICE_LEN as u64 {
            return None;
        }
        let rhs_e = hb;
        if rhs_e < le_pos + 5
            || !is_sym(self.toks, rhs_e - 4, ".")
            || !is_id(self.toks, rhs_e - 3, "len")
            || !is_sym(self.toks, rhs_e - 2, "(")
            || !is_sym(self.toks, rhs_e - 1, ")")
        {
            return None;
        }
        let mb = self.resolve_buf_expr(le_pos + 1, rhs_e - 4)?;
        let mut step_ok = false;
        for p in bs..be {
            if id_at(self.toks, p) != Some(iv_nm) {
                continue;
            }
            if p >= bs + 2 && is_sym(self.toks, p - 2, "&") && is_id(self.toks, p - 1, "mut") {
                return None;
            }
            if let Some((op, rs)) = match_assign_lt(self.toks, p + 1, be) {
                if op != "+=" {
                    return None;
                }
                let se = skip_stmt(self.toks, rs, be);
                let sv = eval_const(self.toks, rs, se, self.consts)?;
                if sv > k_val {
                    return None;
                }
                step_ok = true;
            }
        }
        step_ok.then(|| (iv_nm, self.buf_len_node(mb)))
    }

    fn exec_while_loop(&mut self, lp: usize, hb: usize, be: usize, pre_zero: Option<(&'a str, usize)>) -> Option<()> {
        let old_g = self.cur_guard;
        let mut saved = Vec::new();
        let cond = if is_id(self.toks, lp + 1, "let") {
            let eq = find_top_sym(self.toks, lp + 2, hb, "=")?;
            let v = self.eval_val(eq + 1, hb)?;
            self.bind_peeled_opt_pat(lp + 2, eq, v, &mut saved)
        } else {
            self.eval_scalar(lp + 1, hb)?.0
        };
        self.cur_guard = self.and_guard(old_g, (cond, true));
        let res = self.exec_block(hb + 1, be.saturating_sub(1));
        self.restore_saved_vars(saved);
        let _ = res?;
        self.cur_guard = old_g;
        if let Some((iv_nm, len_node)) = pre_zero {
            let post = self.prog.add_named_param("__stride_post", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            let le = self.push_g(Op::Cmp(CmpKind::Le, post, len_node));
            self.cur_guard = self.and_guard(old_g, (le, true));
            self.vars.insert(iv_nm, MealyVal::scalar(post, MealyTy::from_name("usize")));
        }
        Some(())
    }

    fn exec_loop(&mut self, lp: usize, hb: usize, be: usize, nested: u8) -> Option<()> {
        let saved_ln = self.cur_line;
        self.set_line(lp);
        if nested > 3 {
            if self.fail_span.is_none() {
                self.fail_span = Some((lp, hb, "nested loop depth > 3"));
            }
            self.cur_line = saved_ln;
            return None;
        }
        let (body_s, body_e) = (hb + 1, be.saturating_sub(1));
        let stride_inv = is_id(self.toks, lp, "while")
            .then(|| self.detect_stride_while(lp + 1, hb, body_s, body_e))
            .flatten()
            .filter(|&(nm, _)| self.is_zero_init_var(nm));
        let (mut muts, mut resz) = (BTreeSet::new(), BTreeSet::new());
        collect_mutated_and_resized_lt(self.toks, body_s, body_e, &mut muts, &mut resz);
        self.havoc_loop_muts(&muts);
        let res = if is_id(self.toks, lp, "for") {
            self.exec_for_loop(lp, hb, be)
        } else if is_id(self.toks, lp, "while") {
            self.exec_while_loop(lp, hb, be, stride_inv)
        } else {
            let old_g = self.cur_guard;
            let r = self.exec_block(body_s, body_e).map(|_| ());
            self.cur_guard = old_g;
            r
        };
        if res.is_none() && self.fail_span.is_none() {
            self.fail_span = Some((lp, hb, "loop header"));
        }
        self.node_lines.resize(self.prog.nodes.len(), self.cur_line);
        self.cur_line = saved_ln;
        res
    }

    fn peel_iter_adapter(
        &self,
        rs: usize,
        cur_e: usize,
        is_enum: &mut bool,
        win_k: &mut Option<(bool, usize)>,
        take_k: &mut Option<usize>,
    ) -> Result<Option<usize>, ()> {
        let Some(lp) = find_closing_delim_open(self.toks, rs, cur_e, "(", ")") else {
            return Ok(None);
        };
        if lp < rs + 2 || !is_sym(self.toks, lp - 2, ".") {
            return Ok(None);
        }
        let Some(m) = id_at(self.toks, lp - 1) else {
            return Ok(None);
        };
        match m {
            "enumerate" if lp + 1 == cur_e - 1 => {
                *is_enum = true;
                Ok(Some(lp - 2))
            }
            "iter" | "iter_mut" | "into_iter" | "copied" | "cloned" | "rev" | "by_ref" if lp + 1 == cur_e - 1 => {
                Ok(Some(lp - 2))
            }
            "windows" | "chunks_exact" | "chunks" | "chunks_mut" => {
                let kv = eval_const(self.toks, lp + 1, cur_e - 1, self.consts).ok_or(())?;
                let k = usize::try_from(kv).map_err(|_| ())?;
                if k == 0 || k > 256 {
                    return Err(());
                }
                *win_k = Some((matches!(m, "windows" | "chunks_exact"), k));
                Ok(Some(lp - 2))
            }
            "take" => {
                if let Some(k) = eval_const(self.toks, lp + 1, cur_e - 1, self.consts)
                    .and_then(|v| usize::try_from(v).ok())
                {
                    *take_k = Some(k);
                    return Ok(Some(lp - 2));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn peel_single_iter_pay(&mut self, rs: usize, re: usize) -> Option<(MealyBuf, Option<(bool, usize)>)> {
        let (mut ign_e, mut cur_e, mut win_k, mut ign_t) = (false, re, None, None);
        while let Some(next_e) =
            self.peel_iter_adapter(rs, cur_e, &mut ign_e, &mut win_k, &mut ign_t).ok()?
        {
            cur_e = next_e;
        }
        Some((self.resolve_buf_expr(rs, cur_e)?, win_k))
    }

    fn make_iter_item_pay(&mut self, mb: MealyBuf, iv: usize, win_k: Option<(bool, usize)>) -> MealyPay {
        if let Some((exact, k)) = win_k {
            let len = if exact {
                BufLen::Fixed(k)
            } else {
                BufLen::Sym(self.prog.add_named_param("__chunk_len", Domain::range(1, k as i64)))
            };
            MealyPay::Buf(self.alloc_buf("__win", len, mb.elem, mb.mutable))
        } else if let BufLen::Fixed2D(_, cols) = mb.len {
            MealyPay::Buf(MealyBuf { len: BufLen::Fixed(cols), ..mb })
        } else {
            let usize_ty = MealyTy::from_name("usize");
            let ci = self.check_idx(mb, iv, usize_ty);
            MealyPay::Scalar(self.push_g(Op::Load { buf: mb.id, idx: ci }), Some(mb.elem))
        }
    }

    fn try_bind_zip_iter(&mut self, ps: usize, pe: usize, rs: usize, cur_e: usize, is_enum: bool) -> Option<()> {
        let lp = find_closing_delim_open(self.toks, rs, cur_e, "(", ")")?;
        if lp < rs + 2 || !is_sym(self.toks, lp - 2, ".") || id_at(self.toks, lp - 1) != Some("zip") {
            return None;
        }
        let (mb0, wk0) = self.peel_single_iter_pay(rs, lp - 2)?;
        let (mb1, wk1) = self.peel_single_iter_pay(lp + 1, cur_e - 1)?;
        let iv = self.prog.add_named_param("__zip_idx", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        let (l0, l1) = (self.buf_len_node(mb0), self.buf_len_node(mb1));
        let g0 = self.push_g(Op::Cmp(CmpKind::Lt, iv, l0));
        let g1 = self.push_g(Op::Cmp(CmpKind::Lt, iv, l1));
        let ga = self.and_guard(self.cur_guard, (g0, true));
        self.cur_guard = self.and_guard(ga, (g1, true));
        let p0 = self.make_iter_item_pay(mb0, iv, wk0);
        let p1 = self.make_iter_item_pay(mb1, iv, wk1);
        let pair = MealyVal::tuple2(p0, p1);
        if is_enum {
            let (s, e) = strip_lt_parens(self.toks, ps, pe);
            let cm = find_top_sym(self.toks, s, e, ",")?;
            self.bind_simple_pat(s, cm, MealyVal::scalar(iv, MealyTy::from_name("usize")));
            self.bind_simple_pat(cm + 1, e, pair);
        } else {
            self.bind_simple_pat(ps, pe, pair);
        }
        Some(())
    }

    fn bind_iter_header(&mut self, ps: usize, pe: usize, rs: usize, re: usize) -> Option<()> {
        let (mut is_enum, mut cur_e, mut win_k, mut take_k) = (false, re, None, None);
        while let Some(next_e) =
            self.peel_iter_adapter(rs, cur_e, &mut is_enum, &mut win_k, &mut take_k).ok()?
        {
            cur_e = next_e;
        }
        if win_k.is_none() {
            if let Some(()) = self.try_bind_zip_iter(ps, pe, rs, cur_e, is_enum) {
                return Some(());
            }
        }
        let usize_ty = MealyTy::from_name("usize");
        if let Some(mb) = self.resolve_buf_expr(rs, cur_e) {
            return Some(self.bind_slice_iter_pat(ps, pe, mb, is_enum, win_k, take_k));
        }
        if span_has_hazard_tok(self.toks, rs, cur_e) && self.eval_val(rs, cur_e).is_none() {
            return None;
        }
        let max_i = take_k.unwrap_or(MAX_SYM_SLICE_LEN).saturating_sub(1) as i64;
        let iv = self.prog.add_named_param("__it_gen", Domain::range(0, max_i));
        let pv = self.prog.add_named_param("__it_pay", Domain::range(0, 65_535));
        let val = if is_enum {
            MealyVal::tuple2(MealyPay::Scalar(iv, usize_ty), MealyPay::Scalar(pv, None))
        } else {
            MealyVal::scalar(pv, None)
        };
        self.bind_simple_pat(ps, pe, val);
        Some(())
    }

    fn bind_slice_iter_pat(
        &mut self,
        ps: usize,
        pe: usize,
        mb: MealyBuf,
        is_enum: bool,
        win_k: Option<(bool, usize)>,
        take_k: Option<usize>,
    ) {
        let usize_ty = MealyTy::from_name("usize");
        let sl_len = self.buf_len_node(mb);
        let iv = self.prog.add_named_param("__it_idx", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        let lim = match take_k {
            Some(tk_n) => {
                let kc = self.prog.push(Op::Const(tk_n as i64));
                let c = self.push_g(Op::Cmp(CmpKind::Lt, kc, sl_len));
                self.push_g(Op::Select { cond: c, t_val: kc, f_val: sl_len })
            }
            None => sl_len,
        };
        let lt = self.push_g(Op::Cmp(CmpKind::Lt, iv, lim));
        self.cur_guard = self.and_guard(self.cur_guard, (lt, true));
        let item_pay = self.make_iter_item_pay(mb, iv, win_k);
        let val = if is_enum {
            MealyVal::tuple2(MealyPay::Scalar(iv, usize_ty), item_pay)
        } else {
            MealyVal::Pay(item_pay)
        };
        self.bind_simple_pat(ps, pe, val);
        let buf_nm = self.prog.bufs.get(usize::from(mb.id)).map(|b| b.name.clone());
        if let Some(bn) = buf_nm {
            for p in ps..pe {
                let prev_ctor = p > ps
                    && id_at(self.toks, p - 1)
                        .is_some_and(|w| w.bytes().next().is_some_and(|b| b.is_ascii_uppercase()));
                if is_sym(self.toks, p, "(") && !prev_ctor {
                    let rp = skip_pair(self.toks, p, "(", ")").min(pe);
                    if find_top_sym(self.toks, p + 1, rp.saturating_sub(1), "(").is_none() {
                        self.apply_ctor_arr_overrides(&bn, p, rp);
                    }
                }
            }
        }
    }
}

pub(crate) type MealyCrateEnv<'a> = (
    &'a ConstMap,
    &'a BTreeMap<String, usize>,
    &'a BTreeMap<(String, usize), usize>,
    &'a BTreeSet<String>,
    &'a BTreeSet<String>,
);

fn parse_one_domain_comment<'a>(cur: &'a str, mutated_pre: &BTreeSet<&str>) -> Option<(&'a str, Domain)> {
    let rest = cur.strip_prefix("///")?.trim();
    let spec = rest.strip_prefix("@domain")?.trim();
    let (pn_raw, rng) = spec.split_once(':')?;
    let pn = pn_raw.trim();
    if mutated_pre.contains(pn) {
        return None;
    }
    let (a, b) = rng.trim().split_once("..=")?;
    let (lo, hi) = (a.trim().parse::<i64>().ok()?, b.trim().parse::<i64>().ok()?);
    Some((pn, Domain::range(lo, hi)))
}

fn parse_doc_domains<'a>(src: &'a str, fn_line: usize, mutated_pre: &BTreeSet<&str>) -> BTreeMap<&'a str, Domain> {
    let mut doc_doms = BTreeMap::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut dl = fn_line.saturating_sub(1);
    while dl > 0 {
        let cur = lines.get(dl.saturating_sub(1)).map_or("", |s| s.trim());
        if cur.starts_with("///") {
            if let Some((pn, dom)) = parse_one_domain_comment(cur, mutated_pre) {
                doc_doms.insert(pn, dom);
            }
            dl = dl.saturating_sub(1);
        } else if cur.starts_with("#[") {
            dl = dl.saturating_sub(1);
        } else {
            break;
        }
    }
    doc_doms
}

fn bind_all_sig_params<'a>(
    ml: &mut MealyLower<'a>,
    sig: (usize, usize),
    doc_doms: &BTreeMap<&str, Domain>,
    used_ids: &BTreeSet<&str>,
) {
    let (mut ps_i, sig_e) = sig;
    if is_sym(ml.toks, ps_i, "<") {
        ps_i = skip_pair(ml.toks, ps_i, "<", ">").min(sig_e);
    }
    if !is_sym(ml.toks, ps_i, "(") {
        return;
    }
    let pe = skip_pair(ml.toks, ps_i, "(", ")").min(sig_e);
    let (mut k, pend) = (ps_i + 1, pe.saturating_sub(1));
    while k < pend {
        let nxt = find_top_sym(ml.toks, k, pend, ",").unwrap_or(pend);
        if let Some(col) = find_top_sym(ml.toks, k, nxt, ":") {
            if let Some(pname) = id_at(ml.toks, col.saturating_sub(1)).filter(|&w| w != "_" && w != "self") {
                bind_sig_param_mealy(ml, pname, col + 1, nxt, doc_doms, used_ids);
            }
        }
        k = (nxt + 1).min(pend);
    }
}

/// Extract a bounded `for`/`while` Mealy loop `(loop_pos, hb, be)` with its dominating pre-loop
/// invariants into an `abstract_eval::Program` and formally verify it via `crate::verify_program`,
/// returning `Err((broken_line, blocker_detail, fix_suggestion))` on every rejected loop.
pub(crate) fn prove_mealy_loop_diag(
    src: &str,
    toks: &[LT],
    f: &FnRec,
    span: (usize, usize, usize),
    env: MealyCrateEnv<'_>,
    arch: ArchProfile,
    fe_opts: RustFeOptions,
) -> Result<(), (usize, String, String)> {
    let (consts, arr_consts, ctor_arrs, proven_callees, unverified_fns) = env;
    let (loop_pos, hb, be) = span;
    let loop_line = crate::perf_lint::line_at(toks, loop_pos, f.line).max(1);
    if let Some(uk) = (loop_pos..be)
        .find(|&k| is_id(toks, k, "unsafe"))
        .or_else(|| (f.body.0..loop_pos).find(|&k| is_id(toks, k, "unsafe")))
    {
        let uln = crate::perf_lint::line_at(toks, uk, loop_line);
        let brk = uln.max(loop_line);
        return Err((
            brk,
            format!("MealyUnsafe(unsafe block at L{uln})"),
            format!("isolate safe slice step or replace unsafe block at L{uln} (loop L{brk})"),
        ));
    }
    let blocked_call = (loop_pos..be).find_map(|k| {
        let free = !(k > 0 && is_sym(toks, k - 1, "."))
            && (is_sym(toks, k + 1, "(") || (is_sym(toks, k + 1, "::") && is_sym(toks, k + 2, "<")));
        let nm = free.then(|| id_at(toks, k)).flatten()?;
        (nm == f.short_name || (unverified_fns.contains(nm) && !proven_callees.contains(nm))).then_some((k, nm))
    });
    if let Some((ck, nm)) = blocked_call {
        let cln = crate::perf_lint::line_at(toks, ck, loop_line).max(loop_line);
        let pair = if nm == f.short_name {
            (
                format!("MealyCall(recursive call '{nm}' at L{cln})"),
                format!("replace recursive call `{nm}` at L{cln} with bounded worklist/slice pass"),
            )
        } else {
            (
                format!("MealyCall(unverified callee '{nm}' at L{cln})"),
                format!("prove or inline unverified callee `{nm}` called at L{cln}, or bound its slice params"),
            )
        };
        return Err((cln, pair.0, pair.1));
    }
    let bs_inner = f.body.0 + usize::from(is_sym(toks, f.body.0, "{"));
    let (mut mutated_pre, mut resized_all) = (BTreeSet::new(), BTreeSet::new());
    collect_mutated_and_resized_lt(toks, bs_inner, loop_pos, &mut mutated_pre, &mut resized_all);
    let mut mutated_loop = BTreeSet::new();
    collect_mutated_and_resized_lt(toks, loop_pos, be, &mut mutated_loop, &mut resized_all);

    let mut defined_pre = BTreeSet::new();
    for k in f.sig.0..loop_pos {
        if let Some(w) = id_at(toks, k) {
            if is_sym(toks, k + 1, ":")
                || (k > f.body.0 && (is_id(toks, k - 1, "let") || is_id(toks, k - 1, "mut")))
                || (k > f.body.0 && is_sym(toks, k - 1, "(") && find_top_sym(toks, k, loop_pos, "=").is_some())
                || (k > f.body.0 && is_sym(toks, k - 1, ",") && find_top_sym(toks, k, loop_pos, "=").is_some())
            {
                defined_pre.insert(w);
            }
        }
    }

    let mut used_ids = BTreeSet::new();
    for k in f.body.0..be {
        if let Some(w) = id_at(toks, k) {
            used_ids.insert(w);
        }
    }

    let mut prog = Program::new(format!("{}__mealy_L{}", f.full_name, f.line));
    prog.simd_lanes = 1;
    prog.check_reg_budget = fe_opts.enforce_reg_budget;

    let mut ml = MealyLower {
        toks,
        consts,
        arr_consts,
        ctor_arrs,
        self_short: &f.short_name,
        proven_callees,
        unverified_fns,
        prog,
        vars: BTreeMap::new(),
        field_bufs: BTreeMap::new(),
        field_scalars: BTreeMap::new(),
        scratch_arrs: Vec::new(),
        resized: resized_all,
        stores: Vec::new(),
        cur_guard: None,
        next_region: 1,
        depth: 0,
        cur_line: f.line.max(1),
        node_lines: Vec::new(),
        fail_span: None,
    };

    let doc_doms = parse_doc_domains(src, f.line, &mutated_pre);
    bind_all_sig_params(&mut ml, f.sig, &doc_doms, &used_ids);
    scan_pre_loop_context(&mut ml, bs_inner, loop_pos, &mutated_pre, &used_ids);

    for &v in &mutated_pre {
        if !ml.resized.contains(v) && !ml.vars.contains_key(v) && used_ids.contains(v) {
            let pid = ml.prog.add_named_param(v, Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            ml.vars.insert(v, MealyVal::scalar(pid, MealyTy::from_name("usize")));
        }
    }

    let mut state_outs: Vec<&str> = Vec::new();
    for &v in &mutated_loop {
        if ml.resized.contains(v) || !defined_pre.contains(v) {
            continue;
        }
        if !ml.vars.contains_key(v) && used_ids.contains(v) {
            if state_outs.len() >= MAX_POLL_MEALY_REGS {
                let mln = (loop_pos..be)
                    .find(|&k| id_at(toks, k) == Some(v))
                    .map_or(loop_line, |k| crate::perf_lint::line_at(toks, k, loop_line))
                    .max(loop_line);
                return Err((
                    mln,
                    format!("MealyFrame(>{MAX_POLL_MEALY_REGS} mutated loop scalars at L{mln})"),
                    format!(
                        "pack loop accumulators into a fixed array or split pass to <= {MAX_POLL_MEALY_REGS} scalars at L{mln}"
                    ),
                ));
            }
            let pid = ml.prog.add_named_param(v, Domain::range(-1_048_576, 1_048_576));
            ml.vars.insert(v, MealyVal::scalar(pid, None));
            state_outs.push(v);
        } else if matches!(ml.vars.get(v), Some(MealyVal::Pay(MealyPay::Scalar(..))))
            && state_outs.len() < MAX_POLL_MEALY_REGS
        {
            state_outs.push(v);
        }
    }

    ml.set_line(loop_pos);
    ml.fail_span = None;
    if ml.exec_loop(loop_pos, hb, be, 0).is_none() {
        let (fs, fe, tag) = ml.fail_span.unwrap_or((loop_pos, hb, "loop header"));
        let bln = crate::perf_lint::line_at(toks, fs, loop_line).max(loop_line);
        let raw_snip = crate::perf_lint::clip_snippet(crate::perf_lint::src_line(src, bln), 42).replace('`', "'");
        let snip = if raw_snip.is_empty() { tag } else { raw_snip.as_str() };
        let has_unchk = (fs..fe).any(|k| {
            matches!(
                id_at(toks, k),
                Some("unwrap" | "expect" | "split_at" | "split_at_mut" | "swap_remove" | "remove" | "copy_from_slice")
            )
        });
        let has_tup = is_sym(toks, fs, "(") || is_id(toks, fs, "let");
        let fix = if has_unchk {
            format!("replace unchecked `.unwrap()`/`.split_at()` with `.get(..)` or pattern match at L{bln}")
        } else if has_tup {
            format!("hoist `&obj.field[..n]` before L{loop_line} or simplify tuple/slice binding at L{bln}")
        } else {
            format!("hoist `&obj.field[..n]` before L{loop_line} or extract inner step helper at L{bln}")
        };
        return Err((bln, format!("MealyAST(unsupported {tag} '{snip}' at L{bln})"), fix));
    }
    for v in state_outs {
        if let Some(&MealyVal::Pay(MealyPay::Scalar(id, _))) = ml.vars.get(v) {
            ml.prog.add_output(id);
        }
    }
    for st in ml.stores {
        if !ml.prog.outputs.contains(&st) {
            ml.prog.add_output(st);
        }
    }
    ml.node_lines.resize(ml.prog.nodes.len(), ml.cur_line);
    prune_unused_mealy_bufs(&mut ml.prog);
    let Err(verr) = verify_program(&ml.prog, arch, RefineConfig::default()) else {
        return Ok(());
    };
    let nln = |n: usize| ml.node_lines.get(n).copied().unwrap_or(loop_line).max(loop_line);
    let diag = match verr {
        VerifyError::OutOfBounds { node, idx_lo, idx_hi, limit } => {
            let ln = nln(node);
            (
                ln,
                format!("VerifyOOB(fault 0x01 at L{ln}: idx [{idx_lo}..={idx_hi}] vs 0..{limit})"),
                format!("guard slice indexing at L{ln} with `.get(idx)`/`.get_mut(idx)` or prove bound via `/// @domain`"),
            )
        }
        VerifyError::DivByZero { node } => {
            let ln = nln(node);
            (
                ln,
                format!("VerifyDiv(fault 0x08 at L{ln}: divisor may be 0)"),
                format!("guard divisor `!= 0` (or unsigned `.max(1)`) before `/` or `%` at L{ln}"),
            )
        }
        VerifyError::ShiftOverflow { node, lo, hi } => {
            let ln = nln(node);
            (
                ln,
                format!("VerifyShift(fault 0x04 at L{ln}: shift [{lo}..={hi}])"),
                format!("mask shift amount with `& 31` or `& 63` at L{ln}"),
            )
        }
        VerifyError::RegisterSpill { profile, peak_gprs, max_gprs, peak_vecs, max_vecs } => (
            loop_line,
            format!("RegisterSpill({peak_gprs}/{max_gprs} GPRs, {peak_vecs}/{max_vecs} vecs at L{loop_line})"),
            crate::rust_fe::prescribe_register_spill(profile, peak_gprs, max_gprs, peak_vecs, max_vecs),
        ),
        VerifyError::CounterexampleFound { node, fault, inputs } => {
            let ln = nln(node);
            let mut inp = String::from("[");
            for (ix, v) in inputs.iter().take(4).enumerate() {
                if ix > 0 {
                    inp.push_str(", ");
                }
                let _ = core::fmt::Write::write_fmt(&mut inp, format_args!("{v}"));
            }
            if inputs.len() > 4 {
                inp.push_str(", ...");
            }
            inp.push(']');
            let next_sh = matches!(ml.prog.nodes.get(node + 1), Some(Op::ShlVar(..) | Op::ShrVar(..)));
            let pkind = match ml.prog.nodes.get(node) {
                Some(&Op::PanicIfZero(_, k)) => k,
                _ => 0,
            };
            if (fault & crate::simd_fuzz::FAULT_OOB) != 0 && !next_sh {
                (
                    ln,
                    format!("VerifyOOB(fault 0x{fault:02x} at L{ln}: {inp})"),
                    format!("guard slice indexing at L{ln} with `.get(idx)`/`.get_mut(idx)` or prove bound via `/// @domain`"),
                )
            } else if (fault & crate::simd_fuzz::FAULT_DIV0) != 0 {
                (
                    ln,
                    format!("VerifyDiv(fault 0x{fault:02x} at L{ln}: {inp})"),
                    format!("guard divisor `!= 0` (or unsigned `.max(1)`) before `/` or `%` at L{ln}"),
                )
            } else if (fault & crate::simd_fuzz::FAULT_SHIFT) != 0 || next_sh {
                (
                    ln,
                    format!("VerifyShift(fault 0x04 at L{ln}: {inp})"),
                    format!("mask shift amount with `& 31` or `& 63` at L{ln}"),
                )
            } else if pkind == 2 {
                (
                    ln,
                    format!("VerifyOOB(fault 0x01/0x{fault:02x} slice range at L{ln}: {inp})"),
                    format!("guard subslice/index at L{ln} with `.get(lo..hi)` or prove bound via `/// @domain`"),
                )
            } else if pkind == 4 {
                (
                    ln,
                    format!("VerifyUnderflow(fault 0x{fault:02x} unsigned sub at L{ln}: {inp})"),
                    format!("replace `-` at L{ln} with `.saturating_sub(` or `.wrapping_sub(` (or guard `lhs >= rhs`)"),
                )
            } else {
                (
                    ln,
                    format!("VerifyFault(fault 0x{fault:02x} {} at L{ln}: {inp})", crate::simd_fuzz::fault_name(fault)),
                    format!("replace panicking/overflowing op at L{ln} with `.get(..)` or `.wrapping_*`"),
                )
            }
        }
        VerifyError::IntOverflow { node } => {
            let ln = nln(node);
            (
                ln,
                format!("VerifyOverflow(signed overflow at L{ln})"),
                format!("use `.wrapping_add`/`.saturating_add` or widen accumulator at L{ln}"),
            )
        }
        VerifyError::ExplicitPanic { node } => {
            let ln = nln(node);
            (
                ln,
                format!("VerifyPanic(reachable panic/unwrap at L{ln})"),
                format!("replace `.unwrap()`/`assert!` at L{ln} with pattern match or `.get(..)`"),
            )
        }
        other => (
            loop_line,
            format!("VerifyErr({other} at L{loop_line})"),
            format!("bound loop memory/slice domains before L{loop_line} via `/// @domain`"),
        ),
    };
    Err(diag)
}

fn parse_2d_array_sig(ml: &MealyLower<'_>, ts: usize, te: usize) -> Option<(usize, usize, MealyTy)> {
    if !is_sym(ml.toks, ts, "[") || skip_pair(ml.toks, ts, "[", "]") != te {
        return None;
    }
    let sc = find_top_sym(ml.toks, ts + 1, te - 1, ";")?;
    let (es, isc, cols, irb) = parse_const_array_span(ml.toks, ts + 1, ml.consts)?;
    if irb != sc {
        return None;
    }
    let rows = usize::try_from(eval_const(ml.toks, sc + 1, te - 1, ml.consts)?).ok()?;
    if rows == 0 || cols == 0 || rows.saturating_mul(cols) > MAX_SYM_SLICE_LEN {
        return None;
    }
    let elem = (isc == es + 1)
        .then(|| id_at(ml.toks, es))
        .flatten()
        .and_then(MealyTy::from_name)
        .unwrap_or(MealyTy::Int { bits: 32, unsigned: true, lo: 0, hi: 4_294_967_295 });
    Some((rows, cols, elem))
}

fn bind_sig_param_mealy<'a>(
    ml: &mut MealyLower<'a>,
    pname: &'a str,
    mut ts: usize,
    te: usize,
    doc_doms: &BTreeMap<&str, Domain>,
    used_ids: &BTreeSet<&str>,
) {
    let mut is_ref = false;
    let mut is_mut = false;
    if is_sym(ml.toks, ts, "&") {
        is_ref = true;
        ts += 1;
        if is_id(ml.toks, ts, "mut") {
            is_mut = true;
            ts += 1;
        }
    }
    if ts == te.saturating_sub(1) {
        if let Some(mty) = id_at(ml.toks, ts).and_then(MealyTy::from_name) {
            let dom = doc_doms.get(pname).copied().unwrap_or_else(|| mty.domain());
            let pid = ml.prog.add_named_param(pname, dom);
            ml.vars.insert(pname, MealyVal::scalar(pid, Some(mty)));
            return;
        }
    }
    if !used_ids.contains(pname) && !doc_doms.contains_key(pname) {
        return;
    }
    if let Some((rows, cols, elem)) = parse_2d_array_sig(ml, ts, te) {
        let mb = ml.alloc_buf(pname, BufLen::Fixed2D(rows, cols), elem, is_mut);
        ml.vars.insert(pname, MealyVal::buf(mb));
        return;
    }
    if let Some((es, sc, len, rb)) = parse_const_array_span(ml.toks, ts, ml.consts) {
        if rb == te && len > 0 && len <= MAX_SYM_SLICE_LEN {
            let elem = (sc == es + 1)
                .then(|| id_at(ml.toks, es))
                .flatten()
                .and_then(MealyTy::from_name)
                .unwrap_or(MealyTy::Int { bits: 32, unsigned: true, lo: 0, hi: 4_294_967_295 });
            let mb = ml.alloc_buf(pname, BufLen::Fixed(len), elem, is_mut);
            ml.vars.insert(pname, MealyVal::buf(mb));
            return;
        }
    }
    if is_sym(ml.toks, ts, "[") && skip_pair(ml.toks, ts, "[", "]") == te {
        let elem = id_at(ml.toks, ts + 1)
            .and_then(MealyTy::from_name)
            .unwrap_or(MealyTy::Int { bits: 32, unsigned: true, lo: 0, hi: 4_294_967_295 });
        let dom = doc_doms
            .get(pname)
            .copied()
            .unwrap_or_else(|| Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        let ln = ml.prog.add_named_param(format!("slice_len:{pname}"), dom);
        let mb = ml.alloc_buf(pname, BufLen::Sym(ln), elem, is_mut);
        ml.vars.insert(pname, MealyVal::buf(mb));
        return;
    }
    let head_ty = id_at(ml.toks, ts).unwrap_or("");
    let is_buf_wrap = (is_ref && matches!(head_ty, "str" | "String"))
        || matches!(
            head_ty,
            "String" | "Vec" | "Vector" | "VectorUsize" | "BytesMut" | "ArrayVector" | "Lease" | "LeaseMut" | "impl"
        );
    if is_buf_wrap {
        let ln = ml.prog.add_named_param(
            format!("slice_len:{pname}"),
            Domain::range(0, MAX_SYM_SLICE_LEN as i64),
        );
        let elem = MealyTy::from_name("u8").unwrap_or(MealyTy::Float);
        let mb = ml.alloc_buf(pname, BufLen::Sym(ln), elem, is_mut);
        ml.vars.insert(pname, MealyVal::buf(mb));
    }
}

fn scan_enclosing_for<'a>(ml: &mut MealyLower<'a>, i: usize, hb: usize) {
    let Some(in_pos) = (i + 1..hb).find(|&k| is_id(ml.toks, k, "in")) else {
        return;
    };
    let (rs, re) = strip_lt_parens(ml.toks, in_pos + 1, hb);
    let dot = find_top_sym(ml.toks, rs, re, "..=").or_else(|| find_top_sym(ml.toks, rs, re, ".."));
    if let Some(dp) = dot {
        let _ = ml.exec_for_range(i + 1, in_pos, rs, dp, re);
    } else {
        let _ = ml.bind_iter_header(i + 1, in_pos, rs, re);
    }
}

fn scan_preceding_while<'a>(ml: &mut MealyLower<'a>, bs: usize, i: usize, hb: usize, be: usize, loop_pos: usize) {
    let Some((iv_nm, len_node)) = ml.detect_stride_while(i + 1, hb, hb + 1, be.saturating_sub(1)) else {
        return;
    };
    let mutated_after = (be..loop_pos).any(|k| {
        id_at(ml.toks, k) == Some(iv_nm)
            && (match_assign_lt(ml.toks, k + 1, loop_pos).is_some()
                || (k >= be + 2 && is_sym(ml.toks, k - 2, "&") && is_id(ml.toks, k - 1, "mut")))
    });
    let zero_init_before = (bs..i).any(|k| {
        id_at(ml.toks, k) == Some(iv_nm) && {
            let nxt = k + 1 + usize::from(is_sym(ml.toks, k + 1, ")"));
            (is_sym(ml.toks, k + 1, "=") && matches!(tk(ml.toks, k + 2), Some(TK::Int(0, _))))
                || (nxt < i && is_sym(ml.toks, nxt, "="))
        }
    });
    if !mutated_after && zero_init_before {
        let post = ml.prog.add_named_param(iv_nm, Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        let le = ml.push_g(Op::Cmp(CmpKind::Le, post, len_node));
        ml.cur_guard = ml.and_guard(ml.cur_guard, (le, true));
        ml.vars.insert(iv_nm, MealyVal::scalar(post, MealyTy::from_name("usize")));
    }
}

fn scan_pre_if<'a>(
    ml: &mut MealyLower<'a>,
    i: usize,
    hb: usize,
    be_raw: usize,
    loop_pos: usize,
    mutated_pre: &BTreeSet<&str>,
) -> usize {
    let clean_cond = !(i + 1..hb).any(|k| id_at(ml.toks, k).is_some_and(|w| mutated_pre.contains(w)));
    if be_raw > loop_pos {
        if clean_cond && !is_id(ml.toks, i + 1, "let") {
            if let Some((c, _)) = ml.eval_scalar(i + 1, hb) {
                ml.cur_guard = ml.and_guard(ml.cur_guard, (c, true));
            }
        }
        return hb + 1;
    }
    let be = be_raw.min(loop_pos);
    let diverges = (hb + 1..be.saturating_sub(1)).any(|k| is_id(ml.toks, k, "return"));
    if diverges && !is_id(ml.toks, be, "else") && clean_cond {
        if let Some((c, _)) = ml.eval_scalar(i + 1, hb) {
            ml.cur_guard = ml.and_guard(ml.cur_guard, (c, false));
        }
    }
    be
}

fn prune_unused_mealy_bufs(prog: &mut Program) {
    let nb = prog.bufs.len();
    if nb == 0 {
        return;
    }
    let mut used = vec![false; nb];
    for &op in &prog.nodes {
        let bid = match op {
            Op::Load { buf, .. }
            | Op::Store { buf, .. }
            | Op::Alloc { buf, .. }
            | Op::Free(buf)
            | Op::CheckGen { buf, .. } => Some(usize::from(buf)),
            _ => None,
        };
        if let Some(slot) = bid.and_then(|b| used.get_mut(b)) {
            *slot = true;
        }
    }
    if used.iter().all(|&u| u) {
        return;
    }
    let mut remap = vec![0u8; nb];
    let mut kept = Vec::with_capacity(nb);
    for (old, mut spec) in prog.bufs.drain(..).enumerate() {
        if used.get(old).copied().unwrap_or(false) {
            let nid = kept.len() as u8;
            if let Some(rslot) = remap.get_mut(old) {
                *rslot = nid;
            }
            spec.id = nid;
            kept.push(spec);
        }
    }
    prog.bufs = kept;
    for op in &mut prog.nodes {
        match op {
            Op::Load { buf, .. }
            | Op::Store { buf, .. }
            | Op::Alloc { buf, .. }
            | Op::Free(buf)
            | Op::CheckGen { buf, .. } => {
                *buf = remap.get(usize::from(*buf)).copied().unwrap_or(*buf);
            }
            _ => {}
        }
    }
}

fn scan_pre_ctrl<'a>(
    ml: &mut MealyLower<'a>,
    bs: usize,
    i: usize,
    hb: usize,
    loop_pos: usize,
    mutated_pre: &BTreeSet<&str>,
    used_ids: &BTreeSet<&str>,
) -> usize {
    let be_raw = skip_pair(ml.toks, hb, "{", "}");
    if is_id(ml.toks, i, "if") {
        return scan_pre_if(ml, i, hb, be_raw, loop_pos, mutated_pre);
    }
    if be_raw > loop_pos {
        if is_id(ml.toks, i, "for") {
            scan_enclosing_for(ml, i, hb);
        } else if is_id(ml.toks, i, "fn") {
            bind_all_sig_params(ml, (i + 2, hb), &BTreeMap::new(), used_ids);
        }
        return hb + 1;
    }
    if is_id(ml.toks, i, "while") {
        scan_preceding_while(ml, bs, i, hb, be_raw, loop_pos);
    }
    be_raw.min(loop_pos)
}

fn scan_pre_loop_context<'a>(
    ml: &mut MealyLower<'a>,
    bs: usize,
    loop_pos: usize,
    mutated_pre: &BTreeSet<&str>,
    used_ids: &BTreeSet<&str>,
) {
    let mut i = bs;
    while i < loop_pos {
        if matches!(id_at(ml.toks, i), Some("for" | "while" | "loop" | "if" | "match" | "fn")) {
            let hb = skip_to_lbrace(ml.toks, i + 1, loop_pos);
            if hb < loop_pos {
                i = scan_pre_ctrl(ml, bs, i, hb, loop_pos, mutated_pre, used_ids);
                continue;
            }
        }
        if is_id(ml.toks, i, "let") {
            let se = skip_stmt(ml.toks, i, loop_pos);
            if let Some(eq) = find_top_sym(ml.toks, i + 1, se, "=") {
                let pat_end = find_top_sym(ml.toks, i + 1, eq, ":").unwrap_or(eq);
                bind_pre_loop_let_pair(ml, i + 1, pat_end, eq + 1, se, mutated_pre);
            }
            i = (se + 1).min(loop_pos);
            continue;
        }
        let se = skip_stmt(ml.toks, i, loop_pos);
        i = (se + 1).min(loop_pos).max(i + 1);
    }
}

fn bind_struct_array_fields<'a>(ml: &mut MealyLower<'a>, vname: &'a str, rs: usize, re: usize) -> bool {
    let (rs, re) = strip_lt_parens(ml.toks, rs, re);
    if re < rs + 3 || id_at(ml.toks, rs).is_none() || !is_sym(ml.toks, rs + 1, "{") {
        return false;
    }
    if skip_pair(ml.toks, rs + 1, "{", "}") != re {
        return false;
    }
    let (mut k, lim, mut any) = (rs + 2, re - 1, false);
    while k < lim {
        let nxt = find_top_sym(ml.toks, k, lim, ",").unwrap_or(lim);
        if let Some(col) = find_top_sym(ml.toks, k, nxt, ":") {
            if let Some(fname) = id_at(ml.toks, col.saturating_sub(1)) {
                if let Some(mb) = ml.parse_local_array_init(col + 1, nxt) {
                    ml.field_bufs.insert((vname, fname), mb);
                    any = true;
                }
            }
        }
        k = (nxt + 1).min(lim);
    }
    any
}

fn bind_pre_loop_let_pair<'a>(
    ml: &mut MealyLower<'a>,
    ps: usize,
    pe: usize,
    rs: usize,
    re: usize,
    mutated_pre: &BTreeSet<&str>,
) {
    if ps >= pe || rs >= re {
        return;
    }
    if is_sym(ml.toks, ps, "(")
        && skip_pair(ml.toks, ps, "(", ")") == pe
        && is_sym(ml.toks, rs, "(")
        && skip_pair(ml.toks, rs, "(", ")") == re
    {
        let (mut pk, plim, mut rk, rlim) = (ps + 1, pe - 1, rs + 1, re - 1);
        while pk < plim && rk < rlim {
            let pnxt = find_top_sym(ml.toks, pk, plim, ",").unwrap_or(plim);
            let rnxt = find_top_sym(ml.toks, rk, rlim, ",").unwrap_or(rlim);
            bind_pre_loop_let_pair(ml, pk, pnxt, rk, rnxt, mutated_pre);
            pk = (pnxt + 1).min(plim);
            rk = (rnxt + 1).min(rlim);
        }
        return;
    }
    let vp = ps + usize::from(is_id(ml.toks, ps, "mut"));
    let Some(vname) = id_at(ml.toks, vp).filter(|&w| w != "_" && vp + 1 == pe) else {
        return;
    };
    if let Some(mb) = ml.parse_local_array_init(rs, re) {
        ml.vars.insert(vname, MealyVal::buf(mb));
        return;
    }
    if is_sym(ml.toks, rs, "[")
        && skip_pair(ml.toks, rs, "[", "]") == re
        && !span_has_hazard_tok(ml.toks, rs + 1, re - 1)
    {
        if let Some(val) = ml.eval_array_lit(rs, re) {
            ml.vars.insert(vname, val);
            return;
        }
    }
    if bind_struct_array_fields(ml, vname, rs, re) {
        return;
    }
    if !ml.resized.contains(vname) {
        if let Some(mb) = try_parse_same_len_vec(ml, rs, re) {
            ml.vars.insert(vname, MealyVal::buf(mb));
            return;
        }
    }
    if ml.is_vec_init(rs, re) {
        let ln = ml.prog.add_named_param("__resz_len", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
        if let Some(u32_ty) = MealyTy::from_name("u32") {
            let mb = ml.alloc_buf("__resz_vec", BufLen::Sym(ln), u32_ty, true);
            ml.vars.insert(vname, MealyVal::buf(mb));
            return;
        }
    }
    if !mutated_pre.contains(vname) && !span_has_hazard_tok(ml.toks, rs, re) {
        if let Some(val) = ml.eval_val(rs, re) {
            ml.vars.insert(vname, val);
        }
        return;
    }
    if !mutated_pre.contains(vname) && is_sym(ml.toks, rs, "&") && is_sym(ml.toks, re.saturating_sub(1), "]") {
        let is_mut = is_id(ml.toks, rs + 1, "mut");
        if find_closing_delim_open(ml.toks, rs, re, "[", "]").is_some_and(|lb| {
            find_top_sym(ml.toks, lb + 1, re - 1, "..").is_some()
                || find_top_sym(ml.toks, lb + 1, re - 1, "..=").is_some()
        }) {
            let ln = ml.prog.add_named_param("__pre_sub_len", Domain::range(0, MAX_SYM_SLICE_LEN as i64));
            if let Some(u32_ty) = MealyTy::from_name("u32") {
                let mb = ml.alloc_buf("__pre_sub", BufLen::Sym(ln), u32_ty, is_mut);
                ml.vars.insert(vname, MealyVal::buf(mb));
            }
        }
    }
}

fn find_collect_dot_pos(toks: &[LT], rs: usize, re: usize) -> Option<usize> {
    if re < rs + 4 || !is_sym(toks, re - 2, "(") || !is_sym(toks, re - 1, ")") {
        return None;
    }
    let mut cpos = re - 3;
    if is_sym(toks, cpos, ">") {
        let mut d = 1usize;
        while cpos > rs && d > 0 {
            cpos -= 1;
            if is_sym(toks, cpos, ">") {
                d += 1;
            } else if is_sym(toks, cpos, "<") {
                d -= 1;
            }
        }
        if d == 0 && cpos >= rs + 2 && is_sym(toks, cpos - 1, "::") {
            cpos -= 2;
        }
    }
    (is_id(toks, cpos, "collect") && cpos > rs && is_sym(toks, cpos - 1, ".")).then_some(cpos - 1)
}

fn try_parse_same_len_vec(ml: &mut MealyLower<'_>, rs: usize, re: usize) -> Option<MealyBuf> {
    let (rs, re) = strip_lt_parens(ml.toks, rs, re);
    for k in rs..re {
        if is_id(ml.toks, k, "vec") && is_sym(ml.toks, k + 1, "!") && is_sym(ml.toks, k + 2, "[") {
            let pe = skip_pair(ml.toks, k + 2, "[", "]").min(re);
            let sc = find_top_sym(ml.toks, k + 3, pe.saturating_sub(1), ";")?;
            let (ln, _) = ml.eval_scalar(sc + 1, pe.saturating_sub(1))?;
            let u32_ty = MealyTy::from_name("u32")?;
            return Some(ml.alloc_buf("__vec_n", BufLen::Sym(ln), u32_ty, true));
        }
    }
    let base_e = find_collect_dot_pos(ml.toks, rs, re)?;
    if let Some(dot_iter) = (rs..base_e).find(|&k| is_sym(ml.toks, k, ".") && is_id(ml.toks, k + 1, "iter")) {
        let src_b = ml.resolve_buf_expr(rs, dot_iter)?;
        let ln = ml.buf_len_node(src_b);
        return Some(ml.alloc_buf("__vec_map", BufLen::Sym(ln), src_b.elem, true));
    }
    let (bs0, be0) = strip_lt_parens(ml.toks, rs, base_e);
    let dp = find_top_sym(ml.toks, bs0, be0, "..")?;
    if eval_const(ml.toks, bs0, dp, ml.consts) != Some(0) {
        return None;
    }
    let (ln, _) = ml.eval_scalar(dp + 1, be0)?;
    let usize_ty = MealyTy::from_name("usize")?;
    Some(ml.alloc_buf("__vec_iota", BufLen::Sym(ln), usize_ty, true))
}
