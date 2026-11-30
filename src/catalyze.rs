use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::Path;
use std::time::Instant;
use crate::abstract_eval::{ArchProfile, VerifyError};
use crate::common::{is_ident_continue, lookup_scalar_meta};
use crate::ntf1::verify_ntf1_source;
use crate::perf_lint::{
    clip_snippet, collect_crate_items, const_for_trip_count, eval_const, find_top_sym, fmt_replace_hint,
    id_at, is_id, is_pow2_or_const_denom, is_sym, line_at, load_crate_sources, parse_const_array_span,
    skip_pair, skip_stmt, skip_to_lbrace, sl, src_line, stmt_end_line, strip_lt_parens, tk, CollectOut,
    ConstMap, CpuProfile, FnRec, PerfOptions, LT, TK, };
use crate::rust_fe::{verify_rust_functions_mono, verify_rust_functions_with_opts, RustFeOptions};
use crate::simd_fuzz::RefineConfig;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CatalyzeBlocker { StructFieldIndex, EarlyBranch, RuntimeDivMod, MixedSerialScc, HorizontalBallot }
impl CatalyzeBlocker {
    #[must_use]
    pub const fn code(self) -> &'static str {
        const CODES: [&str; 5] = [
            "StructFieldIndex", "EarlyBranch", "RuntimeDivMod", "MixedSerialScc", "HorizontalBallot",
        ];
        CODES[self as usize] } }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DomainPatch {
    pub param: String, pub lo: i64, pub hi: i64, pub fn_line: usize, pub source: String,
    pub patch_hint: String, }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatalyzeHint {
    pub file: String, pub fn_name: String, pub fn_line: usize, pub line: usize, pub end_line: usize,
    pub rule: String, pub blockers: Vec<CatalyzeBlocker>, pub live_vecs: usize, pub vec_regs: usize,
    pub k_unroll: usize, pub tile_bytes: usize, pub net_cycles_saved: i64,
    pub domain_patches: Vec<DomainPatch>, pub replacement_patch: String,
    pub ntf1_spec: String, pub ntf1_verified: bool, }
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CensoredLoopRec {
    pub(crate) file: String,
    pub(crate) line: usize,
    pub(crate) broken_line: usize,
    pub(crate) fn_name: String,
    pub(crate) blockers: Vec<String>,
    pub(crate) weight: u64,
    pub(crate) fix_hint: String,
}
pub(crate) fn weighted_m_obs_permille(
    proven_w: u64, censored_w: u64, proven_cnt: usize, censored_cnt: usize,
) -> u32 {
    let total = proven_w.saturating_add(censored_w);
    if total > 0 { ((proven_w.min(total) as u128 * 1000) / total as u128) as u32 }
    else if proven_cnt > 0 && censored_cnt == 0 { 1000 } else { 0 } }
#[derive(Clone, Debug)]
pub struct CatalyzeReport {
    pub profile: CpuProfile, pub files_scanned: usize, pub lines_scanned: usize, pub fns_scanned: usize,
    pub proven_fns: usize, pub proven_horiz_kernels: usize, pub horizontal_candidates: usize,
    pub censored_hot_loops: usize, pub observed_coverage_pct: u8, pub proven_core_weight: u64,
    pub censored_core_weight: u64, pub host_shell_fns: usize, pub m_obs_permille: u32,
    pub suppressed_cold_or_tiny: usize, pub elapsed_us: u64, pub hints: Vec<CatalyzeHint>,
    pub(crate) proven_fn_weights: Vec<(String, String, u64)>,
    pub(crate) proven_cert_rows: Vec<(String, String, usize, u64)>,
    pub(crate) censored_entries: Vec<CensoredLoopRec>,
    pub(crate) spill_blockers: Vec<(String, String, usize, String)>, }
impl CatalyzeReport {
    #[must_use]
    pub fn format_report(&self, max_hints: usize) -> String {
        let mut s = String::new();
        let _ = writeln!(
            s,
            "[PERF-CATALYZE] profile={} simd={} vec_regs={} files={} fns={} proven={} hints={} \
             suppressed={} wall={:.3}ms",
            self.profile.name, self.profile.simd, self.profile.vec_regs, self.files_scanned,
            self.fns_scanned, self.proven_fns, self.hints.len(), self.suppressed_cold_or_tiny,
            (self.elapsed_us as f64) / 1000.0 );
        let _ = writeln!(
            s,
            "[PERF-WALD-CENSORSHIP] proven={} proven_horiz={} horiz_catalyzable={} \
             censored_hot_loops={} observed_pct={}%",
            self.proven_fns, self.proven_horiz_kernels, self.horizontal_candidates,
            self.censored_hot_loops, self.observed_coverage_pct );
        for h in self.hints.iter().take(max_hints) {
            let blks: Vec<&str> = h.blockers.iter().map(|b| b.code()).collect();
            let _ = writeln!(
                s,
                "[PERF-CATALYZE] {} {}:L{}..L{} fn={} blockers=[{}] live_vecs={}/{} k_unroll={} \
                 tile_bytes={} net_cycles_saved={} ntf1_ok={}",
                h.rule, h.file, h.line, h.end_line, h.fn_name, blks.join(","),
                h.live_vecs, h.vec_regs, h.k_unroll, h.tile_bytes, h.net_cycles_saved, h.ntf1_verified );
            let _ = writeln!(s, "  patch: {}", h.replacement_patch);
            for dp in &h.domain_patches {
                let _ = writeln!(s, "  domain: {} ({})", dp.patch_hint, dp.source); } }
        s } }
/// Sethi-Ullman spill-free lane budget `K* in {1, 2, 4, 8}` against `profile.vec_regs`.
#[must_use]
pub fn sethi_ullman_k_unroll(live_vecs: usize, inv_regs: usize, vec_regs: usize) -> usize {
    let (lv, inv, mut ans) = (live_vecs.max(1).min(64), inv_regs.min(64), 1usize);
    for sh in 0..4usize {
        let k = 1usize << sh;
        if inv + (k * lv) + 2 <= vec_regs { ans = k; }
    }
    ans
}
type DomRange = (i64, i64);
const ENGLER_MIN_TRIPS: usize = 16;
const L1D_TILE_MAX_BYTES: usize = 2048;
fn ty_bounds(ty: &str) -> Option<DomRange> {
    lookup_scalar_meta(ty).map(|m| (m.lo, m.hi)) }
fn is_unsigned_ty(ty: &str) -> bool {
    lookup_scalar_meta(ty).is_some_and(|m| m.unsigned) }
fn let_binding_name(toks: &[LT], k: usize) -> Option<(usize, &str)> {
    if !is_id(toks, k, "let") { return None; }
    let v = k + 1 + usize::from(is_id(toks, k + 1, "mut"));
    id_at(toks, v).map(|nm| (v, nm)) }
fn is_assign_op(toks: &[LT], k: usize, include_div: bool) -> bool {
    matches!(tk(toks, k), Some(TK::Sym("=" | "+=" | "-=" | "*=")))
        || (include_div && matches!(tk(toks, k), Some(TK::Sym("/=" | "%="))))
        || (matches!(tk(toks, k), Some(TK::Sym("^" | "&" | "|"))) && is_sym(toks, k + 1, "=")) }
fn try_refine_assert(
    env: &mut BTreeMap<String, DomRange>,
    toks: &[LT],
    i: usize,
    consts: &ConstMap,
) -> Option<usize> {
    if !matches!(id_at(toks, i), Some("assert" | "debug_assert")) || !is_sym(toks, i + 1, "!") {
        return None; }
    let pe = skip_pair(toks, i + 2, "(", ")");
    let ce = find_top_sym(toks, i + 3, pe.saturating_sub(1), ",").unwrap_or(pe.saturating_sub(1));
    refine_guard_cond(env, toks, i + 3, ce, true, consts);
    Some(pe) }
fn make_domain_patch(fn_line: usize, param: &str, d: DomRange, source: String) -> DomainPatch {
    let patch_hint = format!("replace L{fn_line}..L{fn_line}: `/// @domain {param}: {}..={}`", d.0, d.1);
    DomainPatch { param: param.to_string(), lo: d.0, hi: d.1, fn_line, source, patch_hint } }
fn profile_horiz_widths(profile: &CpuProfile) -> (usize, usize) {
    (profile.optimal_lanes(1), profile.optimal_lanes(4)) }
fn is_tighter_domain(d: DomRange, ty: &str) -> bool {
    let Some((flo, fhi)) = ty_bounds(ty) else { return false; };
    d.0 <= d.1 && d.0 > i64::MIN && d.1 < i64::MAX && (d.0 > flo || d.1 < fhi) }
fn join_dom(a: Option<DomRange>, b: Option<DomRange>) -> Option<DomRange> {
    let (x, y) = (a?, b?);
    Some((x.0.min(y.0), x.1.max(y.1))) }
fn meet_dom(a: Option<DomRange>, b: DomRange) -> Option<DomRange> {
    match a {
        Some(x) => {
            let (lo, hi) = (x.0.max(b.0), x.1.min(b.1));
            (lo <= hi).then_some((lo, hi)) }
        None => (b.0 <= b.1).then_some(b), } }
fn sig_param_spans(toks: &[LT], sig: (usize, usize)) -> Vec<(usize, usize)> {
    let (mut i, e) = sig;
    if is_sym(toks, i, "<") { i = skip_pair(toks, i, "<", ">").min(e); }
    if i >= e || !is_sym(toks, i, "(") { return Vec::new(); }
    let pe = skip_pair(toks, i, "(", ")").min(e);
    let (mut spans, mut k, end) = (Vec::new(), i + 1, pe.saturating_sub(1));
    while k < end {
        let next = find_top_sym(toks, k, end, ",").unwrap_or(end);
        spans.push((k, next));
        k = (next + 1).min(end); }
    spans }
fn parse_fn_params(toks: &[LT], sig: (usize, usize)) -> (bool, Vec<(String, String)>) {
    let (mut has_self, mut out) = (false, Vec::new());
    for (k, next) in sig_param_spans(toks, sig) {
        let seg = sl(toks, k, next);
        if seg.iter().any(|t| matches!(&t.k, TK::Id(w) if w == "self")) {
            has_self = true;
        } else if let Some(col) = find_top_sym(toks, k, next, ":") {
            let pname = id_at(toks, col.saturating_sub(1)).unwrap_or("");
            if !pname.is_empty() && pname != "_" {
                let ts = col + 1;
                let tname = if next == ts + 1 { id_at(toks, ts).unwrap_or("") } else { "" };
                out.push((pname.to_string(), tname.to_string())); } } }
    (has_self, out) }
fn parse_i64_lit(toks: &[LT], s: usize, e: usize, consts: &ConstMap) -> Option<i64> {
    let (s, e) = strip_lt_parens(toks, s, e);
    if e == s + 1 {
        match tk(toks, s) {
            Some(TK::Int(v, _)) => i64::try_from(*v).ok(),
            Some(TK::Id(nm)) => consts.get(nm).and_then(|&(v, _)| i64::try_from(v).ok()),
            _ => None, }
    } else if e == s + 2 && is_sym(toks, s, "-") {
        if let Some(TK::Int(v, _)) = tk(toks, s + 1) {
            i64::try_from(*v).ok().and_then(i64::checked_neg)
        } else { None }
    } else {
        eval_const(toks, s, e, consts).and_then(|v| i64::try_from(v).ok()) } }
fn eval_expr_dom(
    toks: &[LT],
    s: usize,
    e: usize,
    env: &BTreeMap<String, DomRange>,
    consts: &ConstMap,
    depth: u8,
) -> Option<DomRange> {
    if depth >= 16 { return None; }
    let (s, e) = strip_lt_parens(toks, s, e);
    if s >= e { return None; }
    if let Some(v) = parse_i64_lit(toks, s, e, consts) { return Some((v, v)); }
    if e == s + 1 {
        return id_at(toks, s).and_then(|nm| env.get(nm).copied()); }
    if let Some(p) = find_top_sym(toks, s, e, "|") {
        let l = eval_expr_dom(toks, s, p, env, consts, depth + 1)?;
        let r = parse_i64_lit(toks, p + 1, e, consts)?;
        if l.0 >= 0 && r >= 0 {
            let hi_u = l.1 as u64;
            let hi = if hi_u < u64::MAX && (hi_u + 1).is_power_of_two() {
                l.1 | r
            } else {
                l.1.checked_add(r)? };
            return Some((l.0.max(r), hi)); }
        return None; }
    if let Some(p) = find_top_sym(toks, s, e, "&") {
        if p > s {
            if let Some(m) = parse_i64_lit(toks, p + 1, e, consts).filter(|&m| m >= 0) {
                let lh = eval_expr_dom(toks, s, p, env, consts, depth + 1).map(|d| d.1);
                return Some((0, lh.map_or(m, |h| h.min(m)))); }
            if let Some(m) = parse_i64_lit(toks, s, p, consts).filter(|&m| m >= 0) {
                let rh = eval_expr_dom(toks, p + 1, e, env, consts, depth + 1).map(|d| d.1);
                return Some((0, rh.map_or(m, |h| h.min(m)))); } } }
    if let Some(p) = find_top_sym(toks, s, e, "+") {
        let l = eval_expr_dom(toks, s, p, env, consts, depth + 1)?;
        let r = eval_expr_dom(toks, p + 1, e, env, consts, depth + 1)?;
        return Some((l.0.checked_add(r.0)?, l.1.checked_add(r.1)?)); }
    if let Some(p) = find_top_sym(toks, s, e, "%") {
        if let Some(c) = parse_i64_lit(toks, p + 1, e, consts).filter(|&c| c > 0) {
            let lo = eval_expr_dom(toks, s, p, env, consts, depth + 1).map_or(0, |d| d.0);
            if lo >= 0 { return Some((0, c - 1)); } } }
    if let Some(p) = find_top_sym(toks, s, e, ">>") {
        let l = eval_expr_dom(toks, s, p, env, consts, depth + 1)?;
        let sh = parse_i64_lit(toks, p + 1, e, consts)?;
        if l.0 >= 0 && (0..63).contains(&sh) {
            return Some((l.0 >> sh, l.1 >> sh)); } }
    if let Some(ap) = (s..e).rev().find(|&k| is_id(toks, k, "as")) {
        let dst = id_at(toks, ap + 1).unwrap_or("");
        let src_d = eval_expr_dom(toks, s, ap, env, consts, depth + 1);
        if matches!(dst, "u8" | "u16" | "bool") {
            let tb = ty_bounds(dst)?;
            return Some(src_d.filter(|d| d.0 >= tb.0 && d.1 <= tb.1).unwrap_or(tb)); }
        if let Some(sd) = src_d {
            if let Some(tb) = ty_bounds(dst) {
                if sd.0 >= tb.0 && sd.1 <= tb.1 { return Some(sd); } } }
        return None; }
    if e >= s + 5 && is_sym(toks, s + 1, "::") && is_id(toks, s + 2, "from") && is_sym(toks, s + 3, "(") {
        let pe = skip_pair(toks, s + 3, "(", ")");
        if pe == e {
            return eval_expr_dom(toks, s + 4, e - 1, env, consts, depth + 1); } }
    if e >= s + 4 && is_sym(toks, e - 1, ")") {
        let mut dot = None;
        let mut d = 0usize;
        for k in s..e {
            match tk(toks, k) {
                Some(TK::Sym("(" | "[" | "{")) => d += 1,
                Some(TK::Sym(")" | "]" | "}")) => d = d.saturating_sub(1),
                Some(TK::Sym(".")) if d == 0 => dot = Some(k),
                _ => {} } }
        if let Some(dp) = dot {
            if let Some(m) = id_at(toks, dp + 1) {
                if is_sym(toks, dp + 2, "(") && skip_pair(toks, dp + 2, "(", ")") == e {
                    let recv = eval_expr_dom(toks, s, dp, env, consts, depth + 1);
                    let arg = eval_expr_dom(toks, dp + 3, e - 1, env, consts, depth + 1);
                    if m == "min" {
                        if let Some(a) = arg {
                            if let Some(r) = recv {
                                return Some((r.0.min(a.0), r.1.min(a.1))); }
                            if a.0 >= 0 { return Some((0, a.1)); } }
                    } else if matches!(m, "wrapping_add" | "saturating_add") {
                        if let (Some(r), Some(a)) = (recv, arg) {
                            return Some((r.0.checked_add(a.0)?, r.1.checked_add(a.1)?)); } } } } } }
    None }
fn refine_guard_cond(
    env: &mut BTreeMap<String, DomRange>,
    toks: &[LT],
    s: usize,
    e: usize,
    truth: bool,
    consts: &ConstMap,
) {
    let (s, e) = strip_lt_parens(toks, s, e);
    if s >= e { return; }
    if let Some(p) = find_top_sym(toks, s, e, "&&") {
        if truth {
            refine_guard_cond(env, toks, s, p, true, consts);
            refine_guard_cond(env, toks, p + 1, e, true, consts); }
        return; }
    if let Some(p) = find_top_sym(toks, s, e, "||") {
        if !truth {
            refine_guard_cond(env, toks, s, p, false, consts);
            refine_guard_cond(env, toks, p + 1, e, false, consts); }
        return; }
    if is_sym(toks, s, "!") {
        refine_guard_cond(env, toks, s + 1, e, !truth, consts);
        return; }
    for k in s..e {
        if is_sym(toks, k, ".") && is_id(toks, k + 1, "contains") && is_sym(toks, k + 2, "(") && truth {
            let pe = skip_pair(toks, k + 2, "(", ")");
            let (rs, re) = strip_lt_parens(toks, s, k);
            let dot = find_top_sym(toks, rs, re, "..=").or_else(|| find_top_sym(toks, rs, re, ".."));
            if let Some(dp) = dot {
                if let (Some(lo), Some(hi_raw)) =
                    (parse_i64_lit(toks, rs, dp, consts), parse_i64_lit(toks, dp + 1, re, consts))
                {
                    let hi = if is_sym(toks, dp, "..=") { hi_raw } else { hi_raw.saturating_sub(1) };
                    let a0 = k + 3 + usize::from(is_sym(toks, k + 3, "&"));
                    if let Some(var) = id_at(toks, a0) {
                        if pe == a0 + 2 {
                            if let Some(nd) = meet_dom(env.get(var).copied(), (lo, hi)) {
                                env.insert(var.to_string(), nd); } } } } }
            return; } }
    for op in ["==", "!=", "<=", ">=", "<", ">"] {
        if let Some(p) = find_top_sym(toks, s, e, op) {
            let eff = if truth {
                op
            } else {
                match op { "==" => "!=", "!=" => "==", "<" => ">=", "<=" => ">", ">" => "<=", _ => "<" } };
            if p == s + 1 {
                if let (Some(var), Some(k)) = (id_at(toks, s), parse_i64_lit(toks, p + 1, e, consts)) {
                    let cur = env.get(var).copied();
                    let next = match eff {
                        "==" => meet_dom(cur, (k, k)),
                        "<" => meet_dom(cur, (i64::MIN, k.saturating_sub(1))),
                        "<=" => meet_dom(cur, (i64::MIN, k)),
                        ">" => meet_dom(cur, (k.saturating_add(1), i64::MAX)),
                        ">=" => meet_dom(cur, (k, i64::MAX)),
                        "!=" => cur.and_then(|d| {
                            if d.0 == k && d.0 < d.1 { Some((d.0 + 1, d.1)) }
                            else if d.1 == k && d.0 < d.1 { Some((d.0, d.1 - 1)) }
                            else { Some(d) }
                        }),
                        _ => cur, };
                    if let Some(nd) = next { env.insert(var.to_string(), nd); } } }
            return; } } }
fn block_has_early_exit(toks: &[LT], s: usize, e: usize) -> bool {
    (s..e).any(|k| matches!(id_at(toks, k), Some("return" | "break" | "continue"))) }
fn block_diverges_fn(toks: &[LT], s: usize, e: usize) -> bool {
    (s..e).any(|k| {
        matches!(id_at(toks, k), Some("return"))
            || (matches!(id_at(toks, k), Some("panic" | "unreachable")) && is_sym(toks, k + 1, "!"))
    }) }
fn parse_for_range_dom(toks: &[LT], hs: usize, hb: usize, consts: &ConstMap) -> Option<(String, DomRange)> {
    let var = id_at(toks, hs)?.to_string();
    if !is_id(toks, hs + 1, "in") { return None; }
    let (rs, re) = strip_lt_parens(toks, hs + 2, hb);
    let dp = find_top_sym(toks, rs, re, "..=").or_else(|| find_top_sym(toks, rs, re, ".."))?;
    let lo = parse_i64_lit(toks, rs, dp, consts)?;
    let hi_raw = parse_i64_lit(toks, dp + 1, re, consts)?;
    let hi = if is_sym(toks, dp, "..=") { hi_raw } else { hi_raw.checked_sub(1)? };
    (lo <= hi).then_some((var, (lo, hi))) }
struct CallArgEdge {
    caller_fi: usize,
    short: String,
    is_method: bool,
    args: Vec<Option<DomRange>>, }
fn scan_expr_calls(
    toks: &[LT],
    s: usize,
    e: usize,
    env: &BTreeMap<String, DomRange>,
    consts: &ConstMap,
    caller_fi: usize,
    edges: &mut Vec<CallArgEdge>,
) {
    let mut k = s;
    while k < e {
        if let Some(nm) = id_at(toks, k) {
            if !matches!(
                nm,
                "if" | "else" | "for" | "while" | "loop" | "match" | "return" | "let" | "Some" | "Ok" | "Err"
            ) && is_sym(toks, k + 1, "(")
            {
                let pe = skip_pair(toks, k + 1, "(", ")");
                let is_method = k > s && is_sym(toks, k - 1, ".");
                let mut args = Vec::new();
                let mut a = k + 2;
                let aend = pe.saturating_sub(1);
                while a < aend {
                    let nx = find_top_sym(toks, a, aend, ",").unwrap_or(aend);
                    if nx > a {
                        scan_expr_calls(toks, a, nx, env, consts, caller_fi, edges);
                        args.push(eval_expr_dom(toks, a, nx, env, consts, 0)); }
                    a = (nx + 1).min(aend); }
                edges.push(CallArgEdge { caller_fi, short: nm.to_string(), is_method, args });
                k = pe;
                continue; } }
        k += 1; } }
fn collect_caller_edges_block(
    toks: &[LT],
    s: usize,
    e: usize,
    env: &mut BTreeMap<String, DomRange>,
    consts: &ConstMap,
    caller_fi: usize,
    edges: &mut Vec<CallArgEdge>,
) {
    let mut i = s;
    while i < e {
        if let Some((v, nm)) = let_binding_name(toks, i) {
            let vname = nm.to_string();
            let se = skip_stmt(toks, i, e);
            if let Some(eq) = find_top_sym(toks, v, se, "=") {
                scan_expr_calls(toks, eq + 1, se, env, consts, caller_fi, edges);
                if let Some(d) = eval_expr_dom(toks, eq + 1, se, env, consts, 0) {
                    env.insert(vname, d); } }
            i = (se + 1).min(e);
            continue; }
        if is_id(toks, i, "if") {
            let hb = skip_to_lbrace(toks, i + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}");
                let mut tenv = env.clone();
                refine_guard_cond(&mut tenv, toks, i + 1, hb, true, consts);
                let te = be.saturating_sub(1);
                collect_caller_edges_block(toks, hb + 1, te, &mut tenv, consts, caller_fi, edges);
                if block_diverges_fn(toks, hb + 1, be.saturating_sub(1)) && !is_id(toks, be, "else") {
                    refine_guard_cond(env, toks, i + 1, hb, false, consts); }
                i = be;
                if is_id(toks, i, "else") && is_sym(toks, i + 1, "{") {
                    let ee = skip_pair(toks, i + 1, "{", "}");
                    let mut eenv = env.clone();
                    refine_guard_cond(&mut eenv, toks, i + 1, hb, false, consts);
                    let eend = ee.saturating_sub(1);
                    collect_caller_edges_block(toks, i + 2, eend, &mut eenv, consts, caller_fi, edges);
                    i = ee; }
                continue; } }
        if is_id(toks, i, "for") {
            let hb = skip_to_lbrace(toks, i + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}");
                let mut lenv = env.clone();
                if let Some((iv, d)) = parse_for_range_dom(toks, i + 1, hb, consts) {
                    lenv.insert(iv, d); }
                let le = be.saturating_sub(1);
                collect_caller_edges_block(toks, hb + 1, le, &mut lenv, consts, caller_fi, edges);
                i = be;
                continue; } }
        if matches!(id_at(toks, i), Some("while" | "loop")) {
            let hb = skip_to_lbrace(toks, i + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}");
                let mut lenv = env.clone();
                let le = be.saturating_sub(1);
                collect_caller_edges_block(toks, hb + 1, le, &mut lenv, consts, caller_fi, edges);
                i = be;
                continue; } }
        if let Some(pe) = try_refine_assert(env, toks, i, consts) {
            i = pe;
            continue; }
        let se = skip_stmt(toks, i, e);
        scan_expr_calls(toks, i, se, env, consts, caller_fi, edges);
        i = (se + 1).min(e); } }
fn scan_dominating_in_body_guards(
    toks: &[LT],
    body: (usize, usize),
    params: &[(String, String)],
    consts: &ConstMap,
) -> BTreeMap<String, DomRange> {
    let mut env = BTreeMap::new();
    for (p, ty) in params {
        if let Some(b) = ty_bounds(ty) { env.insert(p.clone(), b); } }
    let (mut i, e) = body;
    let pnames: BTreeSet<&str> = params.iter().map(|(p, _)| p.as_str()).collect();
    while i < e {
        if matches!(id_at(toks, i), Some("for" | "while" | "loop")) { break; }
        if let Some((v, nm)) = let_binding_name(toks, i) {
            let se = skip_stmt(toks, i, e);
            if let Some(eq) = find_top_sym(toks, v, se, "=") {
                if let Some(d) = eval_expr_dom(toks, eq + 1, se, &env, consts, 0) {
                    env.insert(nm.to_string(), d); } }
            i = (se + 1).min(e);
            continue; }
        if is_id(toks, i, "if") {
            let hb = skip_to_lbrace(toks, i + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}");
                if block_diverges_fn(toks, hb + 1, be.saturating_sub(1)) && !is_id(toks, be, "else") {
                    refine_guard_cond(&mut env, toks, i + 1, hb, false, consts);
                    i = be;
                    continue; } }
            break; }
        if let Some(pe) = try_refine_assert(&mut env, toks, i, consts) {
            i = (pe + 1).min(e);
            continue; }
        let se = skip_stmt(toks, i, e);
        let touches_param = (i..se).any(|k| id_at(toks, k).is_some_and(|w| pnames.contains(w)));
        if touches_param { break; }
        i = (se + 1).min(e); }
    let mut out = BTreeMap::new();
    for (p, ty) in params {
        if let Some(&d) = env.get(p) {
            if is_tighter_domain(d, ty) && (!is_unsigned_ty(ty) || d.0 >= 0) {
                out.insert(p.clone(), d); } } }
    out }
fn has_existing_domain_doc(src: &str, fn_line: usize, param: &str) -> bool {
    let lines: Vec<&str> = src.lines().collect();
    let needle = format!("@domain {param}:");
    let mut l = fn_line.saturating_sub(1);
    while l > 0 {
        let cur = lines.get(l - 1).map_or("", |s| s.trim());
        if cur.starts_with("///") || cur.starts_with("#[") {
            if cur.contains(&needle) { return true; }
            l -= 1;
        } else { break; } }
    false }
fn param_used_in_domain_op(toks: &[LT], body: (usize, usize), param: &str) -> bool {
    let (mut i, e) = body;
    let mut brk = 0usize;
    while i < e {
        match tk(toks, i) {
            Some(TK::Sym("[")) => brk += 1,
            Some(TK::Sym("]")) => brk = brk.saturating_sub(1),
            Some(TK::Id(w)) if w == param => {
                if brk > 0 { return true; }
                let mut prev = i;
                while prev > body.0 && is_sym(toks, prev - 1, "(") { prev -= 1; }
                if prev > body.0
                    && matches!(tk(toks, prev - 1), Some(TK::Sym("/" | "%" | "/=" | "%=" | "<<" | ">>")))
                {
                    return true; }
                if i > body.0 && matches!(tk(toks, i - 1), Some(TK::Sym(".." | "..="))) {
                    return true; } }
            _ => {} }
        i += 1; }
    false }
fn sanitize_ntf1_atom(prefix: &str, raw: &str) -> String {
    let mut out = String::from(prefix);
    for b in raw.bytes() {
        if is_ident_continue(b) {
            out.push(b as char);
        } else {
            out.push('_'); } }
    if out.len() == prefix.len() { out.push('0'); }
    out }
fn build_verified_ntf1(
    fn_name: &str,
    domains: &[DomainPatch],
    blockers: &[CatalyzeBlocker],
    k_unroll: usize,
    vec_regs: usize,
    b_lanes: usize,
) -> (String, bool) {
    let fn_atom = sanitize_ntf1_atom("fn_", fn_name);
    let mut spec = String::new();
    let _ = writeln!(spec, "NTF1 Catalyze.{fn_atom}");
    let mut dom_atoms = Vec::new();
    for dp in domains {
        let pa = sanitize_ntf1_atom("p_", &dp.param);
        dom_atoms.push(format!("Domain.{pa}={}..={}", dp.lo, dp.hi)); }
    let lhs_dom = if dom_atoms.is_empty() {
        String::from("Guard.Domain")
    } else {
        dom_atoms.join(" |> ") };
    let _ = writeln!(spec, "+t Input.{fn_atom} |> {lhs_dom} -> Kernel.{fn_atom} |> Lane.K{k_unroll}");
    let _ = writeln!(spec, "-t Fault.OOB <- Guard.Domain |> {lhs_dom}");
    let _ = writeln!(spec, "-t Fault.RegSpill <- Guard.RegBudget |> Regs.{vec_regs}");
    if blockers.contains(&CatalyzeBlocker::RuntimeDivMod) || domains.iter().any(|d| d.lo >= 1) {
        let _ = writeln!(spec, "-t Fault.Div0 <- Guard.Domain |> {lhs_dom}"); }
    if blockers.contains(&CatalyzeBlocker::HorizontalBallot) {
        let _ = writeln!(spec, "-t Fault.EmptyMask <- Guard.MaskNonZero |> Lane.Ballot{b_lanes}"); }
    let _ = writeln!(spec, "0t Guard.Domain |> Guard.RegBudget >< Kernel.{fn_atom} |> Lane.K{k_unroll}");
    let ok = verify_ntf1_source(&fn_atom, &spec).is_ok();
    (spec, ok) }
fn is_cold_fn_name(name: &str) -> bool {
    matches!(name, "main" | "parse_args" | "fmt" | "usage" | "help")
        || name.starts_with("format_")
        || name.starts_with("print_")
        || name.starts_with("display_")
        || name.starts_with("debug_")
        || name.starts_with("show_") }
fn is_rust_kw(w: &str) -> bool {
    lookup_scalar_meta(w).is_some()
        || matches!(
            w,
            "let" | "mut" | "if" | "else" | "for" | "while" | "loop" | "in" | "as" | "return"
                | "break" | "continue" | "match" | "true" | "false" | "self" | "Self" | "const"
                | "u128" | "i128" | "f32" | "f64" | "Some" | "None" | "Ok" | "Err"
        ) }
fn split_body_stmts(toks: &[LT], bs: usize, be: usize) -> Vec<(usize, usize)> {
    let (mut out, mut i) = (Vec::new(), bs);
    while i < be {
        let start = i;
        if matches!(id_at(toks, i), Some("if" | "for" | "while" | "loop" | "match")) {
            let hb = skip_to_lbrace(toks, i + 1, be);
            if hb < be {
                let mut end = skip_pair(toks, hb, "{", "}");
                if is_id(toks, i, "if") && is_id(toks, end, "else") {
                    let ehb = skip_to_lbrace(toks, end + 1, be);
                    if ehb < be { end = skip_pair(toks, ehb, "{", "}"); } }
                out.push((start, end));
                i = end;
                continue; } }
        let se = skip_stmt(toks, i, be);
        if se > start { out.push((start, se)); }
        i = (se + 1).min(be); }
    out }
fn estimate_live_vectors(toks: &[LT], bs: usize, be: usize, ivar: Option<&str>) -> (usize, usize) {
    let stmts = split_body_stmts(toks, bs, be);
    if stmts.is_empty() { return (1, 0); }
    let mut def_stmt = BTreeMap::<String, usize>::new();
    let mut last_use = BTreeMap::<String, usize>::new();
    let mut outer_accs = BTreeSet::<String>::new();
    let mut stmt_inline_loads = vec![0usize; stmts.len()];
    let mut inv_scalars = BTreeSet::<String>::new();
    for (si, &(ss, se)) in stmts.iter().enumerate() {
        let mut is_let_stmt = false;
        let mut rhs_start = ss;
        if let Some((v, nm)) = let_binding_name(toks, ss) {
            is_let_stmt = true;
            def_stmt.entry(nm.to_string()).or_insert(si);
            last_use.entry(nm.to_string()).or_insert(si);
            if let Some(eq) = find_top_sym(toks, v, se, "=") { rhs_start = eq + 1; }
        } else if let Some(nm) = id_at(toks, ss) {
            if is_assign_op(toks, ss + 1, true) && !def_stmt.contains_key(nm) && Some(nm) != ivar {
                outer_accs.insert(nm.to_string()); }
            if let Some(eq) = find_top_sym(toks, ss, se, "=") { rhs_start = eq + 1; } }
        let mut loads = 0usize;
        let mut k = rhs_start;
        while k < se {
            if let Some(nm) = id_at(toks, k) {
                let prev_dot = k > ss && is_sym(toks, k - 1, ".");
                let next_lbrk = is_sym(toks, k + 1, "[");
                let next_lparen = is_sym(toks, k + 1, "(");
                let next_colon = is_sym(toks, k + 1, "::");
                if next_lbrk {
                    loads += 1;
                } else if !is_rust_kw(nm) && Some(nm) != ivar && !prev_dot && !next_lparen && !next_colon
                    && !is_sym(toks, k + 1, ".")
                {
                    if def_stmt.contains_key(nm) {
                        last_use.insert(nm.to_string(), si);
                    } else if !outer_accs.contains(nm) {
                        inv_scalars.insert(nm.to_string()); } } }
            k += 1; }
        stmt_inline_loads[si] = if is_let_stmt { loads.saturating_sub(1) } else { loads }; }
    let mut peak = 1usize;
    for si in 0..stmts.len() {
        let mut live = outer_accs.len();
        for (nm, &d_si) in &def_stmt {
            let u_si = last_use.get(nm).copied().unwrap_or(d_si);
            if d_si <= si && si <= u_si { live += 1; } }
        live += stmt_inline_loads[si];
        if live > peak { peak = live; } }
    (peak, inv_scalars.len().min(4)) }
fn is_glue_or_io_loop(toks: &[LT], bs: usize, be: usize) -> bool {
    (bs..be).any(|k| {
        matches!(
            id_at(toks, k),
            Some(
                "eprintln" | "println" | "print" | "format" | "write" | "writeln" | "panic" | "Command"
                    | "read_to_string"
            )
        )
    }) }
fn is_index_op_tok(toks: &[LT], k: usize, base: usize) -> bool {
    k > base
        && is_sym(toks, k, "[")
        && (id_at(toks, k - 1).is_some_and(|w| !is_rust_kw(w))
            || matches!(tk(toks, k - 1), Some(TK::Sym(")" | "]")))) }
fn is_val_end_tok(toks: &[LT], p: usize) -> bool {
    matches!(tk(toks, p), Some(TK::Int(..) | TK::Sym(")" | "]")))
        || id_at(toks, p).is_some_and(|w| lookup_scalar_meta(w).is_some() || !is_rust_kw(w)) }
fn is_bin_bitor(toks: &[LT], k: usize, base: usize) -> bool {
    if k <= base || !is_sym(toks, k, "|") || !is_val_end_tok(toks, k - 1) { return false; }
    let back_lo = base.max(k.saturating_sub(28));
    let (mut p, mut par, mut open_p) = (k - 1, 0usize, 0usize);
    let (mut brk, mut ang, mut saw_comma) = (0usize, 0usize, false);
    loop {
        match tk(toks, p) {
            Some(TK::Sym(";" | "{" | "}")) => break,
            Some(TK::Sym(")")) => par += 1,
            Some(TK::Sym("(")) if par > 0 => par -= 1,
            Some(TK::Sym("(")) => {
                if saw_comma && p >= 2 && is_sym(toks, p - 1, "!") && is_id(toks, p - 2, "matches") {
                    return false; }
                open_p += 1; }
            Some(TK::Sym("]")) => brk += 1,
            Some(TK::Sym("[")) => brk = brk.saturating_sub(1),
            Some(TK::Sym(">")) => ang += 1,
            Some(TK::Sym("<")) => ang = ang.saturating_sub(1),
            Some(TK::Sym(",")) if par == 0 && brk == 0 => saw_comma = true,
            Some(TK::Sym("|")) if par == 0 && open_p == 0 && brk == 0 && ang == 0 => {
                if p == base || !is_val_end_tok(toks, p - 1) { return false; }
                break; }
            _ => {} }
        if p == back_lo { break; }
        p -= 1; }
    let (mut fp, fwd_hi, mut fpar, mut fbrk) = (k + 1, toks.len().min(k + 28), 0usize, 0usize);
    while fp < fwd_hi {
        match tk(toks, fp) {
            Some(TK::Sym(";" | "{" | "}")) => break,
            Some(TK::Sym("(")) => fpar += 1,
            Some(TK::Sym(")")) if fpar > 0 => fpar -= 1,
            Some(TK::Sym(")")) => break,
            Some(TK::Sym("[")) => fbrk += 1,
            Some(TK::Sym("]")) if fbrk > 0 => fbrk -= 1,
            Some(TK::Sym("]")) => break,
            Some(TK::Sym("=>")) if fpar == 0 && fbrk == 0 => {
                let mut q = k;
                while q > back_lo {
                    q -= 1;
                    if matches!(tk(toks, q), Some(TK::Sym(";" | "{" | "}" | "=>"))) { break; }
                    if is_id(toks, q, "if") { return true; } }
                return false; }
            _ => {} }
        fp += 1; }
    true }
fn is_arith_op_tok(toks: &[LT], k: usize, base: usize) -> bool {
    is_bin_bitand(toks, k, base)
        || is_bin_bitor(toks, k, base)
        || (k > base && matches!(tk(toks, k), Some(TK::Sym("*" | "-"))) && is_val_end_tok(toks, k - 1))
        || matches!(
            tk(toks, k),
            Some(TK::Sym(
                "+" | "/" | "%" | "^" | "<<" | ">>" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>="
            ))
        )
        || (k > base
            && matches!(tk(toks, k - 1), Some(TK::Sym("." | "::")))
            && id_at(toks, k).is_some_and(|m| {
                m.starts_with("wrapping_")
                    || m.starts_with("saturating_")
                    || m.starts_with("checked_")
                    || m.starts_with("rotate_")
                    || matches!(
                        m, "min" | "max" | "abs_diff" | "leading_zeros" | "trailing_zeros" | "count_ones"
                    )
            })) }
fn has_numeric_compute(toks: &[LT], bs: usize, be: usize) -> (bool, bool) {
    let (mut has_idx, mut has_arith) = (false, false);
    for k in bs..be {
        if is_index_op_tok(toks, k, bs) { has_idx = true; }
        if is_arith_op_tok(toks, k, bs) { has_arith = true; } }
    (has_idx, has_arith) }
fn hot_loop_struct_weight(depth: u32, is_unbounded: bool) -> u64 {
    let base: u64 = match depth { 0 | 1 => 10, 2 => 100, 3 => 1_000, 4 => 10_000, _ => 100_000 };
    if is_unbounded { base.saturating_mul(4) } else { base } }
fn span_metrics(toks: &[LT], s: usize, e: usize, depth: u32, count_d0: bool) -> (u64, u64, u32) {
    let step = if depth > 0 || count_d0 { 1u64 << (4 * depth.min(3)) } else { 0 };
    let (mut lw, mut op_w, mut max_d, mut k) = (0u64, 0u64, depth, s);
    while k < e {
        if matches!(id_at(toks, k), Some("for" | "while" | "loop")) {
            let hb = skip_to_lbrace(toks, k + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}").min(e);
                let nd = depth.saturating_add(1);
                lw = lw.saturating_add(hot_loop_struct_weight(nd.min(5), !is_id(toks, k, "for")));
                let hd = if is_id(toks, k, "while") { nd } else { depth };
                if is_id(toks, k, "while") || count_d0 {
                    let (_, hop, _) = span_metrics(toks, k + 1, hb, hd, count_d0);
                    op_w = op_w.saturating_add(hop); }
                let (clw, cop, cd) = span_metrics(toks, hb + 1, be.saturating_sub(1), nd, count_d0);
                lw = lw.saturating_add(clw);
                op_w = op_w.saturating_add(cop);
                max_d = max_d.max(cd);
                k = be;
                continue; } }
        if step > 0 && (is_index_op_tok(toks, k, s) || is_arith_op_tok(toks, k, s)) {
            op_w = op_w.saturating_add(step); }
        k += 1; }
    (lw, op_w, max_d) }
fn span_loop_weight(toks: &[LT], s: usize, e: usize, depth: u32) -> u64 {
    span_metrics(toks, s, e, depth, true).1 }
fn is_num_scalar(w: &str) -> bool {
    matches!(
        w,
        "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize"
            | "f32" | "f64"
    ) }
fn sig_has_numeric_slice_or_array(toks: &[LT], sig: (usize, usize)) -> bool {
    for (k, next) in sig_param_spans(toks, sig) {
        let Some(col) = find_top_sym(toks, k, next, ":") else { continue; };
        let ts = col + 1;
        let has_brk = (ts..next).any(|p| is_sym(toks, p, "["));
        let has_num = (ts..next).any(|p| id_at(toks, p).is_some_and(is_num_scalar));
        let has_semi = (ts..next).any(|p| is_sym(toks, p, ";"));
        let has_txt = (ts..next).any(|p| {
            matches!(id_at(toks, p), Some("str" | "String" | "Path" | "PathBuf"))
        });
        let has_vec = (ts..next).any(|p| is_id(toks, p, "Vec"));
        if (has_brk && (has_num || (has_semi && !has_txt))) || (has_vec && has_num) { return true; } }
    false }
fn body_has_core_math_loop(toks: &[LT], body: (usize, usize)) -> bool {
    let (mut k, e) = body;
    while k < e {
        if matches!(id_at(toks, k), Some("for" | "while" | "loop")) {
            let hb = skip_to_lbrace(toks, k + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}").min(e);
                let has_math = (k + 1..be.saturating_sub(1)).any(|p| {
                    is_bin_bitand(toks, p, k)
                        || matches!(tk(toks, p), Some(TK::Sym("<<" | ">>" | "^" | "<<=" | ">>=")))
                        || id_at(toks, p).is_some_and(|m| {
                            m.starts_with("wrapping_") || m.starts_with("saturating_")
                                || m.starts_with("rotate_")
                                || matches!(m, "trailing_zeros" | "leading_zeros" | "count_ones")
                        })
                });
                if has_math { return true; }
                k = be;
                continue; } }
        k += 1; }
    false }
fn is_fe_walker_fn(f: &FnRec, toks: &[LT]) -> bool {
    let ret_e = f.body.0;
    let sig_has_fe = (f.sig.0..ret_e).any(|k| {
        matches!(
            id_at(toks, k),
            Some(
                "LT" | "Tok" | "PerfFinding" | "LintFinding" | "LintReport" | "ScanCtx"
                    | "CatalyzeHint" | "FnRec" | "StructRec" | "TypeCtx" | "Ntf1Error"
                    | "Ntf1Doc" | "Ntf1Stmt"
            )
        )
    });
    if sig_has_fe {
        return !(f.body.0..f.body.1).any(|k| is_id(toks, k, "bit_get") || is_sym(toks, k, "|=")); }
    let sig_has_str = (f.sig.0..f.sig.1).any(|k| matches!(id_at(toks, k), Some("str" | "String")));
    let sig_has_core = (f.sig.0..ret_e).any(|k| matches!(id_at(toks, k), Some("Program" | "Domain")));
    if sig_has_str && !sig_has_core {
        let has_bitmath = (f.body.0..f.body.1).any(|k| {
            matches!(tk(toks, k), Some(TK::Sym("^" | "<<=" | ">>=" | "|=")))
                || id_at(toks, k).is_some_and(|w| {
                    w.starts_with("wrapping_") || w.starts_with("rotate_")
                        || matches!(w, "trailing_zeros" | "leading_zeros" | "count_ones")
                })
        });
        return !has_bitmath; }
    false }
fn is_host_shell_fn(file: &str, f: &FnRec, toks: &[LT]) -> bool {
    if sig_has_numeric_slice_or_array(toks, f.sig) { return false; }
    if is_fe_walker_fn(f, toks) { return true; }
    let is_bin = file.contains("/bin/")
        || file.starts_with("bin/")
        || file == "main.rs"
        || file.ends_with("/main.rs");
    if !is_bin && body_has_core_math_loop(toks, f.body) { return false; }
    if is_bin || f.short_name == "main" || is_cold_fn_name(&f.short_name) { return true; }
    let (bs, be) = f.body;
    let has_os = (bs..be).any(|k| {
        matches!(
            id_at(toks, k),
            Some("Command" | "read_to_string" | "read_dir" | "current_exe" | "var_os" | "args" | "args_os"
                | "eprintln" | "println" | "print" | "eprint")
        ) || id_at(toks, k).is_some_and(|w| w.starts_with("create_dir") || w.starts_with("remove_"))
            || (matches!(id_at(toks, k), Some("fs" | "env")) && is_sym(toks, k + 1, "::"))
            || (is_id(toks, k, "thread") && is_sym(toks, k + 1, "::") && is_id(toks, k + 2, "scope"))
    });
    if has_os { return true; }
    let has_shell_sig = (f.sig.0..f.sig.1).any(|k| {
        matches!(
            id_at(toks, k), Some("Formatter" | "Path" | "PathBuf" | "String" | "str" | "Command" | "Write")
        )
    });
    let has_text = (bs..be).any(|k| {
        matches!(id_at(toks, k), Some("format" | "write" | "writeln" | "push_str" | "Formatter"))
    });
    has_shell_sig && has_text }
fn parse_pure_param(toks: &[LT], ps: usize, pe: usize) -> Option<(String, String, bool)> {
    let col = find_top_sym(toks, ps, pe, ":")?;
    let pname = id_at(toks, col.saturating_sub(1))?;
    if pname == "_" || pname == "self" { return None; }
    let is_mut = col >= ps + 2 && is_id(toks, col - 2, "mut");
    let ts = col + 1;
    if pe == ts + 1 {
        let t = id_at(toks, ts)?;
        return (is_num_scalar(t) || t == "bool").then(|| (pname.to_string(), t.to_string(), is_mut)); }
    let (mut p, mut pfx) = (ts, String::new());
    if is_sym(toks, p, "&") {
        pfx.push('&');
        p += 1;
        if is_id(toks, p, "mut") { pfx.push_str("mut "); p += 1; } }
    if !is_sym(toks, p, "[") || !is_sym(toks, pe.saturating_sub(1), "]") { return None; }
    let elem = id_at(toks, p + 1)?;
    if !is_num_scalar(elem) { return None; }
    if pe == p + 3 && !pfx.is_empty() { return Some((pname.to_string(), format!("{pfx}[{elem}]"), is_mut)); }
    if pe == p + 5 && is_sym(toks, p + 2, ";") {
        let n = match tk(toks, p + 3) {
            Some(TK::Int(v, _)) => v.to_string(), Some(TK::Id(c)) => c.clone(), _ => return None, };
        return Some((pname.to_string(), format!("{pfx}[{elem}; {n}]"), is_mut)); }
    None }
fn is_any_assign_op(toks: &[LT], k: usize) -> bool {
    is_assign_op(toks, k, true) || matches!(tk(toks, k), Some(TK::Sym("<<=" | ">>="))) }
fn stmt_mutates_any(toks: &[LT], ss: usize, se: usize, vars: &BTreeSet<String>) -> bool {
    for p in ss..se {
        let Some(nm) = id_at(toks, p) else { continue; };
        if !vars.contains(nm) { continue; }
        if is_any_assign_op(toks, p + 1) { return true; }
        if is_sym(toks, p + 1, "[")
            && is_any_assign_op(toks, skip_pair(toks, p + 1, "[", "]").min(se))
        { return true; }
        if p >= ss + 2 && is_sym(toks, p - 2, "&") && is_id(toks, p - 1, "mut") { return true; }
        if is_sym(toks, p + 1, ".") {
            let ro = id_at(toks, p + 2).is_some_and(|m| {
                matches!(m, "len" | "is_empty" | "min" | "max" | "abs_diff" | "leading_zeros"
                    | "trailing_zeros" | "count_ones" | "as_ptr")
                    || m.starts_with("wrapping_") || m.starts_with("saturating_")
                    || m.starts_with("checked_") || m.starts_with("rotate_")
            });
            if !ro { return true; } } }
    false }
fn try_prove_standalone_inner_loop(
    src: &str,
    toks: &[LT],
    f: &FnRec,
    span: (usize, usize, usize),
    arch: ArchProfile,
    fe_opts: RustFeOptions,
) -> bool {
    let (k, _, be) = span;
    let mut loop_ids = BTreeSet::<String>::new();
    for p in k..be {
        if is_sym(toks, p, "?") { return false; }
        if is_sym(toks, p, ".") && is_id(toks, p + 1, "push") && is_sym(toks, p + 2, "(") { return false; }
        if let Some(w) = id_at(toks, p) {
            if matches!(w, "self" | "Self" | "return" | "format" | "write" | "writeln"
                | "eprintln" | "println" | "panic" | "unsafe")
                || (matches!(w, "Vec" | "String") && is_sym(toks, p + 1, "::"))
            {
                return false; }
            loop_ids.insert(w.to_string()); } }
    let (mut pure_params, mut known, mut impure_params) = (Vec::new(), BTreeSet::new(), BTreeSet::new());
    for (ps, pe) in sig_param_spans(toks, f.sig) {
        if let Some((nm, ty, is_mut)) = parse_pure_param(toks, ps, pe) {
            known.insert(nm.clone());
            pure_params.push((nm, ty, is_mut));
        } else if let Some(col) = find_top_sym(toks, ps, pe, ":") {
            if let Some(nm) = id_at(toks, col.saturating_sub(1)) { impure_params.insert(nm.to_string()); } }
    }
    if pure_params.is_empty() || impure_params.iter().any(|p| loop_ids.contains(p)) { return false; }
    let lines: Vec<&str> = src.lines().collect();
    let loop_l0 = line_at(toks, k, 0);
    let loop_l1 = line_at(toks, be.saturating_sub(1), loop_l0);
    let fn_end_line = line_at(toks, f.body.1, usize::MAX);
    if loop_l0 <= f.line || loop_l1 >= fn_end_line || loop_l1 > lines.len() { return false; }
    let mut top_limit = k;
    for (ss, se) in split_body_stmts(toks, f.body.0, f.body.1) {
        if ss <= k && k < se {
            top_limit = ss;
            break; } }
    let (mut kept_lets, mut prev_l1) = (Vec::new(), f.line);
    for (ss, se) in split_body_stmts(toks, f.body.0, top_limit) {
        let l0 = line_at(toks, ss, 0);
        let l1 = line_at(toks, se.saturating_sub(1), l0);
        let pure_let = let_binding_name(toks, ss).filter(|(_, nm)| *nm != "_").and_then(|(_, nm)| {
            let clean_lines = l0 > prev_l1 && l1 < loop_l0 && l1 <= lines.len();
            let clean_toks = !(ss..se).any(|p| {
                matches!(tk(toks, p), Some(TK::Sym("{" | "}" | "?")))
                    || id_at(toks, p).is_some_and(|w| {
                        impure_params.contains(w)
                            || matches!(w, "self" | "Self" | "Vec" | "String" | "Path" | "PathBuf" | "Command"
                                | "fs" | "env" | "format" | "write" | "writeln"
                                | "read_to_string" | "if" | "match")
                    })
            });
            (clean_lines && clean_toks).then_some(nm)
        });
        if let Some(nm) = pure_let {
            for ln in l0..=l1 { kept_lets.push(lines[ln - 1]); }
            known.insert(nm.to_string());
            prev_l1 = l1;
        } else {
            if is_id(toks, ss, "let") {
                let eq = find_top_sym(toks, ss, se, "=").unwrap_or(se);
                if (ss + 1..eq).any(|p| {
                    id_at(toks, p).is_some_and(|w| known.contains(w) || loop_ids.contains(w))
                }) {
                    return false; } }
            if stmt_mutates_any(toks, ss, se, &known) { return false; } } }
    if top_limit < k {
        if stmt_mutates_any(toks, top_limit, k, &known) { return false; }
        for p in top_limit..k {
            if let Some((_, nm)) = let_binding_name(toks, p) {
                if known.contains(nm) || loop_ids.contains(nm) { return false; } }
            if is_id(toks, p, "for") && id_at(toks, p + 1).is_some_and(|nm| known.contains(nm)) {
                return false; } } }
    let mut synth = String::with_capacity(512);
    for raw in &lines {
        let tr = raw.trim();
        let after = tr.strip_prefix("pub(crate) const ").or_else(|| tr.strip_prefix("pub const "))
            .or_else(|| tr.strip_prefix("const "));
        if let Some(rest) = after {
            let cname = rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').next().unwrap_or("");
            if !cname.is_empty() && tr.ends_with(';') && !tr.contains('{') && loop_ids.contains(cname) {
                synth.push_str(tr);
                synth.push('\n'); } } }
    let mut docs = Vec::new();
    let mut dl = f.line.saturating_sub(1);
    while dl > 0 {
        let cur = lines.get(dl - 1).map_or("", |s| s.trim());
        if cur.starts_with("///") || cur.starts_with("#[") {
            if cur.contains("@domain") { docs.push(cur); }
            dl -= 1;
        } else { break; } }
    for d in docs.into_iter().rev() { synth.push_str(d); synth.push('\n'); }
    synth.push_str("pub fn __zc_inner(");
    for (i, (nm, ty, is_mut)) in pure_params.iter().enumerate() {
        if i > 0 { synth.push_str(", "); }
        if *is_mut { synth.push_str("mut "); }
        let _ = write!(synth, "{nm}: {ty}"); }
    synth.push_str(") {\n");
    for ln in kept_lets { synth.push_str(ln); synth.push('\n'); }
    for ln in loop_l0..=loop_l1 { synth.push_str(lines[ln - 1]); synth.push('\n'); }
    synth.push_str("}\n");
    let rep = verify_rust_functions_with_opts("<inner>", &synth, arch, RefineConfig::default(), fe_opts);
    rep.proven.len() == 1 && rep.failed.is_empty() }
fn loop_trip_bound(toks: &[LT], loop_pos: usize, hb: usize, consts: &ConstMap) -> Option<usize> {
    if is_id(toks, loop_pos, "for") {
        const_for_trip_count(toks, loop_pos + 1, hb, consts)
    } else {
        None } }
fn loop_numeric_compute(toks: &[LT], loop_pos: usize, hb: usize, bs: usize, body_end: usize) -> (bool, bool) {
    let (mut has_idx, mut has_arith) = has_numeric_compute(toks, bs, body_end);
    if is_id(toks, loop_pos, "while") {
        let (h_idx, h_arith) = has_numeric_compute(toks, loop_pos + 1, hb);
        has_idx |= h_idx;
        has_arith |= h_arith; }
    (has_idx, has_arith) }
fn is_hot_loop_candidate(toks: &[LT], loop_pos: usize, hb: usize, be: usize, consts: &ConstMap) -> bool {
    let bs = hb + 1;
    let body_end = be.saturating_sub(1);
    if loop_trip_bound(toks, loop_pos, hb, consts).is_some_and(|n| n < ENGLER_MIN_TRIPS)
        || is_glue_or_io_loop(toks, bs, body_end)
    {
        return false; }
    let (has_idx, has_arith) = loop_numeric_compute(toks, loop_pos, hb, bs, body_end);
    has_idx || has_arith }
fn is_bin_bitand(toks: &[LT], k: usize, bs: usize) -> bool {
    k > bs
        && is_sym(toks, k, "&")
        && !is_id(toks, k + 1, "mut")
        && matches!(tk(toks, k - 1), Some(TK::Id(_) | TK::Int(..) | TK::Sym(")" | "]"))) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HorizKind { TagBallot(usize), MatchEqLen(usize) }
fn format_horiz_patch(hkind: HorizKind, profile: &CpuProfile) -> String {
    let cpu = &profile.name;
    match hkind {
        HorizKind::TagBallot(lanes) => {
            let mask = lanes.saturating_sub(1);
            format!(
                "probe_tag{lanes}_ballot(slots: &[u32; {lanes}], mask: &[u32; 1], tag: &[u32; 1], \
                 out_mask: &mut [u32; 1]); if out_mask[0] != 0 {{ let lane = \
                 (out_mask[0].trailing_zeros() as usize) & {mask}; ... }} \
                 // zero-cc --emit-spec ballot --cpu {cpu}"
            ) }
        HorizKind::MatchEqLen(64) => format!(
            "match_eq64_len(a: &[u8; 64], b: &[u8; 64], out_len: &mut [u32; 1]); \
             // (!eq_mask).trailing_zeros() | zero-cc --emit-spec lce --cpu {cpu}"
        ),
        HorizKind::MatchEqLen(lanes) => format!(
            "match_eq{lanes}_len(a: &[u8; {lanes}], b: &[u8; {lanes}], out_len: &mut [u32; 1]); \
             // (((!eq_mask) as u64) | (1u64 << {lanes})).trailing_zeros() as u32 \
             | zero-cc --emit-spec lce --cpu {cpu}"
        ), } }
fn parse_fixed_array_param<'a>(
    toks: &'a [LT], ts: usize, te: usize, consts: &ConstMap,
) -> Option<(bool, &'a str, usize)> {
    if !is_sym(toks, ts, "&") { return None; }
    let mut p = ts + 1;
    let is_mut = is_id(toks, p, "mut");
    if is_mut { p += 1; }
    let (es, sc, len, rb) = parse_const_array_span(toks, p, consts)?;
    if rb != te || sc != es + 1 || len == 0 { return None; }
    Some((is_mut, id_at(toks, es)?, len)) }
fn inspect_horiz_kernel_sig(
    toks: &[LT], sig: (usize, usize), consts: &ConstMap,
) -> (usize, usize, usize, bool) {
    let (mut ballot_lanes, mut lce_lanes, mut lce_arrays, mut has_out) = (0usize, 0usize, 0usize, false);
    for (ps, pe) in sig_param_spans(toks, sig) {
        let Some(col) = find_top_sym(toks, ps, pe, ":") else { continue; };
        let Some((is_mut, ty, len)) = parse_fixed_array_param(toks, col + 1, pe, consts) else { continue; };
        if is_mut {
            if matches!(ty, "u32" | "i32") && len == 1 { has_out = true; }
        } else if matches!(ty, "u32" | "i32") && matches!(len, 4 | 8 | 16) {
            ballot_lanes = ballot_lanes.max(len);
        } else if ty == "u8" && matches!(len, 16 | 32 | 64) && (lce_lanes == 0 || lce_lanes == len) {
            lce_lanes = len;
            lce_arrays += 1; } }
    (ballot_lanes, lce_lanes, lce_arrays, has_out) }
fn is_proven_horiz_kernel_fn(
    toks: &[LT], sig: (usize, usize), body: (usize, usize), consts: &ConstMap,
) -> bool {
    let (ballot_lanes, lce_lanes, lce_arrays, has_out) = inspect_horiz_kernel_sig(toks, sig, consts);
    let (is_lce, max_lanes) = if has_out && lce_arrays >= 2 { (true, lce_lanes) }
        else if has_out && ballot_lanes > 0 { (false, ballot_lanes) }
        else { return false; };
    let (bs, be) = body;
    if block_has_early_exit(toks, bs, be) || block_diverges_fn(toks, bs, be) { return false; }
    let (mut has_eq, mut has_shift, mut has_store) = (false, false, false);
    let (mut has_bitand, mut has_tz) = (false, false);
    for k in bs..be {
        if matches!(id_at(toks, k), Some("while" | "loop")) { return false; }
        if is_id(toks, k, "for") {
            let hb = skip_to_lbrace(toks, k + 1, be);
            if hb >= be { return false; }
            let Some(trips) = const_for_trip_count(toks, k + 1, hb, consts) else { return false; };
            if trips == 0 || trips > max_lanes { return false; } }
        if is_sym(toks, k, "==") { has_eq = true; }
        if is_sym(toks, k, "<<") || (k > bs && is_sym(toks, k - 1, ".") && is_id(toks, k, "wrapping_shl")) {
            has_shift = true; }
        if is_bin_bitand(toks, k, bs) { has_bitand = true; }
        if k > bs && is_sym(toks, k - 1, ".")
            && is_id(toks, k, "trailing_zeros") && is_sym(toks, k + 1, "(")
        {
            has_tz = true; }
        if is_sym(toks, k, "[") && matches!(tk(toks, k + 1), Some(TK::Int(0, _)))
            && is_sym(toks, k + 2, "]") && is_sym(toks, k + 3, "=")
        { has_store = true; } }
    has_eq && has_shift && has_store && if is_lce { has_tz } else { has_bitand } }
fn is_call_at(toks: &[LT], k: usize) -> bool {
    !(k > 0 && is_sym(toks, k - 1, "."))
        && (is_sym(toks, k + 1, "(") || (is_sym(toks, k + 1, "::") && is_sym(toks, k + 2, "<"))) }
fn calls_fn_name(toks: &[LT], lo: usize, hi: usize, target: &str) -> bool {
    (lo..hi).any(|k| is_call_at(toks, k) && id_at(toks, k) == Some(target)) }
fn calls_any_fn(
    toks: &[LT], lo: usize, hi: usize, names: &BTreeMap<String, (u64, u32)>, exclude: Option<&str>,
) -> bool {
    !names.is_empty()
        && (lo..hi).any(|k| {
            is_call_at(toks, k)
                && id_at(toks, k).is_some_and(|nm| Some(nm) != exclude && names.contains_key(nm))
        }) }
fn callee_credit_at(
    toks: &[LT], k: usize, proven_w: &BTreeMap<String, (u64, u32)>, self_nm: &str, d: u32,
) -> u64 {
    if !is_call_at(toks, k) { return 0; }
    let Some(&(cw, cd)) = id_at(toks, k)
        .filter(|&nm| nm != self_nm)
        .and_then(|nm| proven_w.get(nm))
    else { return 0; };
    let shift = cd.saturating_add(d).min(3).saturating_sub(cd);
    cw.saturating_mul(1u64 << (4 * shift)) }
fn dispatch_callee_credit(
    toks: &[LT], s: usize, e: usize, proven_w: &BTreeMap<String, (u64, u32)>, self_nm: &str, d: u32,
) -> u64 {
    let (mut total, mut k) = (0u64, s);
    while k < e {
        if matches!(id_at(toks, k), Some("for" | "while" | "loop")) {
            let hb = skip_to_lbrace(toks, k + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}").min(e);
                let sub = dispatch_callee_credit(
                    toks, hb + 1, be.saturating_sub(1), proven_w, self_nm, d.saturating_add(1), );
                total = total.saturating_add(sub);
                k = be;
                continue; } }
        total = total.saturating_add(callee_credit_at(toks, k, proven_w, self_nm, d));
        k += 1; }
    total }
fn is_thin_delegator(toks: &[LT], f: &FnRec, proven_w: &BTreeMap<String, (u64, u32)>) -> Option<u64> {
    let (lw, op_w, _) = span_metrics(toks, f.body.0, f.body.1, 0, false);
    if lw > 0 || op_w > 96 { return None; }
    calls_any_fn(toks, f.body.0, f.body.1, proven_w, Some(&f.short_name)).then_some(op_w) }
fn transitive_dispatch_credit(
    toks: &[LT], f: &FnRec, consts: &ConstMap, proven_w: &BTreeMap<String, (u64, u32)>,
) -> Option<u64> {
    if matches!(f.short_name.as_str(), "new" | "default" | "from" | "into")
        || proven_w.contains_key(&f.short_name)
        || calls_fn_name(toks, f.body.0, f.body.1, &f.short_name)
    { return None; }
    if is_thin_delegator(toks, f, proven_w).is_some() {
        let (_, d0_op, _) = span_metrics(toks, f.body.0, f.body.1, 0, true);
        let cw = dispatch_callee_credit(toks, f.body.0, f.body.1, proven_w, &f.short_name, 0);
        return (d0_op <= 96 && cw > 0).then_some(cw); }
    let (lw, _, max_d) = span_metrics(toks, f.body.0, f.body.1, 0, false);
    if lw == 0 || max_d > 1 || !calls_any_fn(toks, f.body.0, f.body.1, proven_w, Some(&f.short_name)) {
        return None; }
    let (mut cw, mut k, e) = (0u64, f.body.0, f.body.1);
    while k < e {
        if let Some(be) = is_cold_err_if(toks, k, e) { k = be; continue; }
        if matches!(id_at(toks, k), Some("for" | "while" | "loop")) {
            let hb = skip_to_lbrace(toks, k + 1, e);
            if hb < e {
                let be = skip_pair(toks, hb, "{", "}").min(e);
                let (bs, bend) = (hb + 1, be.saturating_sub(1));
                if is_proven_dispatch_loop(toks, k, hb, be, true, proven_w, &f.short_name) {
                    let sub = dispatch_callee_credit(toks, bs, bend, proven_w, &f.short_name, 1);
                    cw = cw.saturating_add(sub);
                } else if is_hot_loop_candidate(toks, k, hb, be, consts) { return None; }
                k = be; continue; } }
        k += 1; }
    (cw > 0).then_some(cw) }
fn header_mentions(toks: &[LT], lo: usize, hi: usize, needle: &str) -> bool {
    (lo..hi).any(|k| id_at(toks, k).is_some_and(|nm| nm.contains(needle))) }
fn is_proven_dispatch_loop(
    toks: &[LT], loop_pos: usize, hb: usize, be: usize, fn_calls_proven: bool,
    proven_w: &BTreeMap<String, (u64, u32)>, self_nm: &str,
) -> bool {
    if !fn_calls_proven { return false; }
    let (bs, body_end) = (hb + 1, be.saturating_sub(1));
    if calls_any_fn(toks, bs, body_end, proven_w, Some(self_nm)) {
        let (_, has_arith) = loop_numeric_compute(toks, loop_pos, hb, bs, body_end);
        if !has_arith || header_mentions(toks, loop_pos + 1, hb, "chunk") { return true; }
        let (inner_lw, op_w, _) = span_metrics(toks, bs, body_end, 1, false);
        if inner_lw == 0 && op_w <= 128 { return true; } }
    header_mentions(toks, loop_pos + 1, hb, "remainder") }
fn has_indexed_eq_cmp(toks: &[LT], lo: usize, hi: usize, allow_ne: bool) -> Option<usize> {
    for p in lo..hi {
        let is_cmp = is_sym(toks, p, "==") || (allow_ne && is_sym(toks, p, "!="));
        if is_cmp && p > lo && is_sym(toks, p - 1, "]") {
            let mut r = p + 1;
            while r < hi && (id_at(toks, r).is_some() || is_sym(toks, r, ".")) {
                r += 1; }
            if r > p + 1 && r < hi && is_sym(toks, r, "[") {
                return Some(p); } } }
    None }
fn detect_horizontal_ballot(
    toks: &[LT],
    loop_pos: usize,
    hb: usize,
    bs: usize,
    body_end: usize,
    loop_line: usize,
    widths: (usize, usize),
) -> Option<(HorizKind, usize, usize)> {
    let (p_lanes, b_lanes) = widths;
    let mut masked_vars = BTreeSet::<String>::new();
    let mut match_hit: Option<(usize, usize)> = None;
    if is_id(toks, loop_pos, "while") && has_indexed_eq_cmp(toks, loop_pos + 1, hb, false).is_some() {
        let ln = line_at(toks, loop_pos, loop_line);
        match_hit = Some((ln, line_at(toks, hb, ln))); }
    let mut k = bs;
    while k < body_end {
        if let Some((v, nm)) = let_binding_name(toks, k) {
            let se = skip_stmt(toks, k, body_end);
            if (v + 1..se).any(|p| is_bin_bitand(toks, p, v)) {
                masked_vars.insert(nm.to_string()); } }
        if is_bin_bitand(toks, k, bs) {
            let lim = body_end.min(k + 24);
            for p in (k + 1)..lim {
                if matches!(tk(toks, p), Some(TK::Sym(";" | "{"))) { break; }
                if is_sym(toks, p, "==") {
                    let ln = line_at(toks, k, loop_line);
                    return Some((HorizKind::TagBallot(b_lanes), ln, stmt_end_line(toks, k, body_end, ln)));
                } } }
        if is_sym(toks, k, "==") {
            let lhs_m = k > bs && id_at(toks, k - 1).is_some_and(|v| masked_vars.contains(v));
            let rhs_m = id_at(toks, k + 1).is_some_and(|v| masked_vars.contains(v));
            if lhs_m || rhs_m {
                let ln = line_at(toks, k, loop_line);
                return Some((HorizKind::TagBallot(b_lanes), ln, stmt_end_line(toks, k, body_end, ln))); } }
        if k > bs && is_sym(toks, k - 1, ".") && is_id(toks, k, "trailing_zeros") {
            let ln = line_at(toks, k, loop_line);
            return Some((HorizKind::TagBallot(b_lanes), ln, stmt_end_line(toks, k, body_end, ln))); }
        if match_hit.is_none() && is_id(toks, k, "if") {
            let ihb = skip_to_lbrace(toks, k + 1, body_end);
            if ihb < body_end {
                let ibe = skip_pair(toks, ihb, "{", "}");
                let has_brk = (ihb + 1..ibe.saturating_sub(1)).any(|q| is_id(toks, q, "break"));
                if has_brk && has_indexed_eq_cmp(toks, k + 1, ihb, true).is_some() {
                    let ln = line_at(toks, k, loop_line);
                    match_hit = Some((ln, line_at(toks, ibe.saturating_sub(1), ln))); } } }
        k += 1; }
    match_hit.map(|(ln, eln)| (HorizKind::MatchEqLen(p_lanes), ln, eln)) }
struct LoopDiag {
    line: usize,
    end_line: usize,
    blockers: Vec<CatalyzeBlocker>,
    live_vecs: usize,
    inv_regs: usize,
    tile_bytes: usize,
    est_trips: usize,
    patch: String, }
fn diagnose_hot_loop(
    src: &str,
    toks: &[LT],
    span: (usize, usize, usize),
    consts: &ConstMap,
    fn_line: usize,
    profile: &CpuProfile,
) -> Option<LoopDiag> {
    let (loop_pos, hb, be) = span;
    let bs = hb + 1;
    let body_end = be.saturating_sub(1);
    let trip_bound = loop_trip_bound(toks, loop_pos, hb, consts);
    if trip_bound.is_some_and(|n| n < ENGLER_MIN_TRIPS) || is_glue_or_io_loop(toks, bs, body_end) {
        return None; }
    let (has_idx, has_arith) = loop_numeric_compute(toks, loop_pos, hb, bs, body_end);
    if !has_idx || !has_arith { return None; }
    let ivar = if is_id(toks, loop_pos, "for") {
        id_at(toks, loop_pos + 1).map(str::to_string)
    } else { None };
    let loop_line = line_at(toks, loop_pos, fn_line);
    let loop_end = line_at(toks, body_end, loop_line);
    let widths = profile_horiz_widths(profile);
    let hb_info = detect_horizontal_ballot(toks, loop_pos, hb, bs, body_end, loop_line, widths);
    let mut blockers = Vec::new();
    let mut sfi_info: Option<(String, String, bool, usize, usize)> = None;
    let mut eb_info: Option<(usize, usize, String)> = None;
    let mut div_info: Option<(usize, usize, String)> = None;
    let mut has_serial_state = false;
    let mut loop_lets = BTreeSet::<String>::new();
    let mut k = bs;
    while k < body_end {
        if let Some((_, nm)) = let_binding_name(toks, k) { loop_lets.insert(nm.to_string()); }
        if let (Some(obj), true, Some(fld), true) = (
            id_at(toks, k),
            is_sym(toks, k + 1, "."),
            id_at(toks, k + 2),
            is_sym(toks, k + 3, "["),
        ) {
            if sfi_info.is_none() && !is_rust_kw(obj) {
                let rb = skip_pair(toks, k + 3, "[", "]");
                let is_mut = is_assign_op(toks, rb, false);
                let sln = line_at(toks, k, loop_line);
                let eln = stmt_end_line(toks, k, body_end, sln);
                sfi_info = Some((obj.to_string(), fld.to_string(), is_mut, sln, eln)); } }
        if is_id(toks, k, "if") && eb_info.is_none() {
            let ihb = skip_to_lbrace(toks, k + 1, body_end);
            if ihb < body_end {
                let ibe = skip_pair(toks, ihb, "{", "}");
                if block_has_early_exit(toks, ihb + 1, ibe.saturating_sub(1)) {
                    let is_err_ret = (ihb + 1..ibe).any(|p| is_id(toks, p, "Err"));
                    if !is_err_ret {
                        let iln = line_at(toks, k, loop_line);
                        let iel = line_at(toks, ibe.saturating_sub(1), iln);
                        eb_info = Some((iln, iel, clip_snippet(src_line(src, iln), 40))); } } } }
        if matches!(tk(toks, k), Some(TK::Sym("/" | "%" | "/=" | "%="))) && div_info.is_none() {
            let rhs = k + 1;
            if rhs < body_end && !is_pow2_or_const_denom(toks, rhs, consts) {
                let rname = id_at(toks, rhs).unwrap_or("d").to_string();
                let dln = line_at(toks, k, loop_line);
                let del = stmt_end_line(toks, k, body_end, dln);
                div_info = Some((dln, del, rname)); } }
        if let (Some(obj), true, Some(fld)) = (id_at(toks, k), is_sym(toks, k + 1, "."), id_at(toks, k + 2)) {
            if is_assign_op(toks, k + 3, false) && !is_rust_kw(obj) {
                has_serial_state = true; }
            if is_sym(toks, k + 3, "(")
                && matches!(fld, "update" | "step" | "relax" | "push" | "advance" | "mtf_update")
            {
                has_serial_state = true; } }
        if is_sym(toks, k, "&") && is_id(toks, k + 1, "mut") {
            has_serial_state = true; }
        if let Some(nm) = id_at(toks, k) {
            let is_redef = matches!(tk(toks, k + 1), Some(TK::Sym("=" | "*=")))
                || (matches!(tk(toks, k + 1), Some(TK::Sym("^"))) && is_sym(toks, k + 2, "="));
            if is_redef && !is_rust_kw(nm) && Some(nm) != ivar.as_deref() && !loop_lets.contains(nm) {
                let se = skip_stmt(toks, k, body_end);
                if (k + 2..se).any(|p| is_id(toks, p, nm)) {
                    has_serial_state = true; } } }
        k += 1; }
    if sfi_info.is_some() { blockers.push(CatalyzeBlocker::StructFieldIndex); }
    if eb_info.is_some() { blockers.push(CatalyzeBlocker::EarlyBranch); }
    if div_info.is_some() { blockers.push(CatalyzeBlocker::RuntimeDivMod); }
    if hb_info.is_some() { blockers.push(CatalyzeBlocker::HorizontalBallot); }
    let tile_bytes = if has_serial_state && has_idx {
        blockers.push(CatalyzeBlocker::MixedSerialScc);
        256usize.min(L1D_TILE_MAX_BYTES)
    } else { 0 };
    let (live_vecs, inv_regs) = estimate_live_vectors(toks, bs, body_end, ivar.as_deref());
    if blockers.is_empty() && live_vecs < 6 { return None; }
    let (p_start, p_end, patch_body) = if let Some((hkind, hln, hel)) = hb_info {
        (hln, hel, format_horiz_patch(hkind, profile))
    } else if blockers.contains(&CatalyzeBlocker::MixedSerialScc) {
        let hoist = sfi_info.as_ref().map_or_else(String::new, |(o, f, m, _, _)| {
            let q = if *m { "&mut " } else { "&" };
            format!("let {f} = {q}{o}.{f}[..n]; ")
        });
        let rep = format!(
            "{hoist}let mut tile = [0u32; 64]; \
             // <= 2 KiB L1D fission: SIMD map into tile, then serial d=1 pass"
        );
        (loop_line, loop_end, rep)
    } else if let Some((ref o, ref f, is_mut, sln, eln)) = sfi_info {
        let q = if is_mut { "&mut " } else { "&" };
        let rep = format!("let {f} = {q}{o}.{f}[..n]; // hoist slice before L{loop_line}, index {f}[i]");
        (sln, eln, rep)
    } else if let Some((iln, iel, _)) = eb_info {
        let rep = String::from(
            "let v = if cond { a } else { b }; // branchless Select (no early break/return)",
        );
        (iln, iel, rep)
    } else if let Some((dln, del, ref rname)) = div_info {
        let rep = format!(
            "/// @domain {rname}: 1..=MAX + let inv = barrett_params({rname}); // eliminate runtime div/mod"
        );
        (dln, del, rep)
    } else {
        let rep = format!("// unroll loop body at spill-free K* lane width (live_vecs={live_vecs})");
        (loop_line, loop_end, rep) };
    let patch = fmt_replace_hint(src, p_start, p_end, &patch_body);
    Some(LoopDiag {
        line: loop_line,
        end_line: loop_end,
        blockers,
        live_vecs,
        inv_regs,
        tile_bytes,
        est_trips: trip_bound.unwrap_or(256),
        patch,
    }) }
#[derive(Default)]
struct ScanAcc {
    proven_w: u64, censored_w: u64, proven_inner: usize, censored_loops: usize,
    horiz_cands: usize, suppressed: usize, host_shell: usize,
    hints: Vec<CatalyzeHint>, proven_fn_w: Vec<(String, String, u64)>,
    proven_certs: Vec<(String, String, usize, u64)>,
    censored_entries: Vec<CensoredLoopRec>, }
impl ScanAcc {
    fn merge(&mut self, o: Self) {
        self.proven_w = self.proven_w.saturating_add(o.proven_w);
        self.censored_w = self.censored_w.saturating_add(o.censored_w);
        self.proven_inner += o.proven_inner;
        self.censored_loops += o.censored_loops;
        self.horiz_cands += o.horiz_cands;
        self.suppressed += o.suppressed;
        self.host_shell += o.host_shell;
        self.hints.extend(o.hints);
        self.proven_fn_w.extend(o.proven_fn_w);
        self.proven_certs.extend(o.proven_certs);
        self.censored_entries.extend(o.censored_entries);
    }
}
struct LoopScanCtx<'a> {
    file: &'a str, src: &'a str, toks: &'a [LT], f: &'a FnRec, consts: &'a ConstMap,
    arr_consts: &'a BTreeMap<String, usize>,
    ctor_arrs: &'a BTreeMap<(String, usize), usize>,
    proven_callees: &'a BTreeSet<String>, unverified_fns: &'a BTreeSet<String>,
    profile: &'a CpuProfile, arch: ArchProfile, fe_opts: RustFeOptions, b_lanes: usize,
    fn_calls_proven: bool, proven_w: &'a BTreeMap<String, (u64, u32)>, dom_patches: &'a [DomainPatch],
    emitted_loop: bool, acc: &'a mut ScanAcc, }

fn collect_ctor_array_fields(all_toks: &[Vec<LT>], consts: &ConstMap) -> BTreeMap<(String, usize), usize> {
    let mut out = BTreeMap::new();
    for toks in all_toks {
        for i in 0..toks.len().saturating_sub(4) {
            let Some(nm) = id_at(toks, i) else { continue };
            let prev_path = i > 0 && matches!(tk(toks, i - 1), Some(TK::Sym("::" | ".")));
            let lp_opt = if nm.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
                && !prev_path
                && is_sym(toks, i + 1, "(")
            {
                Some(i + 1)
            } else if is_sym(toks, i + 1, ":")
                && is_id(toks, i + 2, "Vec")
                && is_sym(toks, i + 3, "<")
                && is_sym(toks, i + 4, "(")
            {
                Some(i + 4)
            } else {
                None
            };
            let Some(lp) = lp_opt else { continue };
            let rp = skip_pair(toks, lp, "(", ")").min(toks.len());
            let (mut k, lim, mut pos) = (lp + 1, rp.saturating_sub(1), 0usize);
            while k < lim {
                let nxt = find_top_sym(toks, k, lim, ",").unwrap_or(lim);
                let fs = k + usize::from(is_id(toks, k, "pub"));
                if let Some((_, _, len, rb)) = parse_const_array_span(toks, fs, consts) {
                    if rb == nxt && len > 0 && len <= 256 {
                        out.insert((nm.to_string(), pos), len);
                    }
                }
                pos += 1;
                k = (nxt + 1).min(lim);
            }
        }
    }
    out
}
fn collect_arr_consts(all_toks: &[Vec<LT>], consts: &ConstMap) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for toks in all_toks {
        let mut i = 0usize;
        while i + 3 < toks.len() {
            if matches!(id_at(toks, i), Some("const" | "static")) {
                let mut p = i + 1;
                if is_id(toks, p, "mut") { p += 1; }
                if let Some(nm) = id_at(toks, p) {
                    if is_sym(toks, p + 1, ":") {
                        let ts = p + 2 + usize::from(is_sym(toks, p + 2, "&"));
                        if let Some((_, _, len, _)) = parse_const_array_span(toks, ts, consts) {
                            if len > 0 { out.insert(nm.to_string(), len); }
                        }
                    }
                }
            }
            i += 1;
        }
    }
    out
}
fn is_cold_err_if(toks: &[LT], k: usize, e: usize) -> Option<usize> {
    if !is_id(toks, k, "if") { return None; }
    let hb = skip_to_lbrace(toks, k + 1, e);
    if hb >= e { return None; }
    let be = skip_pair(toks, hb, "{", "}");
    (hb + 1..be).any(|p| is_id(toks, p, "Err") || is_id(toks, p, "panic")).then_some(be) }
fn extract_inner_credit(ctx: &mut LoopScanCtx<'_>, s: usize, e: usize, depth: u32) -> u64 {
    let (mut credit, mut k) = (0u64, s);
    while k < e {
        if let Some(be) = is_cold_err_if(ctx.toks, k, e) { k = be; continue; }
        if matches!(id_at(ctx.toks, k), Some("for" | "while" | "loop")) {
            let hb = skip_to_lbrace(ctx.toks, k + 1, e);
            if hb < e {
                let be = skip_pair(ctx.toks, hb, "{", "}").min(e);
                let sub_lw = span_loop_weight(ctx.toks, k, be, depth);
                let (bs, bend) = (hb + 1, be.saturating_sub(1));
                if is_proven_dispatch_loop(
                    ctx.toks, k, hb, be, ctx.fn_calls_proven, ctx.proven_w, &ctx.f.short_name,
                ) {
                    let dc = dispatch_callee_credit(
                        ctx.toks, bs, bend, ctx.proven_w, &ctx.f.short_name, depth.saturating_add(1), );
                    ctx.acc.proven_w = ctx.acc.proven_w.saturating_add(dc);
                    credit = credit.saturating_add(sub_lw);
                } else if sub_lw > 0
                    && !is_glue_or_io_loop(ctx.toks, bs, bend)
                    && (try_prove_standalone_inner_loop(
                        ctx.src, ctx.toks, ctx.f, (k, hb, be), ctx.arch, ctx.fe_opts,
                    ) || crate::poll_mealy::prove_mealy_loop_diag(
                        ctx.src, ctx.toks, ctx.f, (k, hb, be),
                        (ctx.consts, ctx.arr_consts, ctx.ctor_arrs, ctx.proven_callees, ctx.unverified_fns),
                        ctx.arch, ctx.fe_opts,
                    ).is_ok())
                {
                    credit = credit.saturating_add(sub_lw);
                    ctx.acc.proven_w = ctx.acc.proven_w.saturating_add(sub_lw);
                    ctx.acc.proven_inner += 1;
                    ctx.acc.proven_certs.push((
                        ctx.file.to_string(), ctx.f.full_name.clone(),
                        line_at(ctx.toks, k, ctx.f.line), sub_lw.max(1),
                    ));
                } else {
                    let sub = extract_inner_credit(ctx, bs, bend, depth.saturating_add(1));
                    credit = credit.saturating_add(sub); }
                k = be;
                continue; } }
        let dc = callee_credit_at(ctx.toks, k, ctx.proven_w, &ctx.f.short_name, depth);
        if dc > 0 {
            ctx.acc.proven_w = ctx.acc.proven_w.saturating_add(dc);
            credit = credit.saturating_add(dc); }
        k += 1; }
    credit }
fn emit_loop_hint(ctx: &mut LoopScanCtx<'_>, diag: LoopDiag) {
    let k_unroll = sethi_ullman_k_unroll(diag.live_vecs, diag.inv_regs, ctx.profile.vec_regs);
    let mut gain = (k_unroll as i64).saturating_mul(2);
    for b in &diag.blockers {
        gain += match b {
            CatalyzeBlocker::RuntimeDivMod => 12, CatalyzeBlocker::HorizontalBallot => 8,
            CatalyzeBlocker::EarlyBranch => 6, CatalyzeBlocker::MixedSerialScc => 5,
            CatalyzeBlocker::StructFieldIndex => 3, }; }
    let net = (diag.est_trips as i64).saturating_mul(gain)
        .saturating_sub(6 + if diag.tile_bytes > 0 { 2 } else { 0 });
    if net > 0 {
        let (ntf1_spec, ntf1_verified) = build_verified_ntf1(
            &ctx.f.full_name, ctx.dom_patches, &diag.blockers, k_unroll, ctx.profile.vec_regs, ctx.b_lanes,
        );
        if diag.blockers.contains(&CatalyzeBlocker::HorizontalBallot) { ctx.acc.horiz_cands += 1; }
        ctx.acc.hints.push(CatalyzeHint {
            file: ctx.file.to_string(), fn_name: ctx.f.full_name.clone(), fn_line: ctx.f.line,
            line: diag.line, end_line: diag.end_line, rule: String::from("ZC-ELIG-01"),
            blockers: diag.blockers, live_vecs: diag.live_vecs, vec_regs: ctx.profile.vec_regs,
            k_unroll, tile_bytes: diag.tile_bytes, net_cycles_saved: net,
            domain_patches: ctx.dom_patches.to_vec(),
            replacement_patch: format!("{} [K*={k_unroll}, vec_regs={}]", diag.patch, ctx.profile.vec_regs),
            ntf1_spec, ntf1_verified,
        });
        ctx.emitted_loop = true;
    } else { ctx.acc.suppressed += 1; } }
fn scan_loops_rec(ctx: &mut LoopScanCtx<'_>, s: usize, e: usize, depth: u32) {
    let mut k = s;
    while k < e {
        if let Some(be) = is_cold_err_if(ctx.toks, k, e) { k = be; continue; }
        if matches!(id_at(ctx.toks, k), Some("for" | "while" | "loop")) {
            let hb = skip_to_lbrace(ctx.toks, k + 1, e);
            if hb < e {
                let be = skip_pair(ctx.toks, hb, "{", "}").min(e);
                let (bs, bend) = (hb + 1, be.saturating_sub(1));
                let lw = span_loop_weight(ctx.toks, k, be, depth);
                if is_proven_dispatch_loop(
                    ctx.toks, k, hb, be, ctx.fn_calls_proven, ctx.proven_w, &ctx.f.short_name,
                ) {
                    let dc = dispatch_callee_credit(
                        ctx.toks, bs, bend, ctx.proven_w, &ctx.f.short_name, depth.saturating_add(1), );
                    ctx.acc.proven_w = ctx.acc.proven_w.saturating_add(dc);
                    k = be;
                    continue; }
                if !is_hot_loop_candidate(ctx.toks, k, hb, be, ctx.consts) {
                    ctx.acc.suppressed += 1;
                    let tiny = loop_trip_bound(ctx.toks, k, hb, ctx.consts)
                        .is_some_and(|n| n < ENGLER_MIN_TRIPS);
                    if tiny || is_glue_or_io_loop(ctx.toks, bs, bend) {
                        scan_loops_rec(ctx, bs, bend, depth.saturating_add(1)); }
                    k = be;
                    continue; }
                let mealy_res = (!try_prove_standalone_inner_loop(
                    ctx.src, ctx.toks, ctx.f, (k, hb, be), ctx.arch, ctx.fe_opts,
                )).then(|| {
                    crate::poll_mealy::prove_mealy_loop_diag(
                        ctx.src, ctx.toks, ctx.f, (k, hb, be),
                        (ctx.consts, ctx.arr_consts, ctx.ctor_arrs, ctx.proven_callees, ctx.unverified_fns),
                        ctx.arch, ctx.fe_opts,
                    )
                });
                let Some(Err((m_line, m_blk, m_fix))) = mealy_res else {
                    ctx.acc.proven_w = ctx.acc.proven_w.saturating_add(lw);
                    ctx.acc.proven_inner += 1;
                    ctx.acc.proven_certs.push((
                        ctx.file.to_string(), ctx.f.full_name.clone(),
                        line_at(ctx.toks, k, ctx.f.line), lw.max(1),
                    ));
                    k = be;
                    continue;
                };
                let inner_credit = extract_inner_credit(ctx, bs, bend, depth.saturating_add(1));
                let rem_w = lw.saturating_sub(inner_credit);
                if rem_w > 0 {
                    let loop_line = line_at(ctx.toks, k, ctx.f.line);
                    let diag_opt = diagnose_hot_loop(
                        ctx.src, ctx.toks, (k, hb, be), ctx.consts, ctx.f.line, ctx.profile, );
                    ctx.acc.censored_loops += 1;
                    ctx.acc.censored_w = ctx.acc.censored_w.saturating_add(rem_w);
                    let broken_line = m_line.max(loop_line);
                    let mut blockers = vec![m_blk];
                    blockers.extend(
                        diag_opt.iter().flat_map(|d| d.blockers.iter().map(|b| b.code().to_string())),
                    );
                    let mut fix_hint = m_fix;
                    for d in diag_opt.iter().filter(|d| !d.patch.is_empty()) {
                        let _ = write!(fix_hint, "; {}", d.patch);
                    }
                    ctx.acc.censored_entries.push(CensoredLoopRec {
                        file: ctx.file.to_string(),
                        line: loop_line,
                        broken_line,
                        fn_name: ctx.f.full_name.clone(),
                        blockers,
                        weight: rem_w,
                        fix_hint,
                    });
                    if let Some(diag) = diag_opt {
                        emit_loop_hint(ctx, diag);
                    } else {
                        ctx.acc.suppressed += 1; } }
                k = be;
                continue; } }
        k += 1; } }
fn catalyze_sources(files: &[(String, String)], profile: &CpuProfile, opts: PerfOptions) -> CatalyzeReport {
    let (all_toks, total_lines, col) = collect_crate_items(files, opts.exclude_cfg_test);
    catalyze_preloaded(files, &all_toks, total_lines, &col, profile, opts)
}
pub(crate) fn catalyze_preloaded(
    files: &[(String, String)], all_toks: &[Vec<LT>], total_lines: usize, col: &CollectOut,
    profile: &CpuProfile, opts: PerfOptions,
) -> CatalyzeReport {
    let t0 = Instant::now();
    let arch = if profile.simd.contains("neon") { ArchProfile::Aarch64Neon } else { ArchProfile::X86_64Avx2 };
    let fe_opts = RustFeOptions {
        skip_cfg_test: opts.exclude_cfg_test, enforce_reg_budget: true, interprocedural_reachability: false,
    };
    let file_reps = crate::common::parallel_map_indexed(files, |fi, (file, src)| {
        let rep = verify_rust_functions_mono(file, src, arch, RefineConfig::default(), fe_opts);
        let mut p_loc = Vec::with_capacity(rep.proven.len());
        for (nm, _) in rep.proven { p_loc.push((fi, nm)); }
        let mut sp_loc = Vec::new();
        let mut fail_names = Vec::with_capacity(rep.failed.len());
        for fail in &rep.failed {
            fail_names.push((fi, fail.fn_name.clone()));
            if let Some(detail) = fail.spill_prescription() {
                sp_loc.push((fi, fail.fn_name.clone(), detail));
            }
        }
        (p_loc, sp_loc, fail_names)
    });
    let mut proven_set = BTreeSet::<(usize, String)>::new();
    let mut spill_raw = Vec::<(usize, String, String)>::new();
    let mut unverified_by_file = BTreeSet::<(usize, String)>::new();
    for (p_loc, sp_loc, fail_names) in file_reps {
        proven_set.extend(p_loc);
        spill_raw.extend(sp_loc);
        for (fi, fnm) in fail_names {
            let sh = fnm.rsplit("::").next().unwrap_or(fnm.as_str()).to_string();
            unverified_by_file.insert((fi, sh));
        }
    }
    let (consts, fns) = (&col.consts, &col.fns);
    for _ in 0..4 {
        let mut more = Vec::new();
        for f in fns {
            let Some(toks) = all_toks.get(f.file_idx) else { continue; };
            let calls_unv = (f.body.0..f.body.1).any(|k| {
                !(k > f.body.0 && is_sym(toks, k - 1, "."))
                    && is_call_at(toks, k)
                    && id_at(toks, k).is_some_and(|nm| unverified_by_file.contains(&(f.file_idx, nm.to_string())))
            });
            if calls_unv {
                proven_set.remove(&(f.file_idx, f.full_name.clone()));
                proven_set.remove(&(f.file_idx, f.short_name.clone()));
                if !unverified_by_file.contains(&(f.file_idx, f.short_name.clone())) {
                    more.push((f.file_idx, f.short_name.clone()));
                }
            }
        }
        if more.is_empty() { break; }
        unverified_by_file.extend(more);
    }
    let mut unverified_per_file = BTreeMap::<usize, BTreeSet<String>>::new();
    for (fi, sh) in unverified_by_file {
        unverified_per_file.entry(fi).or_default().insert(sh);
    }
    let empty_unv = BTreeSet::<String>::new();
    let arr_consts = collect_arr_consts(all_toks, consts);
    let ctor_arrs = collect_ctor_array_fields(all_toks, consts);
    let mut promo_callees: BTreeSet<String> = proven_set.iter()
        .map(|(_, full)| full.rsplit("::").next().unwrap_or(full.as_str()).to_string())
        .collect();
    for _ in 0..2 {
        let hits = crate::common::parallel_map_indexed(fns, |_, f| {
            if proven_set.contains(&(f.file_idx, f.full_name.clone())) { return None; }
            let (file, src) = files.get(f.file_idx)?;
            let toks = all_toks.get(f.file_idx)?;
            if is_host_shell_fn(file, f, toks) { return None; }
            let unv = unverified_per_file.get(&f.file_idx).unwrap_or(&empty_unv);
            if unv.contains(&f.short_name) { return None; }
            let (mut k, mut saw_loop) = (f.body.0, false);
            while k < f.body.1 {
                if let Some(be_c) = is_cold_err_if(toks, k, f.body.1) { k = be_c; continue; }
                if matches!(id_at(toks, k), Some("for" | "while" | "loop")) {
                    let hb = skip_to_lbrace(toks, k + 1, f.body.1);
                    if hb < f.body.1 {
                        let be = skip_pair(toks, hb, "{", "}").min(f.body.1);
                        saw_loop = true;
                        let env = (consts, &arr_consts, &ctor_arrs, &promo_callees, unv);
                        if crate::poll_mealy::prove_mealy_loop_diag(src, toks, f, (k, hb, be), env, arch, fe_opts)
                            .is_err()
                        {
                            return None;
                        }
                        k = be;
                        continue;
                    }
                }
                k += 1;
            }
            saw_loop.then(|| (f.file_idx, f.full_name.clone(), f.short_name.clone()))
        });
        let mut any_new = false;
        for item in hits.into_iter().flatten() {
            any_new = true;
            proven_set.insert((item.0, item.1));
            promo_callees.insert(item.2);
        }
        if !any_new { break; }
    }
    let spill_blockers: Vec<(String, String, usize, String)> = spill_raw.into_iter().map(|(fi, nm, detail)| {
        let file = files.get(fi).map_or_else(String::new, |(p, _)| p.clone());
        let line = fns.iter()
            .find(|f| f.file_idx == fi && (f.full_name == nm || f.short_name == nm))
            .map_or(1, |f| f.line);
        (file, nm, line, detail)
    }).collect();
    let (mut proven_horiz_kernels, mut horiz_set) = (0usize, BTreeSet::<(usize, String)>::new());
    for f in fns {
        let Some(toks) = all_toks.get(f.file_idx) else { continue; };
        if is_proven_horiz_kernel_fn(toks, f.sig, f.body, consts) {
            proven_horiz_kernels += 1;
            proven_set.insert((f.file_idx, f.full_name.clone()));
            horiz_set.insert((f.file_idx, f.full_name.clone())); } }
    let mut proven_shorts_by_file = BTreeMap::<usize, BTreeSet<String>>::new();
    for (fi, full) in &proven_set {
        let short = full.rsplit("::").next().unwrap_or(full.as_str());
        proven_shorts_by_file.entry(*fi).or_default().insert(short.to_string()); }
    let (_, b_lanes) = profile_horiz_widths(profile);
    let mut fn_params: Vec<(bool, Vec<(String, String)>)> = Vec::with_capacity(fns.len());
    let mut file_short_counts = BTreeMap::<(usize, String), usize>::new();
    let mut name_arity_counts = BTreeMap::<(String, usize, bool), usize>::new();
    for f in fns {
        let toks = all_toks.get(f.file_idx).map_or(&[][..], Vec::as_slice);
        let parsed = parse_fn_params(toks, f.sig);
        *file_short_counts.entry((f.file_idx, f.short_name.clone())).or_insert(0) += 1;
        *name_arity_counts.entry((f.short_name.clone(), parsed.1.len(), parsed.0)).or_insert(0) += 1;
        fn_params.push(parsed); }
    let mut edges = Vec::<CallArgEdge>::new();
    let mut proven_dispatch_w = BTreeMap::<String, (u64, u32)>::new();
    for (fid, f) in fns.iter().enumerate() {
        let Some(toks) = all_toks.get(f.file_idx) else { continue; };
        let mut env = BTreeMap::new();
        for (p, ty) in &fn_params[fid].1 {
            if let Some(b) = ty_bounds(ty) { env.insert(p.clone(), b); } }
        collect_caller_edges_block(toks, f.body.0, f.body.1, &mut env, consts, f.file_idx, &mut edges);
        let is_p = proven_set.contains(&(f.file_idx, f.full_name.clone()))
            || proven_set.contains(&(f.file_idx, f.short_name.clone()))
            || (file_short_counts.get(&(f.file_idx, f.short_name.clone())).copied().unwrap_or(0) == 1
                && proven_shorts_by_file.get(&f.file_idx).is_some_and(|ps| ps.contains(&f.short_name)));
        if is_p && !matches!(f.short_name.as_str(), "new" | "default" | "from" | "into") {
            let (_, loop_op_w, max_d) = span_metrics(toks, f.body.0, f.body.1, 0, false);
            let is_arr_k = horiz_set.contains(&(f.file_idx, f.full_name.clone()))
                || sig_has_numeric_slice_or_array(toks, f.sig);
            let (cw, cd) = if loop_op_w > 0 { (loop_op_w, max_d.min(3)) }
                else if is_arr_k { (span_loop_weight(toks, f.body.0, f.body.1, 0).max(16), 1) }
                else { (0, 0) };
            if cw > 0 {
                proven_dispatch_w.entry(f.short_name.clone())
                    .and_modify(|e| if cw > e.0 { *e = (cw, cd); })
                    .or_insert((cw, cd)); } } }
    let (mut changed, mut pass) = (true, 0usize);
    while changed && pass < 8 {
        changed = false;
        pass += 1;
        let mut added = Vec::<(String, u64)>::new();
        for f in fns {
            let Some((file, _)) = files.get(f.file_idx) else { continue; };
            let Some(toks) = all_toks.get(f.file_idx) else { continue; };
            if is_host_shell_fn(file, f, toks) { continue; }
            if let Some(cw) = transitive_dispatch_credit(toks, f, consts, &proven_dispatch_w) {
                added.push((f.short_name.clone(), cw)); } }
        for (nm, cw) in added {
            changed = true;
            proven_dispatch_w.entry(nm)
                .and_modify(|e| if cw > e.0 { *e = (cw, 1); })
                .or_insert((cw, 1)); } }
    let mut proven_callees = BTreeSet::<String>::new();
    for s in proven_shorts_by_file.values() { proven_callees.extend(s.iter().cloned()); }
    proven_callees.extend(proven_dispatch_w.keys().cloned());
    let mut edges_by_short = BTreeMap::<&str, Vec<&CallArgEdge>>::new();
    for e in &edges { edges_by_short.entry(e.short.as_str()).or_default().push(e); }
    let per_fn_accs = crate::common::parallel_map_indexed(fns, |fid, f| {
        let mut facc = ScanAcc::default();
        let Some((file, src)) = files.get(f.file_idx) else { return facc; };
        let Some(toks) = all_toks.get(f.file_idx) else { return facc; };
        let (has_self, ref params) = fn_params[fid];
        let mut dom_patches = Vec::<DomainPatch>::new();
        let in_body = scan_dominating_in_body_guards(toks, f.body, params, consts);
        for (p, ty) in params {
            if !has_existing_domain_doc(src, f.line, p) {
                if let Some(&d) = in_body.get(p).filter(|&&d| is_tighter_domain(d, ty)) {
                    dom_patches.push(make_domain_patch(f.line, p, d, String::from("in-body guard"))); } } }
        if f.vis < 2 && !params.is_empty() {
            let unique = name_arity_counts.get(&(f.short_name.clone(), params.len(), has_self))
                .copied().unwrap_or(0) == 1;
            let matched: Vec<&CallArgEdge> = edges_by_short.get(f.short_name.as_str())
                .map_or_else(Vec::new, |es| {
                    es.iter().copied().filter(|e| {
                        e.is_method == has_self && e.args.len() == params.len()
                            && (unique || e.caller_fi == f.file_idx)
                    }).collect()
                });
            if !matched.is_empty() {
                for (pi, (p, ty)) in params.iter().enumerate() {
                    if dom_patches.iter().any(|dp| dp.param == *p) || has_existing_domain_doc(src, f.line, p)
                        || !param_used_in_domain_op(toks, f.body, p) { continue; }
                    let (mut d_acc, mut all_ok) = (None::<DomRange>, true);
                    for e in &matched {
                        if let Some(d) = e.args.get(pi).copied().flatten() {
                            d_acc = Some(
                                d_acc.map_or(d, |prev| join_dom(Some(prev), Some(d)).unwrap_or(prev)), );
                        } else { all_ok = false; break; } }
                    if all_ok {
                        if let Some(d) = d_acc.filter(|&d| is_tighter_domain(d, ty)) {
                            let lbl = format!("interprocedural({} callers)", matched.len());
                            dom_patches.push(make_domain_patch(f.line, p, d, lbl)); } } } } }
        let proven_shorts = proven_shorts_by_file.get(&f.file_idx);
        let is_proven = proven_set.contains(&(f.file_idx, f.full_name.clone()))
            || proven_set.contains(&(f.file_idx, f.short_name.clone()))
            || (file_short_counts.get(&(f.file_idx, f.short_name.clone())).copied().unwrap_or(0) == 1
                && proven_shorts.is_some_and(|ps| ps.contains(&f.short_name)));
        let fn_w = span_loop_weight(toks, f.body.0, f.body.1, 0);
        let fn_calls_proven = calls_any_fn(toks, f.body.0, f.body.1, &proven_dispatch_w, Some(&f.short_name));
        let mut emitted_loop = false;
        if is_proven {
            facc.proven_w = facc.proven_w.saturating_add(fn_w);
            facc.proven_fn_w.push((file.clone(), f.short_name.clone(), fn_w));
            facc.proven_certs.push((file.clone(), f.full_name.clone(), f.line, fn_w.max(1)));
        } else if is_host_shell_fn(file, f, toks) {
            facc.host_shell += 1;
        } else if let Some(deleg_w) = is_thin_delegator(toks, f, &proven_dispatch_w) {
            facc.proven_w = facc.proven_w.saturating_add(deleg_w);
        } else {
            let unv_set = unverified_per_file.get(&f.file_idx).unwrap_or(&empty_unv);
            let mut lctx = LoopScanCtx {
                file, src, toks, f, consts, arr_consts: &arr_consts, ctor_arrs: &ctor_arrs,
                proven_callees: &proven_callees, unverified_fns: unv_set,
                profile, arch, fe_opts, b_lanes,
                fn_calls_proven, proven_w: &proven_dispatch_w, dom_patches: &dom_patches, emitted_loop: false,
                acc: &mut facc,
            };
            scan_loops_rec(&mut lctx, f.body.0, f.body.1, 0);
            emitted_loop = lctx.emitted_loop; }
        if !emitted_loop && !dom_patches.is_empty() {
            let k_unroll = sethi_ullman_k_unroll(1, 0, profile.vec_regs);
            let (ntf1_spec, ntf1_verified) = build_verified_ntf1(
                &f.full_name, &dom_patches, &[], k_unroll, profile.vec_regs, b_lanes, );
            let combined = dom_patches.iter().map(|d| d.patch_hint.as_str()).collect::<Vec<_>>().join("; ");
            facc.hints.push(CatalyzeHint {
                file: file.clone(), fn_name: f.full_name.clone(), fn_line: f.line, line: f.line,
                end_line: f.line, rule: String::from("ZC-ELIG-01"), blockers: Vec::new(), live_vecs: 1,
                vec_regs: profile.vec_regs, k_unroll, tile_bytes: 0, net_cycles_saved: 16,
                domain_patches: dom_patches, replacement_patch: combined, ntf1_spec, ntf1_verified,
            }); }
        facc
    });
    let mut acc = ScanAcc::default();
    for facc in per_fn_accs { acc.merge(facc); }
    acc.censored_entries.sort_by(|a, b| {
        b.weight.cmp(&a.weight).then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line)).then_with(|| a.fn_name.cmp(&b.fn_name))
    });
    let proven_fns = proven_set.len() + acc.proven_inner;
    let denom = proven_fns.saturating_add(acc.censored_loops).max(1);
    let observed_coverage_pct = proven_fns.saturating_mul(100).checked_div(denom).unwrap_or(0) as u8;
    let m_obs_permille =
        weighted_m_obs_permille(acc.proven_w, acc.censored_w, proven_fns, acc.censored_loops);
    CatalyzeReport {
        profile: profile.clone(), files_scanned: files.len(), lines_scanned: total_lines,
        fns_scanned: fns.len(), proven_fns, proven_horiz_kernels, horizontal_candidates: acc.horiz_cands,
        censored_hot_loops: acc.censored_loops, observed_coverage_pct, proven_core_weight: acc.proven_w,
        censored_core_weight: acc.censored_w, host_shell_fns: acc.host_shell, m_obs_permille,
        suppressed_cold_or_tiny: acc.suppressed, elapsed_us: t0.elapsed().as_micros() as u64,
        hints: acc.hints, proven_fn_weights: acc.proven_fn_w, proven_cert_rows: acc.proven_certs,
        censored_entries: acc.censored_entries, spill_blockers, } }
#[must_use]
pub fn catalyze_rust_source(
    file: &str, src: &str, profile: &CpuProfile, opts: PerfOptions,
) -> CatalyzeReport {
    catalyze_sources(&[(file.to_string(), src.to_string())], profile, opts) }
pub fn catalyze_crate_dir(
    dir: &Path,
    skip: &[String],
    profile: &CpuProfile,
    opts: PerfOptions,
) -> Result<CatalyzeReport, VerifyError> {
    let files = load_crate_sources(dir, skip, opts.exclude_cfg_test)?;
    Ok(catalyze_sources(&files, profile, opts)) }
pub const COVENANT_MAX_MANUAL_WAVES: u32 = 2;
pub const FUSE_A_MANUAL_WAVE_CAP: u8 = 1;
pub const FUSE_B_ALPHABET_SKEW: u8 = 2;
pub const FUSE_C_SILICON_DRIFT: u8 = 4;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CovenantVerdict {
    CovenantNominal, FuseAManualWaveCap, FuseBAlphabetBisimulationSkew, FuseCSiliconCalibrationDrift, }
impl CovenantVerdict {
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::CovenantNominal => "CovenantNominal",
            Self::FuseAManualWaveCap => "FuseA_ManualWaveCap",
            Self::FuseBAlphabetBisimulationSkew => "FuseB_AlphabetBisimulationSkew",
            Self::FuseCSiliconCalibrationDrift => "FuseC_SiliconCalibrationDrift", } }
    #[must_use]
    pub const fn short_code(self) -> &'static str {
        match self {
            Self::CovenantNominal => "COVENANT-OK", Self::FuseAManualWaveCap => "FUSE-A",
            Self::FuseBAlphabetBisimulationSkew => "FUSE-B", Self::FuseCSiliconCalibrationDrift => "FUSE-C",
        } }
    #[must_use]
    pub const fn is_nominal(self) -> bool { matches!(self, Self::CovenantNominal) }
    #[must_use]
    pub fn parse_code(s: &str) -> Option<Self> {
        match s.trim() {
            "CovenantNominal" => Some(Self::CovenantNominal),
            "FuseA_ManualWaveCap" => Some(Self::FuseAManualWaveCap),
            "FuseB_AlphabetBisimulationSkew" => Some(Self::FuseBAlphabetBisimulationSkew),
            "FuseC_SiliconCalibrationDrift" => Some(Self::FuseCSiliconCalibrationDrift),
            _ => None, } } }
/// @domain est_mbps_q8: 0..=4294967295
/// @domain live_mbps_q8: 0..=4294967295
#[must_use]
pub const fn silicon_drift_exceeds_15pct(est_mbps_q8: u32, live_mbps_q8: u32) -> bool {
    let (est, live) = (est_mbps_q8 as u64, live_mbps_q8 as u64);
    let diff = if est >= live { est - live } else { live - est };
    diff * 20 > live * 3 }
/// @domain est_mbps_q8: 0..=4294967295
/// @domain live_mbps_q8: 0..=4294967295
/// @domain manual_waves: 0..=4294967295
/// @domain cost_syms: 0..=4294967295
/// @domain wire_syms: 0..=4294967295
#[must_use]
pub const fn check_covenant_fuses(
    est_mbps_q8: u32, live_mbps_q8: u32, manual_waves: u32, cost_syms: u32, wire_syms: u32,
) -> u8 {
    let a = if manual_waves > COVENANT_MAX_MANUAL_WAVES { FUSE_A_MANUAL_WAVE_CAP } else { 0 };
    let b = if cost_syms != wire_syms { FUSE_B_ALPHABET_SKEW } else { 0 };
    let c = if silicon_drift_exceeds_15pct(est_mbps_q8, live_mbps_q8) { FUSE_C_SILICON_DRIFT } else { 0 };
    a | b | c }
/// @domain est_mbps_q8: 0..=4294967295
/// @domain live_mbps_q8: 0..=4294967295
/// @domain manual_waves: 0..=4294967295
/// @domain cost_syms: 0..=4294967295
/// @domain wire_syms: 0..=4294967295
#[must_use]
pub const fn evaluate_dead_mans_switch(
    est_mbps_q8: u32, live_mbps_q8: u32, manual_waves: u32, cost_syms: u32, wire_syms: u32,
) -> CovenantVerdict {
    if manual_waves > COVENANT_MAX_MANUAL_WAVES { return CovenantVerdict::FuseAManualWaveCap; }
    if cost_syms != wire_syms { return CovenantVerdict::FuseBAlphabetBisimulationSkew; }
    if silicon_drift_exceeds_15pct(est_mbps_q8, live_mbps_q8) {
        return CovenantVerdict::FuseCSiliconCalibrationDrift;
    }
    CovenantVerdict::CovenantNominal }
/// @domain corpus_bytes: 0..=1073741824
/// @domain buckets: 1..=1048576
/// @domain ways: 1..=64
#[must_use]
pub const fn bucket_occupancy_exceeds_limit(corpus_bytes: usize, buckets: usize, ways: usize) -> bool {
    ways >= 8 && (corpus_bytes as u64) > (buckets as u64) * (ways as u64) * 2 }
/// @domain kernel_lanes: 1..=64
/// @domain optimal_lanes: 1..=64
#[must_use]
pub const fn horizontal_lane_mismatch(kernel_lanes: usize, optimal_lanes: usize) -> bool {
    kernel_lanes != optimal_lanes }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MembraneKind { BucketEvictionShiftTax, HorizontalLaneWidthMismatch }
impl MembraneKind {
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::BucketEvictionShiftTax => "MEMB-01", Self::HorizontalLaneWidthMismatch => "MEMB-02",
        }
    }
    #[must_use]
    pub const fn tag(self) -> &'static str {
        match self {
            Self::BucketEvictionShiftTax => "BucketEvictionShiftTax",
            Self::HorizontalLaneWidthMismatch => "HorizontalLaneWidthMismatch", } }
    #[must_use]
    pub fn parse_tag(s: &str) -> Option<Self> {
        match s.trim() {
            "BucketEvictionShiftTax" => Some(Self::BucketEvictionShiftTax),
            "HorizontalLaneWidthMismatch" => Some(Self::HorizontalLaneWidthMismatch),
            _ => None, } } }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembraneFinding {
    pub kind: MembraneKind, pub line: usize, pub symbol: String, pub observed: usize,
    pub expected: usize, pub detail: String, pub recommendation: String, }
fn is_bucket_elem_tok(toks: &[LT], pos: usize) -> bool {
    matches!(tk(toks, pos), Some(TK::Int(_, _)))
        || id_at(toks, pos)
            .is_some_and(|w| matches!(w, "u8" | "u16" | "u32" | "u64" | "usize" | "i32" | "i64")) }
fn infer_binding_symbol_on_line(toks: &[LT], arr_pos: usize, line: usize) -> String {
    let mut k = arr_pos;
    while k > 0 {
        k -= 1;
        if line_at(toks, k, 0) != line { break; }
        if is_sym(toks, k, ":") || is_sym(toks, k, "=") {
            if let Some(nm) = id_at(toks, k.saturating_sub(1)) {
                if !matches!(nm, "mut" | "let" | "const" | "static" | "pub") { return nm.to_string(); } } }
    }
    String::from("hash_table") }
fn is_horiz_kernel_body(toks: &[LT], bs: usize, be: usize) -> bool {
    let (mut has_eq, mut has_shift, mut has_tz) = (false, false, false);
    for k in bs..be {
        if is_id(toks, k, "for") { return true; }
        if is_sym(toks, k, "==") { has_eq = true; }
        if is_sym(toks, k, "<<") || (k > bs && is_sym(toks, k - 1, ".") && is_id(toks, k, "wrapping_shl")) {
            has_shift = true; }
        if k > bs && is_sym(toks, k - 1, ".")
            && is_id(toks, k, "trailing_zeros") && is_sym(toks, k + 1, "(")
        {
            has_tz = true; } }
    has_eq && (has_shift || has_tz) }
fn parse_horiz_call_lanes(nm: &str) -> Option<(usize, usize)> {
    let stem = nm.strip_prefix("run_").unwrap_or(nm);
    if let Some(mid) = stem.strip_prefix("probe_tag").and_then(|s| s.strip_suffix("_ballot")) {
        let lanes = mid.parse::<usize>().ok()?;
        return (1..=64).contains(&lanes).then_some((lanes, 4)); }
    if let Some(mid) = stem.strip_prefix("match_eq").and_then(|s| s.strip_suffix("_len")) {
        let lanes = mid.parse::<usize>().ok()?;
        return (1..=64).contains(&lanes).then_some((lanes, 1)); }
    None }
fn push_lane_mismatch(
    findings: &mut Vec<MembraneFinding>, cpu: &CpuProfile, line: usize, symbol: String,
    lanes: usize, elem_bytes: usize,
) {
    let opt = cpu.optimal_lanes(elem_bytes);
    if horizontal_lane_mismatch(lanes, opt) {
        findings.push(MembraneFinding {
            kind: MembraneKind::HorizontalLaneWidthMismatch, line, symbol, observed: lanes, expected: opt,
            detail: format!(
                "{lanes}-lane {elem_bytes}B horizontal kernel mismatches {} ({}b pipe -> {opt} lanes)",
                cpu.name, cpu.native_pipe_bits
            ),
            recommendation: format!("recompile width via zero-cc --emit-spec lz_bundle --cpu {}", cpu.name),
        }); } }
#[must_use]
pub fn audit_covenant_membrane(src: &str, cpu: &CpuProfile, corpus_bytes: usize) -> Vec<MembraneFinding> {
    let files = vec![(String::from("<membrane>"), src.to_string())];
    let (all_toks, _, col) = collect_crate_items(&files, true);
    let toks = all_toks.first().map_or(&[][..], Vec::as_slice);
    let (consts, fns) = (col.consts, col.fns);
    let (mut findings, mut seen_bucket_lines) = (Vec::new(), BTreeSet::new());
    for i in 0..toks.len() {
        let Some((es, sc, buckets, _)) = parse_const_array_span(toks, i, &consts) else { continue; };
        let Some((ies, isc, ways, ipe)) = parse_const_array_span(toks, es, &consts) else { continue; };
        if ipe != sc || isc != ies + 1 || !is_bucket_elem_tok(toks, ies) { continue; }
        if ways >= 8 && buckets >= 1 {
            let cap = (buckets as u64).saturating_mul(ways as u64).saturating_mul(2);
            if (corpus_bytes as u64) > cap {
                let line = line_at(toks, i, 1);
                if seen_bucket_lines.insert(line) {
                    let total = buckets.saturating_mul(ways);
                    let b4 = total >> 2;
                    findings.push(MembraneFinding {
                        kind: MembraneKind::BucketEvictionShiftTax, line,
                        symbol: infer_binding_symbol_on_line(toks, i, line),
                        observed: ways, expected: 1,
                        detail: format!(
                            "{ways}-way x {buckets} buckets ({total} slots) saturates at \
                             {corpus_bytes} B (> 2x capacity {cap} B)"
                        ),
                        recommendation: format!(
                            "flatten to 1-way [u32; {total}] or 4-way [[u32; 4]; {b4}] \
                             to eliminate eviction shift tax"
                        ),
                    }); } } } }
    let mut local_fns = BTreeSet::new();
    for f in &fns {
        local_fns.insert(f.short_name.clone());
        let (ballot_lanes, lce_lanes, lce_arrays, _) = inspect_horiz_kernel_sig(toks, f.sig, &consts);
        if !is_horiz_kernel_body(toks, f.body.0, f.body.1) { continue; }
        if ballot_lanes > 0 {
            push_lane_mismatch(&mut findings, cpu, f.line, f.full_name.clone(), ballot_lanes, 4);
        } else if lce_arrays >= 2 && lce_lanes > 0 {
            push_lane_mismatch(&mut findings, cpu, f.line, f.full_name.clone(), lce_lanes, 1); } }
    let mut seen_calls = BTreeSet::new();
    for i in 0..toks.len() {
        let Some(nm) = id_at(toks, i) else { continue; };
        if !is_sym(toks, i + 1, "(") || (i > 0 && is_id(toks, i - 1, "fn")) || local_fns.contains(nm) {
            continue; }
        let Some((lanes, elem_bytes)) = parse_horiz_call_lanes(nm) else { continue; };
        let line = line_at(toks, i, 1);
        if seen_calls.insert((line, nm.to_string())) {
            push_lane_mismatch(&mut findings, cpu, line, nm.to_string(), lanes, elem_bytes); } }
    findings.sort_by(|a, b| {
        (a.line, a.kind, a.symbol.as_str(), a.observed, a.expected)
            .cmp(&(b.line, b.kind, b.symbol.as_str(), b.observed, b.expected))
    });
    findings }
fn sanitize_memb_field(s: &str) -> String {
    s.chars().map(|c| match c { '|' => '/', '\r' | '\n' => ' ', _ => c }).collect() }
#[must_use]
pub fn emit_membrane_record(f: &MembraneFinding) -> String {
    format!(
        "MEMB1|{}|{}|{}|{}|{}|{}|{}",
        f.kind.tag(), f.line, sanitize_memb_field(&f.symbol), f.observed, f.expected,
        sanitize_memb_field(&f.detail), sanitize_memb_field(&f.recommendation),
    ) }
#[must_use]
pub fn parse_membrane_record(line: &str) -> Option<MembraneFinding> {
    let mut parts = line.trim_end_matches(['\r', '\n']).split('|');
    if parts.next()? != "MEMB1" { return None; }
    let kind = MembraneKind::parse_tag(parts.next()?)?;
    let line = parts.next()?.parse::<usize>().ok()?;
    let symbol = parts.next()?.to_string();
    let observed = parts.next()?.parse::<usize>().ok()?;
    let expected = parts.next()?.parse::<usize>().ok()?;
    let detail = parts.next()?.to_string();
    let recommendation = parts.next()?.to_string();
    if parts.next().is_some() { return None; }
    Some(MembraneFinding { kind, line, symbol, observed, expected, detail, recommendation }) }
#[must_use]
pub fn format_membrane_report(
    cpu: &CpuProfile, corpus_bytes: usize, verdict: CovenantVerdict, findings: &[MembraneFinding],
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out, "MEMBRANE_REPORT verdict={} short={} cpu={} pipe_bits={} corpus_bytes={} findings={}",
        verdict.code(), verdict.short_code(), cpu.name, cpu.native_pipe_bits, corpus_bytes, findings.len()
    );
    for f in findings { let _ = writeln!(out, "{}", emit_membrane_record(f)); }
    out }
