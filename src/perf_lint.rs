use crate::abstract_eval::VerifyError;
use crate::common::{is_ident_continue, is_ident_start, lookup_scalar_meta, strip_int_radix};
use crate::lint_rs::collect_rs_files_opts;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::{env, fs, process::Command};
pub const DEFAULT_AMD_ZEN_EPYC_SPEC: &str = include_str!("../specs/amd_zen_epyc.spec");
pub const DEFAULT_PORTABLE_SPEC: &str = include_str!("../specs/arm_wasm_portable.spec");
#[cfg(not(miri))]
fn perf_clock_start() -> std::time::Instant { std::time::Instant::now() }
#[cfg(not(miri))]
fn perf_clock_us(t0: std::time::Instant) -> u64 { t0.elapsed().as_micros() as u64 }
#[cfg(miri)]
fn perf_clock_start() -> u64 { 0 }
#[cfg(miri)]
fn perf_clock_us(_: u64) -> u64 { 0 }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CpuProfile {
    pub name: String, pub vendor: String, pub family: u32, pub models: Vec<(u32, u32)>, pub l1d_kib: usize,
    pub l1d_ways: usize, pub l2_kib: usize, pub l3_ccx_mib: usize, pub l3_3dv_mib: usize,
        pub ccx_cores: usize,
    pub line_bytes: usize, pub simd: String, pub vec_regs: usize, pub vec_bits: usize,
        pub native_pipe_bits: usize,
    pub pause_cycles: usize, }
impl CpuProfile {
    #[must_use]
    pub fn l1d_bytes(&self) -> usize { self.l1d_kib.saturating_mul(1024) }
    #[must_use]
    pub fn l2_bytes(&self) -> usize { self.l2_kib.saturating_mul(1024) }
    #[must_use]
    pub fn l3_ccx_bytes(&self) -> usize { self.l3_ccx_mib.saturating_mul(1024 * 1024) }
    #[must_use]
    pub fn matches_family_model(&self, f: u32, m: u32) -> bool {
        self.family == f && self.models.iter().any(|&(lo, hi)| m >= lo && m <= hi) }
    #[must_use]
    pub fn matches_vendor_family_model(&self, v: &str, f: u32, m: u32) -> bool {
        self.vendor == v && self.matches_family_model(f, m) }
    #[must_use]
    pub const fn optimal_lanes(&self, elem_bytes: usize) -> usize {
        let eb = if elem_bytes == 0 { 1 } else { elem_bytes };
        optimal_lanes_for_elem_bytes(self.native_pipe_bits, eb) } }
/// @domain native_pipe_bits: 64..=1024
/// @domain elem_bytes: 1..=16
#[must_use]
pub const fn optimal_lanes_for_elem_bytes(native_pipe_bits: usize, elem_bytes: usize) -> usize {
    let raw = (native_pipe_bits >> 3) / elem_bytes; if raw < 1 { 1 } else if raw > 64 { 64 } else { raw } }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PerfRule {
    Perf01, Perf02, Perf03, Perf04, Perf05, Perf06, Perf07, Perf08, Perf09, Perf10, }
impl PerfRule {
    #[must_use]
    pub const fn code(self) -> &'static str {
        const CODES: [&str; 10] = [
            "PERF-01", "PERF-02", "PERF-03", "PERF-04", "PERF-05",
            "PERF-06", "PERF-07", "PERF-08", "PERF-09", "PERF-10", ]; let idx = self as usize;
        if idx < CODES.len() { CODES[idx] } else { "PERF-00" } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PerfSeverity { Low, Medium, High, }
impl PerfSeverity {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self { Self::Low => "LOW", Self::Medium => "MEDIUM", Self::High => "HIGH", } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerfOptions { pub exclude_cfg_test: bool, }
impl Default for PerfOptions { fn default() -> Self { Self { exclude_cfg_test: true } } }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PerfFinding {
    pub file: String, pub line: usize, pub end_line: usize, pub fn_name: String, pub rule: PerfRule,
    pub severity: PerfSeverity, pub cache_bytes: usize, pub impact_score: u64, pub compounding_path: String,
    pub detail: String, pub fix: String, pub replace_hint: String, }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProfileResidencyRow {
    pub profile_name: String, pub l1d_kib: usize, pub l2_kib: usize, pub l1d_cliffs: usize,
    pub l2_overflows: usize, }
#[derive(Clone, Debug)]
pub struct PerfReport {
    pub profile: CpuProfile, pub files_scanned: usize, pub lines_scanned: usize, pub fns_scanned: usize,
    pub edges_scanned: usize, pub elapsed_us: u64, pub findings: Vec<PerfFinding>,
    pub profile_comparison: Vec<ProfileResidencyRow>, pub bench_telemetry: Vec<String>, }
impl PerfReport {
    #[must_use]
    pub fn high_count(&self) -> usize {
        self.findings.iter().filter(|f| f.severity == PerfSeverity::High).count() }
    #[must_use]
    pub fn format_report(&self, max_hotspots: usize) -> String {
        let (mut s, p) = (String::new(), &self.profile);
        let _ = writeln!(s,
            "[PERF-CPU] profile={} family={} l1d={}KiB({}w) l2={}KiB l3_ccx={}MiB line={}B simd={} \
            vec={}x{}b pipe={}b",
      p.name, p.family, p.l1d_kib, p.l1d_ways, p.l2_kib, p.l3_ccx_mib, p.line_bytes, p.simd, p.vec_regs,
          p.vec_bits, p.native_pipe_bits);
        for f in &self.findings {
            let _ = writeln!(s, "  [{}][{}] {}:{}-{} fn={} cache={}B score={} path={} | {} | fix: {} | {}",
                f.rule.code(), f.severity.as_str(), f.file, f.line, f.end_line, f.fn_name, f.cache_bytes,
                f.impact_score, f.compounding_path, f.detail, f.fix, f.replace_hint ); }
        let _ = writeln!(s,
            "[PERF-06] Top Compounding Hotspots (total={} high={} fns={} edges={} wall={:.3}ms):",
            self.findings.len(), self.high_count(), self.fns_scanned, self.edges_scanned,
            (self.elapsed_us as f64) / 1000.0 );
        for (idx, f) in self.findings.iter().take(max_hotspots).enumerate() {
            let l1p = f.cache_bytes.saturating_mul(100).checked_div(p.l1d_bytes()).unwrap_or(0);
            let l2p = f.cache_bytes.saturating_mul(100).checked_div(p.l2_bytes()).unwrap_or(0);
            let _ = writeln!(s,
                "  #{:02} {} [{}] score={} {}:{}-{} fn={} path={} est_l1_l2={}B({}%L1D/{}%L2) \
                fix={} | {}",
                idx + 1, f.rule.code(), f.severity.as_str(), f.impact_score, f.file, f.line, f.end_line,
                f.fn_name, f.compounding_path, f.cache_bytes, l1p, l2p, f.fix, f.replace_hint ); }
        if !self.profile_comparison.is_empty() {
            let parts: Vec<String> = self.profile_comparison.iter().map(|r| {
                    format!("{}({}K/{}K):l1_cliffs={},l2_spill={}",
                        r.profile_name, r.l1d_kib, r.l2_kib, r.l1d_cliffs, r.l2_overflows ) }).collect();
            let _ = writeln!(s, "[PERF-PROFILE-CMP] {}", parts.join(" | ")); }
        for line in &self.bench_telemetry { let _ = writeln!(s, "[PERF-BENCH] {line}"); }
        s } }
fn parse_models(v: &str) -> Result<Vec<(u32, u32)>, VerifyError> {
    let mut out = Vec::new();
    for part in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let (a, b) = part.split_once("..").unwrap_or((part, part));
        let lo = a.trim().parse::<u32>().map_err(|e| VerifyError::Io(format!("bad model '{a}': {e}")))?;
        let hi = b.trim().parse::<u32>().map_err(|e| VerifyError::Io(format!("bad model '{b}': {e}")))?;
        out.push((lo.min(hi), lo.max(hi))); }
    Ok(out) }
fn finish_profile(name: String, kv: &BTreeMap<String, String>) -> Result<CpuProfile, VerifyError> {
    let gu = |k: &str| -> Result<usize, VerifyError> {
        kv.get(k).ok_or_else(|| VerifyError::Io(format!("profile '{name}' missing '{k}'")))?.parse()
            .map_err(|e| VerifyError::Io(format!("profile '{name}' bad '{k}': {e}"))) };
    let vendor = kv.get("vendor").cloned().unwrap_or_else(|| "AuthenticAMD".into());
    let pause_cycles = kv.get("pause_cycles")
        .map_or(Ok(64usize), |r| r.parse().map_err(|e| VerifyError::Io(format!("bad pause_cycles: {e}"))))?;
    let p = CpuProfile { vendor, family: u32::try_from(gu("family")?).unwrap_or(0),
        models: parse_models(kv.get("models").map_or("", String::as_str))?, l1d_kib: gu("l1d_kib")?,
        l1d_ways: gu("l1d_ways")?, l2_kib: gu("l2_kib")?, l3_ccx_mib: gu("l3_ccx_mib")?,
        l3_3dv_mib: gu("l3_3dv_mib")?, ccx_cores: gu("ccx_cores")?, line_bytes: gu("line_bytes")?,
        simd: kv.get("simd").cloned().ok_or_else(|| VerifyError::Io("missing 'simd'".into()))?,
        vec_regs: gu("vec_regs")?, vec_bits: gu("vec_bits")?, native_pipe_bits: gu("native_pipe_bits")?,
        pause_cycles, name, };
    if p.l1d_kib == 0 || p.l2_kib == 0 || p.line_bytes == 0 || p.pause_cycles == 0 {
        return Err(VerifyError::Io(format!("profile '{}' has zero cache parameter", p.name))); }
    Ok(p) }
pub fn parse_cpu_spec(src: &str) -> Result<Vec<CpuProfile>, VerifyError> {
    let (mut out, mut cur, mut kv) = (Vec::new(), None::<String>, BTreeMap::new());
    for raw in src.lines() { let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() { continue; }
        if let Some(sec) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            if let Some(prev) = cur.take() { out.push(finish_profile(prev, &kv)?); kv.clear(); }
            cur = Some(sec.trim().into());
        } else if let Some((k, v)) = line.split_once('=') { kv.insert(k.trim().into(), v.trim().into()); } }
    if let Some(prev) = cur { out.push(finish_profile(prev, &kv)?); }
    if out.is_empty() { return Err(VerifyError::Io("empty cpu spec".into())); }
    Ok(out) }
fn parse_size_kib(raw: &str) -> Option<usize> {
    let s = raw.trim(); if let Some(k) = s.strip_suffix('K') { k.trim().parse().ok()
    } else if let Some(m) = s.strip_suffix('M') {
        m.trim().parse::<usize>().ok().map(|v| v.saturating_mul(1024))
    } else { s.parse::<usize>().ok().map(|v| v >> 10) } }
#[must_use]
pub fn detect_host_cpu_profile(profiles: &[CpuProfile]) -> CpuProfile {
    let (mut vendor, mut fam, mut model) = (None::<String>, None::<u32>, None::<u32>);
    if let Ok(info) = fs::read_to_string("/proc/cpuinfo") {
        for (k, v) in info.lines().filter_map(|l| l.split_once(':')) { let (kt, vt) = (k.trim(), v.trim());
            if vendor.is_none() && kt == "vendor_id" { vendor = Some(vt.into());
            } else if fam.is_none() && kt == "cpu family" { fam = vt.parse().ok();
            } else if model.is_none() && kt == "model" { model = vt.parse().ok(); }
            if vendor.is_some() && fam.is_some() && model.is_some() { break; } } }
    let (mut l1d, mut ways, mut l2, mut lb) = (None, None, None, None);
    for idx in 0..8 { let base = format!("/sys/devices/system/cpu/cpu0/cache/index{idx}");
        let Ok(lvl) = fs::read_to_string(format!("{base}/level")) else { continue; };
        let ty = fs::read_to_string(format!("{base}/type")).unwrap_or_default();
        let sz = fs::read_to_string(format!("{base}/size")).ok().and_then(|s| parse_size_kib(&s));
        let ws =
            fs::read_to_string(format!("{base}/ways_of_associativity")).ok().and_then(|s| s.trim().parse()
                .ok());
        let cl =
            fs::read_to_string(format!("{base}/coherency_line_size")).ok().and_then(|s| s.trim().parse()
                .ok());
        if lvl.trim() == "1" && ty.trim() == "Data" { l1d = sz; ways = ws; lb = cl;
        } else if lvl.trim() == "2" { l2 = sz; } }
    let mut best = fam.zip(model).and_then(|(f, m)| { vendor.as_deref()
                .and_then(|v| profiles.iter().find(|p| p.matches_vendor_family_model(v, f, m)).cloned())
                .or_else(|| profiles.iter().find(|p| p.matches_family_model(f, m)).cloned()) }).or_else(|| {
            l1d.zip(l2).and_then(|(a, b)| profiles.iter().find(|p| p.l1d_kib == a && p.l2_kib == b).cloned())
        }).or_else(|| profiles.iter().find(|p| p.name == "zen2_rome").cloned())
        .or_else(|| profiles.first().cloned()).unwrap_or_else(|| CpuProfile {
            name: "zen2_rome".into(), vendor: "AuthenticAMD".into(), family: 23, models: vec![(113, 113)],
            l1d_kib: 32, l1d_ways: 8, l2_kib: 512, l3_ccx_mib: 16, l3_3dv_mib: 0, ccx_cores: 4,
                line_bytes: 64,
            simd: "avx2".into(), vec_regs: 16, vec_bits: 256, native_pipe_bits: 256, pause_cycles: 64, });
    if let Some(v) = l1d.filter(|&v| v > 0) { best.l1d_kib = v; }
    if let Some(v) = ways.filter(|&v| v > 0) { best.l1d_ways = v; }
    if let Some(v) = l2.filter(|&v| v > 0) { best.l2_kib = v; }
    if let Some(v) = lb.filter(|&v| v > 0) { best.line_bytes = v; }
    best }
pub fn all_supported_cpu_specs() -> Result<Vec<CpuProfile>, VerifyError> {
    let mut profiles = parse_cpu_spec(DEFAULT_AMD_ZEN_EPYC_SPEC)?;
    profiles.extend(parse_cpu_spec(DEFAULT_PORTABLE_SPEC)?); Ok(profiles) }
fn load_cpu_profiles(spec_path: Option<&Path>) -> Result<Vec<CpuProfile>, VerifyError> {
    match spec_path { Some(p) => {
            let src = fs::read_to_string(p).map_err(|e| VerifyError::Io(format!("{}: {e}", p.display())))?;
            parse_cpu_spec(&src) }
        None => all_supported_cpu_specs(), } }
pub fn resolve_cpu_profile(cpu: &str, spec_path: Option<&Path>,
) -> Result<(CpuProfile, Vec<CpuProfile>), VerifyError> { let profiles = load_cpu_profiles(spec_path)?;
    let chosen = if cpu == "auto" { detect_host_cpu_profile(&profiles) } else {
        profiles.iter().find(|p| p.name == cpu).cloned().ok_or_else(|| {
            let names: Vec<&str> = profiles.iter().map(|p| p.name.as_str()).collect();
            VerifyError::Io(format!("unknown cpu profile '{cpu}' (expected auto or one of: {})",
                names.join(", ") )) })? }; Ok((chosen, profiles)) }
pub fn resolve_cpu_profiles(cpu: &str, spec_path: Option<&Path>,
) -> Result<(Vec<CpuProfile>, Vec<CpuProfile>), VerifyError> { if cpu == "all" {
        let profiles = load_cpu_profiles(spec_path)?; return Ok((profiles.clone(), profiles)); }
    let (chosen, profiles) = resolve_cpu_profile(cpu, spec_path)?; Ok((vec![chosen], profiles)) }
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TK { Id(String), Int(u64, Option<usize>), Sym(&'static str), }
#[derive(Clone, Debug)]
pub(crate) struct LT { pub(crate) k: TK, pub(crate) line: usize, }
#[inline]
pub(crate) fn tk(toks: &[LT], i: usize) -> Option<&TK> { toks.get(i).map(|t| &t.k) }
#[inline]
pub(crate) fn sl(toks: &[LT], s: usize, e: usize) -> &[LT] { toks.get(s..e).unwrap_or(&[]) }
#[inline]
pub(crate) fn is_sym(toks: &[LT], i: usize, s: &str) -> bool { matches!(tk(toks, i),
    Some(TK::Sym(x)) if *x == s) }
#[inline]
pub(crate) fn is_id(toks: &[LT], i: usize, w: &str) -> bool { matches!(tk(toks, i),
    Some(TK::Id(x)) if x == w) }
#[inline]
pub(crate) fn id_at(toks: &[LT], i: usize) -> Option<&str> {
    match tk(toks, i) { Some(TK::Id(w)) => Some(w.as_str()), _ => None, } }
#[inline]
pub(crate) fn line_at(toks: &[LT], i: usize, dflt: usize) -> usize { toks.get(i).map_or(dflt, |t| t.line) }
#[inline]
fn starts_upper(s: &str) -> bool { s.as_bytes().first().is_some_and(u8::is_ascii_uppercase) }
#[inline]
fn loop_mult(depth: usize) -> u64 {
    match depth { 0 => 1, 1 => 10, 2 => 100, _ => 1000, } }
#[inline]
fn fn_file(files: &[(String, String)], idx: usize) -> &str { files.get(idx).map_or("", |x| x.0.as_str()) }
#[inline]
fn fn_src(files: &[(String, String)], idx: usize) -> &str { files.get(idx).map_or("", |x| x.1.as_str()) }
fn elem_ty_for_bytes(eb: usize) -> &'static str {
    match eb { 1 => "u8", 2 => "u16", 4 => "u32", 8 => "u64", 16 => "u128", _ => "u8" } }
pub(crate) fn src_line(src: &str, line: usize) -> &str { if line == 0 { return ""; }
    src.lines().nth(line.saturating_sub(1)).map_or("", str::trim) }
pub(crate) fn clip_snippet(s: &str, max_chars: usize) -> String {
    let (mut out, mut prev_ws, mut cnt) = (String::new(), false, 0usize);
    for ch in s.trim().chars() { let ws = ch.is_whitespace(); if ws && prev_ws { continue; }
        if cnt >= max_chars { out.push_str("..."); break; }
        out.push(if ws { ' ' } else { ch }); prev_ws = ws; cnt = cnt.saturating_add(1); }
    out }
pub(crate) fn fmt_replace_hint(src: &str, start: usize, end: usize, replacement: &str) -> String {
    let e = end.max(start); let excerpt = if e > start {
        format!("{} .. {}", clip_snippet(src_line(src, start), 34), clip_snippet(src_line(src, e), 34))
    } else { clip_snippet(src_line(src, start), 72) };
    format!("replace L{start}..L{e}: `{excerpt}` => `{replacement}`") }
pub(crate) fn stmt_end_line(toks: &[LT], idx: usize, limit: usize, fallback: usize) -> usize {
    let se = skip_stmt(toks, idx, limit); line_at(toks, se, fallback).max(fallback) }
fn extract_ident_before<'a>(line: &'a str, needle: &str) -> Option<&'a str> {
    let pos = line.find(needle)?; let prefix = line.get(..pos)?.trim_end(); let bytes = prefix.as_bytes();
    let mut s = bytes.len();
    while s > 0 { let c = bytes.get(s.saturating_sub(1)).copied().unwrap_or(0);
        if is_ident_continue(c) || c == b'.' { s = s.saturating_sub(1); } else { break; } }
    let cand = prefix.get(s..)?.trim_start_matches('.');
    (!cand.is_empty() && cand.bytes().next().is_some_and(is_ident_start)).then_some(cand) }
fn extract_let_var(line: &str) -> Option<&str> {
    let rest = line.trim_start().strip_prefix("let ")?.trim_start();
    let rest = rest.strip_prefix("mut ").map_or(rest, str::trim_start);
    let end = rest.bytes().position(|b| !is_ident_continue(b)).unwrap_or(rest.len());
    let cand = rest.get(..end)?; (!cand.is_empty()).then_some(cand) }
fn extract_buf_name(line: &str, fallback: &str) -> String {
    extract_ident_before(line, ".resize(").or_else(|| extract_ident_before(line, ".reserve("))
        .or_else(|| extract_ident_before(line, ".to_vec("))
        .or_else(|| extract_ident_before(line, ".clone(")).or_else(|| extract_let_var(line))
        .unwrap_or(fallback).to_string() }
fn extract_if_cond(line: &str) -> Option<&str> {
    let pos = line.find("if ")?; let rest = line.get(pos.saturating_add(3)..)?;
    let end = rest.find('{').unwrap_or(rest.len()); let cand = rest.get(..end)?.trim();
    (!cand.is_empty()).then_some(cand) }
fn extract_binop_operands(toks: &[LT], op_idx: usize) -> (String, String) {
    let lhs = if let Some(w) = id_at(toks, op_idx.saturating_sub(1)) {
        if op_idx >= 3 && is_sym(toks, op_idx.saturating_sub(2), ".") {
            id_at(toks, op_idx.saturating_sub(3)).map_or_else(|| w.to_string(), |r| format!("{r}.{w}"))
        } else { w.to_string() } } else { "idx".to_string() };
    let rhs = if let Some(w) = id_at(toks, op_idx.saturating_add(1)) {
        if is_sym(toks, op_idx.saturating_add(2), ".") {
            if let Some(m) = id_at(toks, op_idx.saturating_add(3)) {
                if is_sym(toks, op_idx.saturating_add(4), "(") { format!("{w}.{m}()") } else {
                    format!("{w}.{m}") }
            } else { w.to_string() } } else { w.to_string() } } else { "stride".to_string() }; (lhs, rhs) }
fn extract_iter_slice(hsl: &[LT]) -> Option<&str> {
    let in_pos = hsl.iter().position(|t| matches!(&t.k, TK::Id(w) if w == "in"))?;
    let mut k = in_pos.saturating_add(1);
    while k < hsl.len() { match hsl.get(k).map(|t| &t.k) { Some(TK::Sym("&")) => k = k.saturating_add(1),
            Some(TK::Id(w)) if w == "mut" => k = k.saturating_add(1),
            Some(TK::Id(w)) => return Some(w.as_str()), _ => return None, } }
    None }
fn perf03_alloc_hint(src: &str, line: usize, end_line: usize, ak: &str, via: Option<&str>) -> String {
    let buf = extract_buf_name(src_line(src, line), "scratch"); let rep = if let Some(callee) = via {
        format!("{callee}_arena(&mut state, ...); \
            // or if {buf}.capacity() < need {{ {buf}.reserve(need.saturating_sub({buf}.len())); }}")
    } else if matches!(ak, ".to_vec()" | ".clone()") {
        format!("arena.scratch.clear(); arena.scratch.extend_from_slice({buf});") } else {
        format!("if {buf}.capacity() < need {{ {buf}.reserve(need.saturating_sub({buf}.len())); }} \
            {buf}.clear();")
    }; fmt_replace_hint(src, line, end_line, &rep) }
fn push_f(out: &mut Vec<PerfFinding>, loc: (&str, usize, usize, &str), rule: PerfRule, sev: PerfSeverity,
    cb: usize, score: u64, path: String, detail: String, fix: String, replace_hint: String,) {
    out.push(PerfFinding {
        file: loc.0.into(), line: loc.1, end_line: loc.2.max(loc.1), fn_name: loc.3.into(), rule,
            severity: sev,
        cache_bytes: cb, impact_score: score, compounding_path: path, detail, fix, replace_hint, }); }
fn prim_sz(name: &str) -> Option<(usize, usize)> {
    if let Some(meta) = lookup_scalar_meta(name) { return Some((meta.bytes, meta.bytes)); }
    match name { "f32" | "char" => Some((4, 4)), "f64" => Some((8, 8)), "u128" | "i128" => Some((16, 16)),
        _ => None, } }
pub(crate) fn lex_rust_lines(src: &str) -> Vec<LT> { const MULTI: &[&str] = &[
        "..=", "<<=", ">>=", "..", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "<<", ">>", "+=", "-=",
            "*=",
        "/=", "%=", "::",];
    const SINGLE: &[&str] = &[
        "(", ")", "{", "}", "[", "]", ",", ":", ";", "=", "+", "-", "*", "/", "%", "&", "|", "^", "<", ">",
            "!", "?",
        ".", "#",];
    let (b, n, mut i, mut line, mut out) = (src.as_bytes(), src.len(), 0usize, 1usize, Vec::new());
    while i < n { let c = b.get(i).copied().unwrap_or(0); if c == b'\n' { line += 1; i += 1; continue; }
        if c.is_ascii_whitespace() { i += 1; continue; }
        let rest = b.get(i..).unwrap_or(&[]); if rest.starts_with(b"//") {
            while i < n && b.get(i) != Some(&b'\n') { i += 1; }
            continue; }
        if rest.starts_with(b"/*") { let mut d = 1usize; i += 2;
            while i < n && d > 0 { let sub = b.get(i..).unwrap_or(&[]); if b.get(i) == Some(&b'\n') {
                    line += 1; i += 1; } else if sub.starts_with(b"/*") { d += 1; i += 2;
                } else if sub.starts_with(b"*/") { d -= 1; i += 2; } else { i += 1; } }
            continue; }
        if c == b'r' && matches!(b.get(i + 1), Some(&b'"' | &b'#')) { let (mut k, mut h) = (i + 1, 0usize);
            while b.get(k) == Some(&b'#') { h += 1; k += 1; }
            if b.get(k) == Some(&b'"') { k += 1;
                while k < n { if b.get(k) == Some(&b'\n') { line += 1; }
                    if b.get(k) == Some(&b'"')
                        && b.get(k + 1..k + 1 + h).is_some_and(|s| s.iter().all(|&x| x == b'#'))
                    { k += 1 + h; break; }
                    k += 1; }
                i = k; continue; } }
        if c == b'"' || (c == b'b' && b.get(i + 1) == Some(&b'"')) { i += 1 + usize::from(c == b'b');
            while i < n { let ch = b.get(i).copied().unwrap_or(0); if ch == b'\n' { line += 1; i += 1;
                } else if ch == b'\\' { i = (i + 2).min(n); } else { i += 1; if ch == b'"' { break; } } }
            out.push(LT { k: TK::Sym("@"), line }); continue; }
        if c == b'\'' || (c == b'b' && b.get(i + 1) == Some(&b'\'')) {
            let p = i + 1 + usize::from(c == b'b'); if b.get(p) == Some(&b'\\') {
                let mut k = (p + 2).min(n);
                while k < n && !matches!(b.get(k), Some(&b'\'' | &b'\n')) { k += 1; }
                i = k + usize::from(b.get(k) == Some(&b'\''));
                out.push(LT { k: TK::Int(0, Some(1)), line }); continue;
            } else if b.get(p + 1) == Some(&b'\'') { i = p + 2;
                out.push(LT { k: TK::Int(0, Some(1)), line }); continue; }
            i += 1;
            while i < n && b.get(i).copied().is_some_and(is_ident_continue) { i += 1; }
            continue; }
        if is_ident_start(c) { let s = i;
            while i < n && b.get(i).copied().is_some_and(is_ident_continue) { i += 1; }
            if let Some(id) = src.get(s..i) { out.push(LT { k: TK::Id(id.into()), line }); }
            continue; }
        if c.is_ascii_digit() { let s = i;
            while i < n && b.get(i).copied().is_some_and(is_ident_continue) { i += 1; }
            if b.get(i) == Some(&b'.') && b.get(i + 1).is_some_and(u8::is_ascii_digit) { i += 1;
                while i < n && b.get(i).copied().is_some_and(is_ident_continue) { i += 1; }
                let fsz = if src.get(s..i).unwrap_or("").ends_with("f32") { 4 } else { 8 };
                out.push(LT { k: TK::Int(0, Some(fsz)), line }); continue; }
            let clean: String = src.get(s..i).unwrap_or("").chars().filter(|&ch| ch != '_').collect();
            let (rad, body) = strip_int_radix(&clean);
            let end = body.find(|ch: char| !ch.is_digit(rad)).unwrap_or(body.len());
            let val = u64::from_str_radix(body.get(..end).unwrap_or(""), rad).unwrap_or(0);
            let sz = prim_sz(body.get(end..).unwrap_or("")).map(|x| x.0);
            out.push(LT { k: TK::Int(val, sz), line }); continue; }
        if let Some(&m) = MULTI.iter().find(|&&m| rest.starts_with(m.as_bytes())) {
            out.push(LT { k: TK::Sym(m), line }); i += m.len(); } else { out.push(LT {
                k: TK::Sym(SINGLE.iter().copied().find(|x| x.as_bytes().first() == Some(&c)).unwrap_or("@")),
                    line,
            }); i += 1; } }
    out }
pub(crate) fn skip_pair(toks: &[LT], i: usize, open: &str, close: &str) -> usize {
    if !is_sym(toks, i, open) { return i; }
    let (mut depth, ang) = (1usize, close == ">");
    for (pos, tok) in toks.iter().enumerate().skip(i + 1) { if let TK::Sym(sym) = tok.k { if sym == open {
                depth += 1; } else if sym == close { depth = depth.saturating_sub(1);
            } else if ang && sym == ">>" { depth = depth.saturating_sub(2); } }
        if depth == 0 { return pos + 1; } }
    toks.len() }
fn skip_until_top_sym(toks: &[LT], mut i: usize, end: usize, stop: &str, skip_curly: bool) -> usize {
    while i < end && !is_sym(toks, i, stop) { i = match tk(toks, i) {
            Some(TK::Sym("{")) if skip_curly => skip_pair(toks, i, "{", "}"),
            Some(TK::Sym("(")) => skip_pair(toks, i, "(", ")"),
            Some(TK::Sym("[")) => skip_pair(toks, i, "[", "]"), _ => i + 1, }; }
    i.min(end) }
pub(crate) fn skip_stmt(toks: &[LT], i: usize, end: usize) -> usize {
    skip_until_top_sym(toks, i, end, ";", true) }
pub(crate) fn skip_to_lbrace(toks: &[LT], mut i: usize, end: usize) -> usize {
    while i < end && !is_sym(toks, i, "{") { i += 1; }
    i }
fn skip_to_body_or_semi(toks: &[LT], mut j: usize, end: usize) -> usize {
    while j < end { match tk(toks, j) {
            Some(TK::Sym("{" | ";")) => break, Some(TK::Sym("(")) => j = skip_pair(toks, j, "(", ")"),
            Some(TK::Sym("[")) => j = skip_pair(toks, j, "[", "]"),
            Some(TK::Sym("<")) => j = skip_pair(toks, j, "<", ">"), _ => j += 1, } }
    j }
pub(crate) fn find_top_sym(toks: &[LT], s: usize, e: usize, target: &str) -> Option<usize> {
    let mut d = 0usize;
    for k in s..e { match tk(toks, k) { Some(TK::Sym("[" | "(" | "<" | "{")) => d += 1,
            Some(TK::Sym("]" | ")" | ">" | "}")) => d = d.saturating_sub(1),
            Some(TK::Sym(">>")) => d = d.saturating_sub(2),
            Some(TK::Sym(sym)) if d == 0 && *sym == target => return Some(k), _ => {} } }
    None }
fn skip_path_prefix(toks: &[LT], mut s: usize, e: usize) -> usize {
    while s + 2 < e && id_at(toks, s).is_some() && is_sym(toks, s + 1, "::") { s += 2; }
    s }
type LayoutMap = BTreeMap<String, (usize, usize, bool)>;
pub(crate) type ConstMap = BTreeMap<String, (u64, usize)>;
pub(crate) fn eval_const(toks: &[LT], s: usize, e: usize, consts: &ConstMap) -> Option<u64> { let mut i = s;
    let atom = |pos: &mut usize| -> Option<u64> { match tk(toks, *pos)? { TK::Sym("(") => {
                let pe = skip_pair(toks, *pos, "(", ")");
                let v = eval_const(toks, *pos + 1, pe.saturating_sub(1), consts)?; *pos = pe; Some(v) }
            TK::Int(v, _) => { *pos += 1; Some(*v) }
            TK::Id(nm) => { *pos += 1; consts.get(nm).map(|&(v, _)| v) }
            _ => None, } }; let mut acc = atom(&mut i)?;
    while i < e { if is_id(toks, i, "as") { i = (i + 2).min(e); continue; }
        let Some(TK::Sym(op)) = tk(toks, i) else { break; };
        if !matches!(*op, "+" | "-" | "*" | "/" | "<<" | ">>") { break; }
        i += 1; let rhs = atom(&mut i)?; acc = match *op {
            "+" => acc.checked_add(rhs)?, "-" => acc.checked_sub(rhs)?, "*" => acc.checked_mul(rhs)?,
            "/" => acc.checked_div(rhs)?,
            "<<" => u32::try_from(rhs).ok().filter(|&sh| sh < 64).and_then(|sh| acc.checked_shl(sh))?,
            ">>" => u32::try_from(rhs).ok().filter(|&sh| sh < 64).and_then(|sh| acc.checked_shr(sh))?,
            _ => return None, }; }
    Some(acc) }
/// @domain off: 0..=1048576
/// @domain max_al: 1..=4096
/// @domain sizes: 0..=65536
/// @domain aligns: 1..=4096
/// @domain mask: 0..=3
fn layout_fields(
    mut off: usize, mut max_al: usize, sizes: &[usize; 2], aligns: &[usize; 2], mask: u8,
) -> (usize, usize) {
    for lane in 0..2usize {
        if ((mask >> lane) & 1) != 0 {
            let sz = sizes[lane];
            let ea = aligns[lane];
            if ea > max_al { max_al = ea; }
            let r = off % ea;
            if r != 0 { off = off.saturating_add(ea.saturating_sub(r)); }
            off = off.saturating_add(sz);
        }
    }
    (off, max_al)
}
fn val_layout(toks: &[LT], pos: usize, consts: &ConstMap, structs: &LayoutMap) -> Option<(usize, usize,
    bool)> {
    match tk(toks, pos)? { TK::Int(_, Some(sz)) => Some((*sz, *sz, true)),
        TK::Id(nm) => consts.get(nm).map(|&(_, sz)| (sz, sz, true)).or_else(|| structs.get(nm).copied()),
        _ => None, } }
pub(crate) fn strip_lt_parens(toks: &[LT], mut s: usize, mut e: usize) -> (usize, usize) {
    while s + 2 <= e && is_sym(toks, s, "(") && skip_pair(toks, s, "(", ")") == e { s += 1; e -= 1; }
    (s, e) }
pub(crate) fn parse_const_array_span(toks: &[LT], pos: usize, consts: &ConstMap,
) -> Option<(usize, usize, usize, usize)> { if !is_sym(toks, pos, "[") { return None; }
    let pe = skip_pair(toks, pos, "[", "]");
    let sc = find_top_sym(toks, pos + 1, pe.saturating_sub(1), ";")?;
    let len = usize::try_from(eval_const(toks, sc + 1, pe.saturating_sub(1), consts)?).ok()?;
    Some((pos + 1, sc, len, pe)) }
fn ty_layout(toks: &[LT], s: usize, e: usize, consts: &ConstMap, structs: &LayoutMap,
) -> Option<(usize, usize, bool)> { let s = skip_path_prefix(toks, s, e);
    match tk(toks, s)? { TK::Sym("[") => {
            let (es_s, sc, len, _) = parse_const_array_span(toks, s, consts)?;
            let (es, ea, ep) = ty_layout(toks, es_s, sc, consts, structs)?;
            Some((es.saturating_mul(len), ea, ep)) }
        TK::Sym("(") => { let pe = skip_pair(toks, s, "(", ")");
            let (mut cur, mut elems, mut pod) = (s + 1, Vec::new(), true);
            while cur < pe.saturating_sub(1) {
                let nxt = find_top_sym(toks, cur, pe.saturating_sub(1), ",").unwrap_or(pe.saturating_sub(1));
                if cur < nxt { let (sz, al, p) = ty_layout(toks, cur, nxt, consts, structs)
                        .or_else(|| val_layout(toks, cur, consts, structs))?; elems.push((sz, al));
                    pod &= p; }
                cur = nxt + 1; }
            if elems.is_empty() { return Some((0, 1, true)); }
            elems.sort_by(|a, b| b.1.cmp(&a.1));
            let (mut off, mut al) = (0usize, 1usize);
            for grp in elems.chunks(2) {
                let (mut sb, mut ab, mut m) = ([0usize; 2], [1usize; 2], 0u8);
                for (k, &(fs, fa)) in grp.iter().enumerate() { sb[k] = fs; ab[k] = fa.max(1); m |= 1u8 << k; }
                (off, al) = layout_fields(off, al, &sb, &ab, m);
            }
            let r = off.checked_rem(al).unwrap_or(0);
            let sz = if r == 0 { off } else { off.saturating_add(al - r) };
            Some((sz, al, pod)) }
        TK::Sym("&") => Some((16, 8, false)), TK::Id(nm) => {
            if let Some((sz, al)) = prim_sz(nm) { return Some((sz, al, true)); }
            if matches!(nm.as_str(), "Vec"
                    | "String"
                    | "Box"
                    | "HashMap"
                    | "BTreeMap"
                    | "Mutex"
                    | "RefCell"
                    | "OnceLock"
                    | "File"
                    | "Arc"
                    | "Rc"
            ) { return Some((24, 8, false)); }
            if nm == "Option" && s + 1 < e && is_sym(toks, s + 1, "<") {
                let ae = skip_pair(toks, s + 1, "<", ">");
                let (is_, ia, ip) = ty_layout(toks, s + 2, ae.saturating_sub(1), consts, structs)?;
                return Some((is_.saturating_add(ia), ia, ip)); }
            structs.get(nm).copied() }
        _ => None, } }
fn fixed_arr_bytes(toks: &[LT], mut s: usize, e: usize, consts: &ConstMap,
    layouts: &LayoutMap) -> Option<usize> {
    if is_sym(toks, s, "&") { s += 1; }
    if is_id(toks, s, "mut") { s += 1; }
    s = skip_path_prefix(toks, s, e); if is_id(toks, s, "Box") && s + 1 < e && is_sym(toks, s + 1, "<") {
        let ae = skip_pair(toks, s + 1, "<", ">");
        return fixed_arr_bytes(toks, s + 2, ae.saturating_sub(1), consts, layouts); }
    if is_sym(toks, s, "[") { let (sz, _, _) = ty_layout(toks, s, e, consts, layouts)?;
        return (sz > 0).then_some(sz); }
    None }
fn pointee_bytes(toks: &[LT], s: usize, e: usize, consts: &ConstMap, layouts: &LayoutMap,
    enums: &BTreeMap<String, (usize, usize)>,) -> Option<(usize, usize)> {
    let s = skip_path_prefix(toks, s, e);
    match tk(toks, s)? { TK::Sym("[") => {
            let (es_s, sc, len, _) = parse_const_array_span(toks, s, consts)?;
            let (es, _, _) = ty_layout(toks, es_s, sc, consts, layouts)?;
            Some((es.saturating_mul(len), es)) }
        TK::Id(nm)
            if matches!(nm.as_str(), "Box" | "Option" | "Result") && s + 1 < e && is_sym(toks, s + 1, "<")
                => {
            let ae = skip_pair(toks, s + 1, "<", ">"); pointee_bytes(toks, s + 2,
                find_top_sym(toks, s + 2, ae.saturating_sub(1), ",").unwrap_or(ae.saturating_sub(1)), consts,
                layouts, enums,) }
        TK::Id(nm) => enums.get(nm).copied().or_else(|| layouts.get(nm).map(|&(sz, _, _)| (sz, sz))), _
            => None, }
}
fn elem_meta(toks: &[LT], s: usize, e: usize, consts: &ConstMap, layouts: &LayoutMap,
) -> (Option<usize>, Option<String>) { let mut cur = s + usize::from(is_sym(toks, s, "&"));
    if is_id(toks, cur, "mut") { cur += 1; }
    cur = skip_path_prefix(toks, cur, e); let (is_, ie) = match tk(toks, cur) {
        Some(TK::Id(nm)) if matches!(nm.as_str(), "Vec" | "Box") && cur + 1 < e && is_sym(toks, cur + 1,
            "<") => {
            let ae = skip_pair(toks, cur + 1, "<", ">"); if is_sym(toks, cur + 2, "[") {
                let pe = skip_pair(toks, cur + 2, "[", "]");
                (cur + 3, find_top_sym(toks, cur + 3, pe.saturating_sub(1),
                    ";").unwrap_or(pe.saturating_sub(1)))
            } else { (cur + 2, ae.saturating_sub(1)) } }
        Some(TK::Sym("[")) => { let pe = skip_pair(toks, cur, "[", "]");
            (cur + 1, find_top_sym(toks, cur + 1, pe.saturating_sub(1), ";").unwrap_or(pe.saturating_sub(1)))
        }
        _ => return (None, None), }; (ty_layout(toks, is_, ie, consts, layouts).map(|x| x.0),
        id_at(toks, skip_path_prefix(toks, is_, ie)).filter(|w| starts_upper(w)).map(str::to_string),) }
#[derive(Clone)]
struct StructRec {
    file_idx: usize, line: usize, name: String, repr_c: bool, repr_packed: bool, explicit_align: usize,
    fields: Vec<(String, usize, usize)>, }
#[derive(Clone)]
struct EnumRec { file_idx: usize, name: String, spans: Vec<(usize, usize)>, }
#[derive(Clone)]
pub(crate) struct FnRec {
    pub(crate) file_idx: usize, pub(crate) line: usize, pub(crate) full_name: String,
        pub(crate) short_name: String,
    pub(crate) self_ty: Option<String>, pub(crate) vis: u8,
    is_const: bool, pub(crate) sig: (usize, usize), pub(crate) body: (usize, usize), has_mut_self: bool,
    has_mut_vec: bool, has_budget_param: bool, clears_mut_param: bool, mut_struct_params: Vec<String>,
    ret_span: Option<(usize, usize)>, ret_bool: bool, ret_vec_u8: bool, ret_any_vec: bool, ret_box_arr: bool,
    ret_ty_names: BTreeSet<String>, is_min_len_helper: bool, top_allocs: Vec<(usize, String)>,
    loop_allocs: Vec<(usize, String)>, }
struct CallRec {
    caller: usize, file_idx: usize, qual: Option<String>, recv_ty: Option<String>, short: String, is_m: bool,
    is_self: bool, loop_depth: usize, }
struct WorksetRec {
    file_idx: usize, line: usize, end_line: usize, fn_name: String, loop_depth: usize, bytes: usize,
    elem_bytes: usize, desc: String, is_state: bool, }
#[derive(Clone)]
struct FieldMeta {
    is_buf: bool, elem_bytes: Option<usize>, elem_struct: Option<String>, ty_name: Option<String>,
    pointee_bytes: usize, fixed_bytes: usize, }
#[derive(Clone)]
pub(crate) struct CollectOut {
    pub(crate) consts: ConstMap, pending_consts: Vec<(usize, String, usize, usize, usize)>,
        structs: Vec<StructRec>,
    enums: Vec<EnumRec>, pub(crate) fns: Vec<FnRec>, }
fn parse_attr(toks: &[LT], s: usize, e: usize, tf: &mut bool, rc: &mut bool, rp: &mut bool, al: &mut usize) {
    let st = sl(toks, s, e);
    let first = st.first().and_then(|t| match &t.k { TK::Id(w) => Some(w.as_str()), _ => None, });
    if first == Some("test")
        || (first == Some("cfg") && st.iter().any(|t| matches!(&t.k, TK::Id(w) if w == "test"
            || w == "kani")))
    { *tf = true; }
    if first != Some("repr") { return; }
    for (idx, t) in st.iter().enumerate() { if let TK::Id(w) = &t.k { if w == "C" { *rc = true;
            } else if w == "packed" { *rp = true; } else if w == "align" {
                if let Some(TK::Int(v, _)) = st.get(idx + 2).map(|x| &x.k) { *al = (*al).max(*v as usize); }
            } } } }
fn parse_fn_sig(toks: &[LT], sig: (usize, usize), self_ty: Option<&str>, f: &mut FnRec) {
    let (mut i, e) = sig; if is_sym(toks, i, "<") { i = skip_pair(toks, i, "<", ">").min(e); }
    if i < e && is_sym(toks, i, "(") { let pe = skip_pair(toks, i, "(", ")").min(e);
        for k in (i + 1)..pe.saturating_sub(1) {
            if is_sym(toks, k, ":") && id_at(toks,
                k.saturating_sub(1)).is_some_and(|p| p.contains("budget")) {
                f.has_budget_param = true; }
            if is_sym(toks, k, "&") && is_id(toks, k + 1, "mut") {
                if is_id(toks, k + 2, "self") { f.has_mut_self = true; }
                if let Some(tn) = id_at(toks, skip_path_prefix(toks, k + 2, pe)) { if tn == "Vec" {
                        f.has_mut_vec = true;
                    } else if starts_upper(tn) && !matches!(tn, "String" | "Box" | "Option" | "Result") {
                        f.mut_struct_params.push(tn.into()); } } } }
        i = pe; }
    if i < e && is_sym(toks, i, "->") { let (rs, re) = (i + 1, e); f.ret_span = Some((rs, re));
        let rsl = sl(toks, rs, re); f.ret_bool = rsl.len() == 1 && is_id(toks, rs, "bool");
        f.ret_any_vec =
            rsl.windows(2).any(|w| matches!((&w[0].k, &w[1].k), (TK::Id(v), TK::Sym("<")) if v == "Vec"));
        f.ret_vec_u8 = rsl.windows(4).any(|w| {
            matches!((&w[0].k, &w[1].k, &w[2].k, &w[3].k), (TK::Id(v), TK::Sym("<"), TK::Id(u),
      TK::Sym(">")) if v == "Vec" && u == "u8") }); f.ret_box_arr = rsl.windows(3)
            .any(|w| matches!((&w[0].k, &w[1].k, &w[2].k), (TK::Id(b), TK::Sym("<"),
                TK::Sym("[")) if b == "Box"));
        for t in rsl { if let TK::Id(w) = &t.k { if w == "Self" {
                    if let Some(st) = self_ty { f.ret_ty_names.insert(st.into()); }
                } else if starts_upper(w) && !matches!(w.as_str(), "Result" | "Option" | "Box" | "Vec"
                    | "Error") {
                    f.ret_ty_names.insert(w.clone()); } } } } }
fn has_len_lt_cmp(toks: &[LT], s: usize, e: usize) -> bool {
    (s..e).any(|k| {
        is_sym(toks, k, ".") && is_id(toks, k + 1, "len") && is_sym(toks, k + 2, "(") && is_sym(toks, k + 3,
            ")")
            && matches!(tk(toks, k + 4), Some(TK::Sym("<" | "<=")))
            && sl(toks, k + 5, (k + 12).min(e)).iter().any(|t| { matches!(&t.k, TK::Id(x) if x == "len") })
    }) }
fn collect_items_range(file_idx: usize, toks: &[LT], mut i: usize, end: usize, skip_tests: bool,
    self_ty: Option<&str>, out: &mut CollectOut,) {
    let (mut tf, mut vis, mut rc, mut rp, mut al) = (false, 0u8, false, false, 0usize);
    while i < end { if is_sym(toks, i, "#") { let b = i + 1 + usize::from(is_sym(toks, i + 1, "!"));
            if is_sym(toks, b, "[") { let be = skip_pair(toks, b, "[", "]"); if b == i + 1 {
                    parse_attr(toks, b + 1, be.saturating_sub(1), &mut tf, &mut rc, &mut rp, &mut al); }
                i = be; continue; } }
        let kw = id_at(toks, i).unwrap_or(""); if matches!(kw, "pub" | "crate" | "unsafe" | "async") {
            i += 1; if is_sym(toks, i, "(") { i = skip_pair(toks, i, "(", ")");
                if kw == "pub" { vis = vis.max(1); } } else if kw == "pub" { vis = 2; }
            continue; }
        if kw == "mod" || kw == "impl" { let (mut j, mut ty_name) = (i + 1, None::<String>);
            if kw == "impl" { if is_sym(toks, j, "<") { j = skip_pair(toks, j, "<", ">"); }
                while j < end && !is_sym(toks, j, "{") {
                    if let Some(w) = id_at(toks, j).filter(|w| *w != "for" && *w != "where") {
                        ty_name = Some(w.into()); }
                    j = if is_sym(toks, j, "<") { skip_pair(toks, j, "<", ">") } else { j + 1 }; }
            } else { j = skip_to_body_or_semi(toks, j, end); }
            if is_sym(toks, j, "{") { let be = skip_pair(toks, j, "{", "}"); if !(skip_tests && tf) {
                    collect_items_range(file_idx, toks, j + 1, be.saturating_sub(1), skip_tests,
                        ty_name.as_deref(), out,); }
                i = be; } else { i = (j + 1).min(end); }
            (tf, vis, rc, rp, al) = (false, 0, false, false, 0); continue; }
        if kw == "const" && !is_id(toks, i + 1, "fn") { if let Some(nm) = id_at(toks, i + 1) {
                let (mut j, mut sz) = (i + 2, 8usize); if is_sym(toks, j, ":") {
                    if let Some(tn) = id_at(toks, j + 1) { sz = prim_sz(tn).map_or(8, |x| x.0); } }
                while j < end && !matches!(tk(toks, j), Some(TK::Sym("=" | ";"))) {
                    j = if is_sym(toks, j, "[") { skip_pair(toks, j, "[", "]") } else { j + 1 }; }
                if is_sym(toks, j, "=") { let se = skip_to_body_or_semi(toks, j + 1, end);
                    if let Some(v) = eval_const(toks, j + 1, se, &out.consts) {
                        out.consts.insert(nm.into(), (v, sz));
                    } else { out.pending_consts.push((file_idx, nm.into(), sz, j + 1, se)); }
                    i = (se + 1).min(end); (tf, vis, rc, rp, al) = (false, 0, false, false, 0); continue; }
            } }
        if kw == "enum" || kw == "struct" { if let Some(nm) = id_at(toks, i + 1) {
                let j = skip_to_body_or_semi(toks, i + 2, end); if is_sym(toks, j, "{") {
                    let be = skip_pair(toks, j, "{", "}"); if !(skip_tests && tf) {
                        let (mut k, lim) = (j + 1, be.saturating_sub(1)); if kw == "enum" {
                            let mut spans = Vec::new();
                            while k < lim { if is_sym(toks, k, "(") { let pe = skip_pair(toks, k, "(", ")");
                                    if k + 1 < pe.saturating_sub(1) { spans.push((k + 1,
                                        pe.saturating_sub(1))); }
                                    k = pe; } else { k += 1; } }
                            out.enums.push(EnumRec { file_idx, name: nm.into(), spans }); } else {
                            let mut fields = Vec::new();
                            while k < lim { if is_sym(toks, k, "#") { k = skip_pair(toks, k + 1, "[", "]");
                                    continue; }
                                if is_sym(toks, k, ":") {
                                    let te = find_top_sym(toks, k + 1, lim, ",").unwrap_or(lim);
                                    if k + 1 < te {
                                        fields.push((id_at(toks, k.saturating_sub(1)).unwrap_or("").into(),
                                            k + 1,
                                            te,)); }
                                    k = te + 1; continue; }
                                k += 1; }
                            out.structs.push(StructRec {
                                file_idx, line: line_at(toks, i, 1), name: nm.into(), repr_c: rc,
                                    repr_packed: rp,
                                explicit_align: al, fields, }); } }
                    i = be; (tf, vis, rc, rp, al) = (false, 0, false, false, 0); continue; } } }
        let is_cfn = kw == "const" && is_id(toks, i + 1, "fn"); if kw == "fn" || is_cfn {
            let fp = i + usize::from(is_cfn); if let Some(short) = id_at(toks, fp + 1) {
                let j = skip_to_body_or_semi(toks, fp + 2, end); if is_sym(toks, j, "{") {
                    let be = skip_pair(toks, j, "{", "}"); if !(skip_tests && tf) {
                        let (bs, body_e) = (j + 1, be.saturating_sub(1)); let mut rec = FnRec {
                            file_idx, line: line_at(toks, fp, 1),
                            full_name: self_ty.map_or_else(|| short.into(), |st| format!("{st}::{short}")),
                            short_name: short.into(), self_ty: self_ty.map(str::to_string), vis,
                                is_const: is_cfn,
                            sig: (fp + 2, j), body: (bs, body_e), has_mut_self: false, has_mut_vec: false,
                            has_budget_param: false, clears_mut_param: false, mut_struct_params: Vec::new(),
                            ret_span: None, ret_bool: false, ret_vec_u8: false, ret_any_vec: false,
                            ret_box_arr: false, ret_ty_names: BTreeSet::new(),
                            is_min_len_helper: has_len_lt_cmp(toks, bs, body_e), top_allocs: Vec::new(),
                            loop_allocs: Vec::new(), };
                        parse_fn_sig(toks, (fp + 2, j), self_ty, &mut rec); out.fns.push(rec); }
                    i = be; (tf, vis, rc, rp, al) = (false, 0, false, false, 0); continue; } } }
        i = if is_sym(toks, i, "{") { skip_pair(toks, i, "{", "}") } else { i + 1 };
        if matches!(tk(toks, i.saturating_sub(1)), Some(TK::Sym(";" | "}"))) {
            (tf, vis, rc, rp, al) = (false, 0, false, false, 0); } } }
fn is_serial_bit_loop(toks: &[LT], s: usize, e: usize, bs: usize, be: usize) -> bool {
    let (hsl, bsl) = (sl(toks, s, e), sl(toks, bs, be));
    let hdr = hsl.windows(3).any(|w| matches!((&w[0].k, &w[1].k, &w[2].k),
    (TK::Int(0,_), TK::Sym(".."), TK::Int(8,_)) | (TK::Int(0,_), TK::Sym("..="), TK::Int(7,_))))
    || hsl.windows(3).any(|w| matches!((&w[0].k, &w[1].k, &w[2].k), (TK::Id(v), TK::Sym("<"),
        TK::Int(8,_)) if v.contains("bit") || v == "b"));
    hdr && (bsl.iter().any(|t| matches!(t.k, TK::Sym(">>" | "<<" | ">>=" | "<<=")))
        || bsl.windows(2).any(|w| matches!((&w[0].k, &w[1].k), (TK::Sym("|" | "^"), TK::Sym("="))))) }
pub(crate) fn is_pow2_or_const_denom(toks: &[LT], rhs: usize, consts: &ConstMap) -> bool {
    let p = rhs + usize::from(is_sym(toks, rhs, "("));
    match tk(toks, p) { Some(TK::Int(v, _)) => { *v > 0 && (*v == 1 || v.is_power_of_two()
                    || tk(toks, p + 1).is_none_or(|t| !matches!(t, TK::Sym("*" | "+" | "-")))) }
        Some(TK::Id(nm)) => consts.get(nm).is_some_and(|&(v, _)| v > 0 && v.is_power_of_two()), _ => false, }
}
fn extract_min_const(toks: &[LT], s: usize, e: usize, consts: &ConstMap) -> Option<usize> {
    if let Some(v) = eval_const(toks, s, e, consts) { return Some(v as usize); }
    for k in s..e {
        if is_id(toks, k, "min") && is_sym(toks, k.saturating_sub(1), ".") && is_sym(toks, k + 1, "(") {
            let pe = skip_pair(toks, k + 1, "(", ")");
            if let Some(v) = eval_const(toks, k + 2, pe.saturating_sub(1), consts) { return Some(v as usize);
                }
        } }
    None }
struct TypeCtx<'a> {
    consts: &'a ConstMap, layouts: &'a LayoutMap, enums: &'a BTreeMap<String, (usize, usize)>,
    fmeta: &'a BTreeMap<(String, String), FieldMeta>, aligned64: &'a BTreeSet<String>,
    state_tys: &'a BTreeSet<String>, fn_ret_box: &'a BTreeMap<String, (bool, Option<(usize, usize)>)>,
    vec_u8_fns: &'a BTreeSet<String>, min_len_helpers: &'a BTreeSet<String>, l2_half_bytes: usize, }
type ParamMeta = (BTreeMap<String, String>, BTreeMap<String, usize>, BTreeSet<String>, BTreeSet<String>);
fn collect_param_tys(toks: &[LT], s: usize, e: usize, self_ty: Option<&str>,
    ctx: &TypeCtx<'_>,) -> ParamMeta {
    let (mut m, mut alloc_b) = (BTreeMap::new(), BTreeMap::new());
    let (mut small_arr, mut mut_params) = (BTreeSet::new(), BTreeSet::new());
    if let Some(st) = self_ty { m.insert("self".into(), st.into()); }
    let i = if is_sym(toks, s, "<") { skip_pair(toks, s, "<", ">") } else { s };
    if i >= e || !is_sym(toks, i, "(") { return (m, alloc_b, small_arr, mut_params); }
    let pe = skip_pair(toks, i, "(", ")").min(e);
    for k in (i + 1)..pe.saturating_sub(1) { if !is_sym(toks, k, ":") { continue; }
        let Some(pn) = id_at(toks, k.saturating_sub(1)) else { continue; };
        let te = find_top_sym(toks, k + 1, pe.saturating_sub(1), ",").unwrap_or(pe.saturating_sub(1));
        if let Some(b) = fixed_arr_bytes(toks, k + 1, te, ctx.consts, ctx.layouts) {
            alloc_b.insert(pn.into(), b); }
        let (mut t, mut ts) = (k + 1, k + 1 + usize::from(is_sym(toks, k + 1, "&")));
        if is_sym(toks, k + 1, "&") && is_id(toks, ts, "mut") { mut_params.insert(pn.into()); ts += 1; }
        if let Some((_, _, len, _)) = parse_const_array_span(toks, ts, ctx.consts) { if len <= 256 {
                small_arr.insert(pn.into()); } }
        while t < pe && matches!(tk(toks, t), Some(TK::Sym("&" | "[" | "::")) | Some(TK::Id(_))) {
            if let Some(w) =
                id_at(toks, t).filter(|w| !matches!(*w, "mut" | "Vec" | "Box" | "Option") && starts_upper(w))
            { m.insert(pn.into(), w.into()); break; }
            t += 1; } }
    (m, alloc_b, small_arr, mut_params) }
fn is_const_range_tok(toks: &[LT], p: usize, consts: &ConstMap) -> bool {
    match tk(toks, p) {
        Some(TK::Int(_, _) | TK::Sym("(" | ")" | "+" | "-" | "*" | "/" | "<<" | ">>")) => true,
        Some(TK::Id(w)) => { w == "as" || consts.contains_key(w)
                || (p > 0 && is_id(toks, p - 1, "as") && prim_sz(w).is_some()) }
        _ => false, } }
pub(crate) fn const_for_trip_count(toks: &[LT], hs: usize, he: usize, consts: &ConstMap) -> Option<usize> {
    let (mut depth, mut in_pos) = (0usize, None);
    for k in hs..he { match tk(toks, k) { Some(TK::Sym("(" | "[" | "{")) => depth += 1,
            Some(TK::Sym(")" | "]" | "}")) => depth = depth.saturating_sub(1),
            Some(TK::Id(w)) if depth == 0 && w == "in" => { in_pos = Some(k); break; }
            _ => {} } }
    let (rs, re) = strip_lt_parens(toks, in_pos? + 1, he); let mut dot = None; depth = 0;
    for k in rs..re { match tk(toks, k) { Some(TK::Sym("(" | "[" | "{")) => depth += 1,
            Some(TK::Sym(")" | "]" | "}")) => depth = depth.saturating_sub(1),
            Some(TK::Sym(".." | "..=")) if depth == 0 => { if dot.is_some() { return None; }
                dot = Some(k); }
            _ => {} } }
    let d = dot?; if d <= rs || d + 1 >= re { return None; }
    if !(rs..d).all(|p| is_const_range_tok(toks, p, consts))
        || !(d + 1..re).all(|p| is_const_range_tok(toks, p, consts))
    { return None; }
    let (lo, hi) = (eval_const(toks, rs, d, consts)?, eval_const(toks, d + 1, re, consts)?);
    let trips = if is_sym(toks, d, "..=") { hi.checked_sub(lo)?.checked_add(1)? } else {
        hi.checked_sub(lo)? };
    usize::try_from(trips).ok().filter(|&n| n >= 1) }
fn skip_nested_loop(toks: &[LT], k: usize, be: usize) -> Option<usize> {
    if matches!(tk(toks, k), Some(TK::Id(w)) if matches!(w.as_str(), "for" | "while" | "loop")) {
        let hb = skip_to_lbrace(toks, k + 1, be);
        return Some(if hb < be { skip_pair(toks, hb, "{", "}") } else { be }); }
    None }
fn is_rec_var<'a>(toks: &'a [LT], p: usize, lo: usize, hi: usize) -> Option<&'a str> {
    let w = id_at(toks, p)?; if matches!(w,
        "let" | "mut" | "ref" | "as" | "if" | "else" | "match" | "in" | "true" | "false"
            | "return" | "break" | "continue" | "self" | "for" | "while" | "loop" | "pub" | "const"
    ) || starts_upper(w) || prim_sz(w).is_some()
    { return None; }
    if p > lo && is_sym(toks, p - 1, ".") { return None; }
    if p + 1 < hi && matches!(tk(toks, p + 1), Some(TK::Sym("(" | "::" | "["))) { return None; }
    Some(w) }
fn collect_lhs_vars(toks: &[LT], st: usize, eq: usize) -> Vec<String> {
    let is_let = is_id(toks, st, "let") || (is_id(toks, st, "if") && is_id(toks, st + 1, "let"));
    if !is_let && (st..eq).any(|p| is_sym(toks, p, ".") || is_sym(toks, p, "[")) { return Vec::new(); }
    let (mut out, mut p, mut depth) = (Vec::new(), st, 0usize);
    while p < eq { match tk(toks, p) { Some(TK::Sym("(" | "[" | "{")) => depth += 1,
            Some(TK::Sym(")" | "]" | "}")) => depth = depth.saturating_sub(1),
            Some(TK::Sym(":")) if is_let && depth == 0 => break, _ => {
                if let Some(w) = is_rec_var(toks, p, st, eq) { out.push(w.to_string()); } } }
        p += 1; }
    out }
fn scan_loop_recurrence(toks: &[LT], bs: usize, be: usize, var_tys: &BTreeMap<String, String>,
    var_alloc_bytes: &BTreeMap<String, usize>, trip_bound: Option<usize>, self_ty: Option<&str>,
    ctx: &TypeCtx<'_>, ) -> Option<(usize, String, String, bool)> {
    let mut deps = BTreeMap::<String, BTreeSet<String>>::new(); let mut k = bs;
    while k < be { if let Some(nk) = skip_nested_loop(toks, k, be) { k = nk; continue; }
        if is_sym(toks, k, "=") && !is_sym(toks, k.saturating_sub(1), "]") { let mut st = k;
            while st > bs && !matches!(tk(toks, st - 1), Some(TK::Sym(";" | "{" | "}" | "=>"))) { st -= 1; }
            let lhs_ids = collect_lhs_vars(toks, st, k); if !lhs_ids.is_empty() {
                let (mut r, mut depth) = (k + 1, 0usize);
                while r < be { match tk(toks, r) { Some(TK::Sym("(" | "[" | "{")) => {
                            if depth == 0 && is_sym(toks, r, "{") { break; }
                            depth += 1; }
                        Some(TK::Sym(")" | "]" | "}")) => { if depth == 0 { break; }
                            depth -= 1; }
                        Some(TK::Sym(";")) if depth == 0 => break,
                        Some(TK::Id(w)) if depth == 0 && w == "else" => break, _ => {} }
                    r += 1; }
                for l in &lhs_ids { let entry = deps.entry(l.clone()).or_default();
                    for p in (k + 1)..r { if let Some(w) = is_rec_var(toks, p, k + 1, r) {
                            entry.insert(w.to_string()); } } } } }
        k += 1; }
    let bounded_k = trip_bound.is_some_and(|n| (1..=16).contains(&n)); let mut i = bs;
    while i < be { if let Some(ni) = skip_nested_loop(toks, i, be) { i = ni; continue; }
        if !is_sym(toks, i, "[") { i += 1; continue; }
        let Some(arr) = id_at(toks, i.saturating_sub(1)) else { i += 1; continue; };
        let pe = skip_pair(toks, i, "[", "]"); let is_field = i >= 3 && is_sym(toks, i - 2, ".");
        let recv_ty = is_field.then(|| id_at(toks, i - 3)).flatten().and_then(|r| {
            var_tys.get(r).cloned().or_else(|| (r == "self").then(|| self_ty.map(str::to_string)).flatten())
        }); let is_64b = recv_ty.as_ref().is_some_and(|rt| {
            ctx.aligned64.contains(rt) || ctx.fmeta.get(&(rt.clone(), arr.into()))
                .and_then(|fm| fm.elem_struct.as_ref()).is_some_and(|es| ctx.aligned64.contains(es))
        }) || var_tys.get(arr).is_some_and(|vt| ctx.aligned64.contains(vt)); let arr_bytes = if is_field {
            recv_ty.as_ref().and_then(|rt| ctx.fmeta.get(&(rt.clone(), arr.into())))
                .map(|fm| fm.fixed_bytes).filter(|&b| b > 0) } else {
            var_alloc_bytes.get(arr).copied().filter(|&b| b > 0) };
        let l2_safe = bounded_k && arr_bytes.is_some_and(|b| b <= ctx.l2_half_bytes);
        let is_slice = ((i + 1)..pe).any(|p| matches!(tk(toks, p), Some(TK::Sym(".." | "..="))));
        let is_cmp = matches!(tk(toks, pe), Some(TK::Sym("==" | "!=" | "<" | "<=" | ">" | ">=")));
        let is_method = is_sym(toks, pe, ".") && is_sym(toks, pe + 2, "(")
            && !matches!(id_at(toks, pe + 1), Some("into" | "unwrap" | "copied" | "clone"));
        if is_64b || l2_safe || is_slice || is_cmp || is_method { i += 1; continue; }
        let mut st = i;
        while st > bs && !matches!(tk(toks, st - 1), Some(TK::Sym(";" | "{" | "}" | "=>"))) { st -= 1; }
        let Some(eq) = (st..i).find(|&p| is_sym(toks, p, "=")) else { i += 1; continue; };
        if is_sym(toks, eq.saturating_sub(1), "]") { i += 1; continue; }
        let in_branch_or_clos = ((eq + 1)..i).any(|p| {
            matches!(tk(toks, p), Some(TK::Id(w)) if w == "if" || w == "match") || is_sym(toks, p, "|") });
        if in_branch_or_clos { i += 1; continue; }
        let lhs_vars: BTreeSet<String> = collect_lhs_vars(toks, st, eq).into_iter().collect();
        if lhs_vars.is_empty() { i += 1; continue; }
        let (mut vis, mut work) = (BTreeSet::<String>::new(), Vec::<String>::new());
        let idx_end = pe.saturating_sub(1);
        for p in (i + 1)..idx_end { if let Some(w) = is_rec_var(toks, p, i + 1, idx_end) {
                if vis.insert(w.to_string()) { work.push(w.to_string()); } } }
        while let Some(v) = work.pop() { if let Some(ds) = deps.get(&v) { for d in ds {
                    if vis.insert(d.clone()) { work.push(d.clone()); } } } }
        if let Some(hit) = lhs_vars.iter().find(|lv| vis.contains(*lv)) {
            let is_deref = (st..eq).any(|q| is_sym(toks, q, "*"));
            let lhs_v = id_at(toks, eq.saturating_sub(1)).unwrap_or(hit.as_str());
            return Some((line_at(toks, i, 1), arr.into(), lhs_v.into(), is_deref)); }
        i += 1; }
    None }
fn check_serial_rans_loop(toks: &[LT], fn_s: usize, bs: usize, be: usize) -> Option<String> {
    let bsl = sl(toks, bs, be); let is_ad = bsl.iter().any(|t| matches!(&t.k,
        TK::Id(w) if w.contains("update") || w.contains("adapt") || w.contains("mix_cdf")))
    || (bsl.windows(2).any(|w| matches!((&w[0].k, &w[1].k), (TK::Id(n),
        TK::Sym("[")) if n.contains("cdf")||n.contains("freq")||n.contains("prob")))
      && bsl.iter().any(|t| matches!(t.k, TK::Sym("+="|"-=")))); if is_ad || bsl.windows(3).any(|w| {
            matches!((&w[0].k, &w[1].k, &w[2].k), (TK::Sym("["), TK::Int(1..=7, _), TK::Sym("]"))
                    | (TK::Int(0, _), TK::Sym(".."), TK::Int(4 | 8, _)) ) })
    { return None; }
    let has_s1 = sl(toks, fn_s, bs).windows(5).any(|w| matches!((&w[0].k,&w[1].k,&w[2].k,&w[3].k,&w[4].k),
    (TK::Id(n), TK::Sym("::"), TK::Sym("<"), TK::Int(1,_),
        TK::Sym(">")) if n.contains("shared_stream") || n.contains("rans")));
    let c1 = bsl.iter().any(|t| {
        matches!(&t.k, TK::Id(w) if w.contains("decode_one_model") || w.contains("rans_dec_step")
    || w.contains("decode_1lane")) }); if c1 && (has_s1 || bsl.windows(3)
                .any(|w| matches!((&w[0].k, &w[1].k, &w[2].k), (TK::Sym("["), TK::Int(0, _), TK::Sym("]")))))
    { let sv = bsl.windows(2).find_map(|w| match (&w[0].k, &w[1].k) {
            (TK::Id(m), TK::Id(v)) if m == "mut" => Some(v.clone()), _ => None,
        }).unwrap_or_else(|| "state".into()); return Some(sv); }
    let (mut idx_vars, mut mul_lhs, mut has_refill) =
        (BTreeSet::<String>::new(), BTreeSet::<String>::new(), false);
    for k in bs..be {
        if is_sym(toks, k, "<<") && matches!(tk(toks, k + 1), Some(TK::Int(8 | 16, _))) { has_refill = true; }
        if is_sym(toks, k, "[") { for p in (k + 1)..skip_pair(toks, k, "[", "]").saturating_sub(1) {
                if let Some(w) = id_at(toks, p) { idx_vars.insert(w.into()); } } }
        if is_id(toks, k, "let") && is_sym(toks, k + 2, "=") && is_sym(toks, k + 4, "&") {
            if let (Some(lhs), Some(rhs)) = (id_at(toks, k + 1), id_at(toks, k + 3)) {
                if idx_vars.contains(lhs) || bsl.iter().any(|t| matches!(&t.k, TK::Id(x) if x == lhs)) {
                    idx_vars.insert(rhs.into()); } } }
        if is_sym(toks, k, "=")
            && !matches!(tk(toks, k.saturating_sub(1)), Some(TK::Sym("]" | "=" | "!" | "<" | ">")))
        { if let Some(lhs) = id_at(toks, k.saturating_sub(1)) {
                let (mut p, mut hm, mut hs) = (k + 1, false, false);
                while p < be && !is_sym(toks, p, ";") {
                    if is_sym(toks, p, "*") || is_id(toks, p, "wrapping_mul") { hm = true; }
                    if is_sym(toks, p, ">>") { hs = true; }
                    p += 1; }
                if hm && hs { mul_lhs.insert(lhs.into()); } } } }
    if has_refill { mul_lhs.iter().find(|v| idx_vars.contains(*v)).cloned() } else { None } }
fn is_in_aligned64_lit(toks: &[LT], s: usize, pos: usize, aligned64: &BTreeSet<String>) -> bool {
    let (mut bk, mut d) = (pos, 0usize);
    while bk > s { bk -= 1;
        match tk(toks, bk) {
            Some(TK::Sym("]" | ")" | "}")) => d += 1, Some(TK::Sym("[" | "(")) => d = d.saturating_sub(1),
            Some(TK::Sym("{")) if d == 0 => {
                return id_at(toks, bk.saturating_sub(1)).is_some_and(|sn| aligned64.contains(sn)) }
            Some(TK::Sym("{")) => d -= 1, Some(TK::Sym(";")) if d == 0 => return false, _ => {} } }
    false }
fn in_return_stmt(toks: &[LT], s: usize, pos: usize) -> bool {
    let mut bk = pos;
    while bk > s { bk -= 1; if is_id(toks, bk, "return") { return true; }
        if matches!(tk(toks, bk), Some(TK::Sym(";" | "{" | "}"))) { return false; } }
    false }
fn arr_lit_bytes(toks: &[LT], pos: usize, ctx: &TypeCtx<'_>) -> Option<(usize, usize)> {
    let (es_s, sc, len, _) = parse_const_array_span(toks, pos, ctx.consts)?;
    let elem = ty_layout(toks, es_s, sc, ctx.consts, ctx.layouts)
        .or_else(|| val_layout(toks, es_s, ctx.consts, ctx.layouts)).map_or(4, |x| x.0);
    Some((elem.saturating_mul(len), elem)) }
fn push_ws(ws: &mut Vec<WorksetRec>, seen: &mut BTreeSet<usize>, f: &FnRec, line: usize, end_line: usize,
    loop_depth: usize, bytes: usize, elem_bytes: usize, desc: String, is_state: bool,) {
    if bytes >= 16_384 && seen.insert(line) { ws.push(WorksetRec {
            file_idx: f.file_idx, line, end_line: end_line.max(line), fn_name: f.full_name.clone(),
                loop_depth,
            bytes, elem_bytes, desc, is_state, }); } }
fn arr_ty_str(bytes: usize, elem_bytes: usize) -> String {
    let et = elem_ty_for_bytes(elem_bytes);
    let cnt = bytes.checked_div(elem_bytes.max(1)).unwrap_or(bytes); format!("[{et}; {cnt}]") }
fn scan_fn_body(fidx: usize, f: &mut FnRec, file: &str, src: &str, toks: &[LT], ctx: &TypeCtx<'_>,
    worksets: &mut Vec<WorksetRec>, calls: &mut Vec<CallRec>, findings: &mut Vec<PerfFinding>,) {
    let (s, e) = f.body;
    let is_self_state = f.self_ty.as_ref().is_some_and(|st| ctx.state_tys.contains(st));
    let is_state_fn = is_self_state || f.mut_struct_params.iter().any(|t| ctx.state_tys.contains(t));
    let (mut var_tys, mut var_alloc_bytes, small_arr_params, mut_params) =
        collect_param_tys(toks, f.sig.0, f.sig.1, f.self_ty.as_deref(), ctx);
    let (mut local_caps, mut unpacked) =
        (BTreeMap::<String, usize>::new(), BTreeMap::<String, (usize, usize, String)>::new());
    let (mut i, mut loop_depth, mut brace_flags, mut pf) = (s, 0usize, Vec::<u8>::new(), 0u8);
    let (mut cold_depth, mut hi_eff_depth, mut small_arr_depth) =
        (0usize, usize::from(f.has_budget_param), 0usize);
    let (mut seen_p4, mut seen_p5, mut seen_p1, mut seen_p7) =
        (BTreeSet::new(), BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let (mut has_min_sink, mut spec_calls, mut first_sink_line, mut last_sink_line) = (false, 0usize, f.line,
        f.line);
    let mut first_spec_callee: Option<String> = None;
    let (mut seen_samp, mut samp_end, mut byte_vars, mut idx_unpacked) =
        (false, s, BTreeSet::<String>::new(), BTreeSet::<String>::new());
    let (mut has_tbl_idx, mut f_ret, mut f_br) = (false, false, false);
    while i < e {
        let (line, eff_loop) = (line_at(toks, i, f.line), if hi_eff_depth > 0 { 0 } else { loop_depth });
        match tk(toks, i) {
            Some(TK::Id(w)) if matches!(w.as_str(), "static" | "const") => { i = skip_stmt(toks, i + 1, e)
                + 1; }
            Some(TK::Id(w)) if w == "let" => {
                let (se, p) = (skip_stmt(toks, i + 1, e), i + 1 + usize::from(is_id(toks, i + 1, "mut")));
                if let Some(vn) = id_at(toks, p) { let mut known_bytes = None;
                    if is_sym(toks, p + 1, ":") { let eq = find_top_sym(toks, p + 2, se, "=").unwrap_or(se);
                        known_bytes = fixed_arr_bytes(toks, p + 2, eq, ctx.consts, ctx.layouts);
                        let ts = skip_path_prefix(toks, p + 2, eq); if is_id(toks, ts, "Box") {
                            if let Some((b, esz)) = pointee_bytes(toks, ts, eq, ctx.consts, ctx.layouts,
                                ctx.enums)
                            {
                                push_ws(worksets, &mut seen_p1, f, line, line_at(toks, se, line), loop_depth,
                                    b, esz,
                                    format!("Box<{b}B>"), is_self_state,); } }
                        if let Some(tn) = id_at(toks, ts).filter(|t| starts_upper(t) && *t != "Vec"
                            && *t != "Box")
                        { var_tys.insert(vn.into(), tn.into()); } }
                    if let Some(eq) = find_top_sym(toks, p + 1, se, "=") { if known_bytes.is_none() {
                            known_bytes = arr_lit_bytes(toks, eq + 1, ctx).map(|x| x.0).or_else(|| {
                                if is_id(toks, eq + 1, "Box") && is_sym(toks, eq + 2, "::")
                                    && is_id(toks, eq + 3, "new") && is_sym(toks, eq + 4, "(")
                                { arr_lit_bytes(toks, eq + 5, ctx).map(|x| x.0) } else { None }
                            }).or_else(|| { let mut r = eq + 1 + usize::from(is_sym(toks, eq + 1, "&"));
                                if is_id(toks, r, "mut") { r += 1; }
                                if let Some(nm) = id_at(toks, r) { if is_sym(toks, r + 1, ";") {
                                        var_alloc_bytes.get(nm).copied()
                                    } else if is_sym(toks, r + 1, ".") && is_sym(toks, r + 3, ";") {
                                        let rt = var_tys.get(nm).cloned()
                                            .or_else(|| (nm == "self").then(|| f.self_ty.clone()).flatten())?;
                                        let fld = id_at(toks, r + 2)?;
                                        ctx.fmeta.get(&(rt,
                                            fld.into())).map(|fm| fm.fixed_bytes).filter(|&b| b > 0)
                                    } else { None } } else { None } }); }
                        if let Some(cap) = extract_min_const(toks, eq + 1, se, ctx.consts) {
                            local_caps.insert(vn.into(), cap); }
                        if let Some(tn) = id_at(toks, eq + 1)
                            .filter(|t| starts_upper(t) && matches!(tk(toks, eq + 2), Some(TK::Sym("::"
                                | "{"))))
                        {
                            if let Some(res) = if tn == "Self" { f.self_ty.clone() } else {
                                Some(tn.into()) } {
                                var_tys.insert(vn.into(), res); } }
                        if !f.is_const { if loop_depth == 0 {
                                if let Some((b, eb)) = arr_lit_bytes(toks, eq + 1, ctx) {
                                    if !is_in_aligned64_lit(toks, s, eq + 1, ctx.aligned64) {
                                        unpacked.insert(
                                            vn.into(), (b, line_at(toks, eq + 1, line), arr_ty_str(b, eb)),
                                        ); } } } else if (eq + 1..se)
                                .any(|q| is_sym(toks, q, "[") && id_at(toks, q.saturating_sub(1)).is_some())
                            { byte_vars.insert(vn.into()); } } }
                    if let Some(b) = known_bytes.filter(|&b| b > 0) { var_alloc_bytes.insert(vn.into(), b);
                    } else { var_alloc_bytes.remove(vn); }
                } else if !f.is_const && loop_depth == 0 && is_sym(toks, i + 1, "(") {
                    if let Some(eq) = find_top_sym(toks, i + 1, se, "=").filter(|&q| is_sym(toks, q + 1,
                        "(")) {
                        let (lpe, rpe) = (skip_pair(toks, i + 1, "(", ")"), skip_pair(toks, eq + 1, "(",
                            ")"));
                        let (mut lc, mut rc) = (i + 2, eq + 2);
                        while lc < lpe.saturating_sub(1) && rc < rpe.saturating_sub(1) {
                            let ln = find_top_sym(toks, lc, lpe.saturating_sub(1), ",")
                                .unwrap_or(lpe.saturating_sub(1));
                            let rn = find_top_sym(toks, rc, rpe.saturating_sub(1), ",")
                                .unwrap_or(rpe.saturating_sub(1)); if let (Some(vn), Some((b, eb))) = (
                                id_at(toks, lc + usize::from(is_id(toks, lc, "mut"))),
                                arr_lit_bytes(toks, rc, ctx),) {
                                if b > 0 { var_alloc_bytes.insert(vn.into(), b); }
                                if !is_in_aligned64_lit(toks, s, rc, ctx.aligned64) {
                                    unpacked.insert(vn.into(), (b, line_at(toks, rc, line), arr_ty_str(b,
                                        eb)));
                                } }
                            lc = ln + 1; rc = rn + 1; } } }
                i += 1; }
            Some(TK::Id(w)) if w == "if" => { let ib = skip_to_lbrace(toks, i + 1, e);
                let cond = sl(toks, i + 1, ib); if cond.windows(4).any(|x| {
                    matches!((&x[0].k,&x[1].k,&x[2].k,&x[3].k), (TK::Id(c), TK::Sym("("), TK::Sym(")"),
          TK::Sym("<"|"<=")) if c == "capacity") }) { pf |= 4; }
                if cond.iter().any(|t| matches!(&t.k, TK::Id(id) if id.contains("budget") || id == "effort"))
          || cond.windows(3).any(|x| matches!((&x[0].k,&x[1].k,&x[2].k),
          (TK::Id(p), TK::Sym(">="), TK::Int(2..,_)) | (TK::Id(p), TK::Sym(">"),
              TK::Int(1..,_)) if p.contains("passes"))) { pf |= 8; }
                if !f.is_const && f.ret_bool && seen_samp && loop_depth >= 1 && !f_br
                    && cond.iter().any(|t| matches!(t.k, TK::Sym("==" | "!="))) && cond.iter()
                        .any(|t| matches!(t.k, TK::Sym("[")) || matches!(&t.k,
                            TK::Id(v) if byte_vars.contains(v)))
                { f_br = true; let ic = if ib < e { skip_pair(toks, ib, "{", "}") } else { ib };
                    let el = line_at(toks, ic.saturating_sub(1), line).max(line);
                    let cstr = extract_if_cond(src_line(src, line)).unwrap_or("a == b");
                    let acc = sl(toks, ib + 1, ic.saturating_sub(1)).windows(2).find_map(|x| {
                        match (&x[0].k, &x[1].k) {
                            (TK::Id(a), TK::Sym("+=")) => Some(a.as_str()), _ => None, }
                    }).unwrap_or("hits");
                    let hint = fmt_replace_hint(src, line, el, &format!("{acc} += u32::from({cstr});"));
                    push_f(findings, (file, line, el, &f.full_name), PerfRule::Perf02, PerfSeverity::High, 0,
                        500_000, format!("{} (data-dependent byte-equality branch in sampling loop)",
                            f.full_name),
                        "branch on byte equality inside fixed-stride sampling loop stalls branch predictor"
                            .into(),
                        "Accumulate branchlessly via u32::from(a == b)".into(), hint,); }
                i += 1; }
            Some(TK::Id(w)) if matches!(w.as_str(), "for" | "while" | "loop") => {
                let hb = skip_to_lbrace(toks, i + 1, e);
                let b_close = if hb < e { skip_pair(toks, hb, "{", "}") } else { hb };
                let (bs, b_end, hsl) = (hb + 1, b_close.saturating_sub(1), sl(toks, i + 1, hb));
                let loop_end = line_at(toks, b_close.saturating_sub(1), line).max(line);
                if !f.is_const && (hsl.windows(3).any(|x| { matches!((&x[0].k, &x[1].k, &x[2].k),
                            (TK::Int(0, _), TK::Sym(".." | "..="), TK::Int(16..=256, _)) )
                    }) || hsl.iter().any(|t| matches!(&t.k, TK::Id(x) if x == "step_by")))
                { seen_samp = true; samp_end = samp_end.max(b_close); }
                if !f.is_const && loop_depth >= 1 && is_serial_bit_loop(toks, i + 1, hb, bs, b_end)
                    && seen_p4.insert(line)
                { let iv = id_at(toks, i + 1).unwrap_or("bit"); let hint = fmt_replace_hint(
                        src, line, loop_end,
                            &format!("for {iv} in 0..2 {{ /* 4-bit nibble 16-symbol CDF */ }}"),
                    );
                    push_f(findings, (file, line, loop_end, &f.full_name), PerfRule::Perf04,
                        PerfSeverity::High, 0,
                        loop_mult(loop_depth + 1).saturating_mul(180),
                        format!("{} (loop depth {} -> serial 8-bit loop)", f.full_name, loop_depth),
                        "8-step serial inner bit loop inside outer loop".into(),
                        "Replace with 4-bit nibble 16-symbol CDF (2 steps/byte) or LUT".into(), hint,); }
                if !f.is_const
                    && !sl(toks, bs, b_end).iter().any(|t| matches!(&t.k,
                        TK::Id(x) if x.contains("prefetch")))
                { let trip_bound = if w == "for" { const_for_trip_count(toks, i + 1, hb, ctx.consts)
                    } else { None }; if let Some((rline, arr, lhs_v, is_deref)) = scan_loop_recurrence(
                        toks, bs, b_end, &var_tys, &var_alloc_bytes, trip_bound, f.self_ty.as_deref(), ctx,
                    ) { if seen_p5.insert(rline) { let rep = if is_deref {
                                let sln = extract_iter_slice(hsl).unwrap_or("map");
                                format!("for i in 0..{sln}.len() {{ let old = usize::from({sln}[i]); \
                                    {sln}[i] = {arr}[old]; }}") } else {
                                let rsrc = clip_snippet(src_line(src, rline), 48);
                                format!("for _ in 0..8 {{ {rsrc} }} \
                                    // bound 1..=16 in <=L2/2 [T; N] ({lhs_v} <- {arr})")
                            }; let hint = fmt_replace_hint(src, line, loop_end, &rep);
                            push_f(findings, (file, line, loop_end, &f.full_name), PerfRule::Perf05,
                                PerfSeverity::High, 0, loop_mult(loop_depth + 1).saturating_mul(200), format!(
                                    "{} (loop depth {} -> recurrence on '{}')", f.full_name, loop_depth + 1,
                                        arr
                                ), format!("data-dependent index recurrence v = {arr}[expr(v)] pins MLP=1"),
                                "Bound for 0..K (K<=16) in <=L2/2 array, align(64) bucket, or prefetcht0"
                                    .into(),
                                hint,); } } }
                if !f.is_const { if let Some(st_var) = check_serial_rans_loop(toks, s, bs, b_end) {
                        if seen_p7.insert(line) { let rep = format!(
                                "let mut {st_var}: [u32; 4] = [RANS_L; 4]; // 4-lane interleaved rANS step"
                            ); let hint = fmt_replace_hint(src, line, loop_end, &rep);
                            push_f(findings, (file, line, loop_end, &f.full_name), PerfRule::Perf07,
                                PerfSeverity::High, 0, loop_mult(loop_depth + 1).saturating_mul(220),
                                format!("{} (loop depth {} -> K=1 serial rANS)", f.full_name, loop_depth + 1),
                                "K=1 scalar load -> mul -> state serial rANS loop over static LUT".into(),
                                "Interleave 4-way or 8-way lanes for ROB ILP".into(), hint,); } } }
                if w == "for" && loop_depth == 0
                    && (hsl.iter().any(|t| matches!(&t.k, TK::Id(v) if small_arr_params.contains(v)))
                        || hsl.windows(3).any(|x| { matches!((&x[0].k, &x[1].k, &x[2].k),
                                (TK::Int(0, _), TK::Sym(".." | "..="), TK::Int(1..=256, _)) ) }))
                { pf |= 16; }
                if !is_state_fn && w == "for" && hsl.iter().any(|t| {
                        matches!(&t.k, TK::Id(id) if id == "tiers" || id.contains("xform")
          || id.contains("passes")) })
                { pf |= 8; }
                pf |= if w == "while" { 2 } else { 1 }; i += 1; }
            Some(TK::Sym("{")) => { let fl = pf; pf = 0; brace_flags.push(fl);
                if (fl & 3) != 0 { loop_depth += 1; }
                if (fl & 4) != 0 { cold_depth += 1; }
                if (fl & 8) != 0 { hi_eff_depth += 1; }
                if (fl & 16) != 0 { small_arr_depth += 1; }
                i += 1; }
            Some(TK::Sym("}")) => { let fl = brace_flags.pop().unwrap_or(0);
                if (fl & 3) != 0 { loop_depth = loop_depth.saturating_sub(1); }
                if (fl & 4) != 0 { cold_depth = cold_depth.saturating_sub(1); }
                if (fl & 8) != 0 { hi_eff_depth = hi_eff_depth.saturating_sub(1); }
                if (fl & 16) != 0 { small_arr_depth = small_arr_depth.saturating_sub(1); }
                i += 1; }
            Some(TK::Sym("[")) => { if !f.is_const && loop_depth >= 1 {
                    let pe = skip_pair(toks, i, "[", "]");
                    if let Some(arr) = id_at(toks, i.saturating_sub(1)) { if (i + 1..pe.saturating_sub(1))
                            .any(|q| id_at(toks, q).is_some_and(|v| byte_vars.contains(v)))
                        { has_tbl_idx = true;
                            if unpacked.contains_key(arr) { idx_unpacked.insert(arr.into()); } } } }
                if let Some((b, esz)) = arr_lit_bytes(toks, i, ctx) {
                    push_ws(worksets, &mut seen_p1, f, line, stmt_end_line(toks, i, e, line), loop_depth, b,
                        esz,
                        format!("[{esz}B; {}]", b.checked_div(esz).unwrap_or(0)), is_self_state,); }
                i += 1; }
            Some(TK::Sym("/" | "%" | "/=" | "%=")) if !f.is_const && loop_depth >= 1 => { let prev_val =
                    matches!(tk(toks, i.saturating_sub(1)), Some(TK::Id(_) | TK::Int(_, _) | TK::Sym(")"
                        | "]")));
                let is_sh = is_sym(toks, i + 1, "(") && matches!(tk(toks, i + 2), Some(TK::Int(1, _)))
                    && is_sym(toks, i + 3, "<<");
                if prev_val && !is_sh && !is_pow2_or_const_denom(toks, i + 1, ctx.consts)
                    && seen_p4.insert(line) {
                    let (sev, pen) = if loop_depth == 1 && small_arr_depth >= 1 {
                        (PerfSeverity::Medium, 60u64) } else { (PerfSeverity::High, 120u64) };
                    let el = stmt_end_line(toks, i, e, line);
                    let (lhs, rhs) = extract_binop_operands(toks, i);
                    let is_mod = matches!(tk(toks, i), Some(TK::Sym("%" | "%="))); let rep = if is_mod {
                        format!("if {lhs} + 1 >= {rhs} {{ 0 }} else {{ {lhs} + 1 }} // or {lhs} & ({rhs} - \
                            1)")
                    } else { format!("(({lhs} as u64).wrapping_mul(recip_{rhs}) >> shift) as usize") };
                    let hint = fmt_replace_hint(src, line, el, &rep);
                    push_f(findings, (file, line, el, &f.full_name), PerfRule::Perf04, sev, 0,
                        loop_mult(loop_depth).saturating_mul(pen),
                        format!("{} (loop depth {} -> runtime div/mod)", f.full_name, loop_depth),
                        "runtime division/modulo by non-const non-pow2 denominator in loop".into(),
                        "Replace with reciprocal multiply-shift or pow2 mask".into(), hint,); }
                i += 1; }
            Some(TK::Id(w)) => {
                if mut_params.contains(w.as_str()) && is_sym(toks, i + 1, ".") && id_at(toks, i + 2)
                        .is_some_and(|m| matches!(m, "clear" | "fill" | "reset") || m.starts_with("reset_"))
                { f.clears_mut_param = true; }
                if !f.is_const && f.ret_bool && seen_samp && matches!(w.as_str(), "return" | "break")
                    && (loop_depth >= 1 || i >= samp_end) && !f_ret
                { f_ret = true; let el = stmt_end_line(toks, i, e, line);
                    let cond = extract_if_cond(src_line(src, line)).unwrap_or(w.as_str());
                    let rep = format!("fail_mask |= u32::from({cond}); // check fail_mask == 0 after loop");
                    let hint = fmt_replace_hint(src, line, el, &rep);
                    push_f(findings, (file, line, el, &f.full_name), PerfRule::Perf02, PerfSeverity::High, 0,
                        500_000, format!("{} (early {w} in/after fixed-stride sampling loop)", f.full_name),
                        format!("data-dependent early {w} inside/after fixed-stride sampling loop"),
                        "Remove early return/break; compute branchless predicate after sampling loop".into(),
                            hint,);
                }
                if let Some(&(is_gen, concrete)) = ctx.fn_ret_box.get(w.as_str()) {
                    let bopt = concrete.or_else(|| { if !is_gen { return None; }
                        if is_sym(toks, i + 1, "::") && is_sym(toks, i + 2, "<") {
                            let ae = skip_pair(toks, i + 2, "<", ">");
                            let cm = find_top_sym(toks, i + 3, ae.saturating_sub(1), ",")?;
                            let es = ty_layout(toks, i + 3, cm, ctx.consts, ctx.layouts)?.0;
                            Some((es.saturating_mul(
                                    eval_const(toks, cm + 1, ae.saturating_sub(1), ctx.consts)? as usize
                                ), es,)) } else if i >= s + 2 && is_sym(toks, i - 1, ":") {
                            f.self_ty.as_ref().zip(id_at(toks, i - 2))
                                .and_then(|(st, fld)| ctx.fmeta.get(&(st.clone(), fld.into())))
                                .filter(|fm| fm.pointee_bytes > 0)
                                .map(|fm| (fm.pointee_bytes, fm.elem_bytes.unwrap_or(4))) } else { None }
                    }); if let Some((b, esz)) = bopt {
                        push_ws(worksets, &mut seen_p1, f, line, stmt_end_line(toks, i, e, line), loop_depth,
                            b,
                            esz, format!("{w}()->Box<{b}B>"), is_self_state,); } }
                if w == "resize" && i > s && is_sym(toks, i - 1, ".") && is_sym(toks, i + 1, "(") {
                    let pe = skip_pair(toks, i + 1, "(", ")");
                    if let Some(cm) = find_top_sym(toks, i + 2, pe.saturating_sub(1), ",") {
                        let cap = extract_min_const(toks, i + 2, cm, ctx.consts)
                            .or_else(|| id_at(toks, i + 2).and_then(|v| local_caps.get(v).copied()));
                        let (mut eb, mut recv_state) =
                            (val_layout(toks, cm + 1, ctx.consts, ctx.layouts).map(|x| x.0), is_self_state);
                        if i >= s + 4 && is_sym(toks, i - 3, ".") {
                            if let (Some(r), Some(fld)) = (id_at(toks, i - 4), id_at(toks, i - 2)) {
                                if let Some(rt) = var_tys.get(r) { recv_state |= ctx.state_tys.contains(rt);
                                    if let Some(fm) = ctx.fmeta.get(&(rt.clone(), fld.into())) {
                                        eb = fm.elem_bytes.or(eb); } } } }
                        if let (Some(cap), Some(esz)) = (cap, eb) {
                            push_ws(worksets, &mut seen_p1, f, line, line_at(toks, pe.saturating_sub(1),
                                line),
                                loop_depth, esz.saturating_mul(cap), esz, format!("resize({cap} x {esz}B)"),
                                recv_state,); } } }
                let ci = if is_sym(toks, i + 1, "::") && is_sym(toks, i + 2, "<") {
                    skip_pair(toks, i + 2, "<", ">") } else { i + 1 }; if hi_eff_depth == 0 {
                    let is_min = (ctx.min_len_helpers.contains(w.as_str()) && is_sym(toks, i + 1, "("))
                        || (w == "len" && i > s && is_sym(toks, i - 1, ".") && is_sym(toks, i + 1, "(")
                            && is_sym(toks, i + 2, ")") && matches!(tk(toks, i + 3), Some(TK::Sym("<"
                                | "<=")))
                            && sl(toks, i + 4, (i + 11).min(e)).iter()
                                .any(|t| matches!(&t.k, TK::Id(x) if x == "len"))); if is_min {
                        if !has_min_sink { first_sink_line = line; }
                        last_sink_line = last_sink_line.max(line); has_min_sink = true; }
                    if !(i > s && is_sym(toks, i - 1, ".")) && is_sym(toks, ci, "(")
                        && ctx.vec_u8_fns.contains(w.as_str()) && !in_return_stmt(toks, s, i)
                    { if first_spec_callee.is_none() { first_spec_callee = Some(w.clone()); }
                        spec_calls += 1; } }
                let ak = if cold_depth > 0 { None
                } else if w == "vec" && is_sym(toks, i + 1, "!") && is_sym(toks, i + 2, "[") {
                    Some("vec![..]")
                } else if w == "Box" && is_sym(toks, i + 1, "::") && is_id(toks, i + 2, "new") {
                    Some("Box::new")
                } else if matches!(w.as_str(), "Vec" | "String") && is_sym(toks, i + 1, "::")
                    && is_id(toks, i + 2, "with_capacity")
                { Some(if w == "Vec" { "Vec::alloc" } else { "String::alloc" })
                } else if matches!(w.as_str(), "to_vec" | "clone") && i > s && is_sym(toks, i - 1, ".")
                    && is_sym(toks, i + 1, "(")
                { Some(if w == "to_vec" { ".to_vec()" } else { ".clone()" }) } else { None };
                if let Some(ak) = ak { if eff_loop >= 1 { let el = stmt_end_line(toks, i, e, line);
                        let hint = perf03_alloc_hint(src, line, el, ak, None);
                        push_f(findings, (file, line, el, &f.full_name), PerfRule::Perf03,
                            PerfSeverity::High, 0,
                            loop_mult(eff_loop).saturating_mul(250),
                            format!("{} (loop depth {}) -> {}", f.full_name, eff_loop, ak),
                            format!("heap allocation ({ak}) inside loop depth {eff_loop}"),
                            "Reuse caller-owned scratch state (&mut State / &mut Vec + .clear())".into(),
                                hint,);
                        if ak != ".clone()" { f.loop_allocs.push((line, ak.into())); }
                    } else if ak != ".clone()" { f.top_allocs.push((line, ak.into())); } }
                let is_call = !matches!(w.as_str(),
                    "if" | "else" | "while" | "for" | "match" | "loop" | "return" | "let" | "Some" | "Ok"
                        | "Err"
                ) && is_sym(toks, ci, "(");
                let is_fn_item = !is_call && i >= s + 2 && is_sym(toks, i - 1, "::")
                    && id_at(toks, i - 2).is_some_and(starts_upper)
                    && w.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
                    && !matches!(tk(toks, i + 1), Some(TK::Sym("::" | "!"))); if is_call || is_fn_item {
                    let is_m = is_call && i > s && is_sym(toks, i - 1, ".");
                    if is_m && matches!(w.as_str(), "get_or_insert_with" | "get_or_insert") && i >= s + 4
                        && is_sym(toks, i - 3, ".")
                    { i = skip_pair(toks, ci, "(", ")"); continue; }
                    let is_self = is_m && i >= s + 2 && is_id(toks, i - 2, "self");
                    let recv_ty = if is_m && !is_self { id_at(toks, i.saturating_sub(2)).and_then(|r| {
                            var_tys.get(r).cloned().or_else(|| {
                                (i >= s + 4 && is_sym(toks, i - 3, ".")).then(|| id_at(toks, i - 4)).flatten()
                                    .and_then(|b| var_tys.get(b))
                                    .and_then(|bt| ctx.fmeta.get(&(bt.clone(), r.into())))
                                    .and_then(|fm| fm.ty_name.clone()) }) }) } else { None };
                    let qual = (!is_m && i >= s + 2 && is_sym(toks, i - 1, "::"))
                        .then(|| id_at(toks, i - 2).map(str::to_string)).flatten(); calls.push(CallRec {
                        caller: fidx, file_idx: f.file_idx, qual, recv_ty, short: w.clone(), is_m, is_self,
                        loop_depth: eff_loop, }); }
                i += 1; }
            _ => i += 1, } }
    if idx_unpacked.len() >= 2 && has_tbl_idx {
        let mut arrs: Vec<(usize, &str, &str, usize)> = idx_unpacked.iter()
            .filter_map(|k| unpacked.get(k).map(|x| (x.1, k.as_str(), x.2.as_str(), x.0))).collect();
        arrs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
        let total: usize = arrs.iter().map(|x| x.3).sum(); let fl = arrs.first().map_or(f.line, |x| x.0);
        let el = arrs.last().map_or(fl, |x| x.0); if total >= 32 {
            let fields = arrs.iter().map(|(_, n, ty, _)| format!("{n}: {ty}")).collect::<Vec<_>>().join(", ");
            let rep = format!("#[repr(C, align(64))] struct AlignedLut {{ {fields} }}");
            let hint = fmt_replace_hint(src, fl, el, &rep);
            push_f(findings, (file, fl, el, &f.full_name), PerfRule::Perf02, PerfSeverity::High, total,
                500_000,
                format!("{} (unaligned multi-array byte classifier = {}B)", f.full_name, total), format!(
                    "{} unpacked local byte-indexed arrays ({total} B) split across stack lines",
                    idx_unpacked.len()
                ), "Pack byte-indexed arrays into a single #[repr(C, align(64))] 64 B struct".into(), hint,);
        } }
    if has_min_sink && spec_calls > 2 { let el = last_sink_line.max(first_sink_line);
        let callee = first_spec_callee.as_deref().unwrap_or("encode_cand");
        let rep = format!("{callee}_into(..., &mut arena.cand_buf); // pre-route <= 2 contenders");
        let hint = fmt_replace_hint(src, first_sink_line, el, &rep);
        push_f(findings, (file, first_sink_line, el, &f.full_name), PerfRule::Perf08, PerfSeverity::High, 0,
            (spec_calls as u64).saturating_mul(500),
            format!("{} ({spec_calls} speculative Vec<u8> calls into min-length sink)", f.full_name),
            format!("{spec_calls} Vec<u8>-returning calls compete into .len()< sink on default fast path"),
            "Pre-route via lightweight estimator and materialize <= 2 contenders on default path".into(),
                hint,);
    } }
fn eval_workset_finding(w: &WorksetRec, file: &str, src: &str, profile: &CpuProfile) -> Option<PerfFinding> {
    let (l1, l2) = (profile.l1d_bytes().max(1), profile.l2_bytes().max(1));
    if (w.is_state && w.bytes <= (l2 >> 1)) || w.bytes.saturating_mul(4) < l1.saturating_mul(3) {
        return None; }
    let (l1p, l2p) = (w.bytes.saturating_mul(100).checked_div(l1).unwrap_or(0),
        w.bytes.saturating_mul(100).checked_div(l2).unwrap_or(0),);
    let (sev, pen, fix) = if w.bytes > l2 { (PerfSeverity::High, 200 + (l2p as u64).saturating_mul(2),
            format!("Cap table to <= {} KiB (L2/2) or tile into L1-sized chunks", profile.l2_kib >> 1),)
    } else if w.bytes >= l1 { let f = if w.elem_bytes >= 8 && w.bytes <= l1.saturating_mul(2) {
            "Shrink element type (e.g. [u32; N]) to fit <= 50% L1D".into()
        } else { format!("Tile working set into <= {} KiB L1D chunks", profile.l1d_kib >> 1) };
        (PerfSeverity::High, 100 + l1p as u64, f) } else { (PerfSeverity::Medium, 60 + l1p as u64,
            format!("Keep table <= {} KiB (50% L1D) via narrower elements or tiling", profile.l1d_kib >> 1),)
    }; let lsrc = src_line(src, w.line); let buf = extract_buf_name(lsrc, &w.desc);
    let l2_half = profile.l2_bytes() >> 1;
    let rep = if lsrc.contains(".resize(") || lsrc.contains(".reserve(") || lsrc.contains("with_capacity") {
        format!("if {buf}.capacity() < need {{ {buf}.reserve(need.saturating_sub({buf}.len())); }} \
            // <= {l2_half} B (L2/2)")
    } else { let cap_b = if w.bytes > l2 { l2_half } else { l1 >> 1 };
        let ety = elem_ty_for_bytes(w.elem_bytes);
        let cnt = cap_b.checked_div(w.elem_bytes.max(1)).unwrap_or(1).max(1);
        format!("let mut {buf}: [{ety}; {cnt}] = [0; {cnt}]; // <= {cap_b} B (L2/2 = {l2_half} B)") };
    let end_line = w.end_line.max(w.line);
    let replace_hint = fmt_replace_hint(src, w.line, end_line, &rep); Some(PerfFinding {
        file: file.into(), line: w.line, end_line, fn_name: w.fn_name.clone(), rule: PerfRule::Perf01,
        severity: sev, cache_bytes: w.bytes, impact_score: loop_mult(w.loop_depth).saturating_mul(pen),
        compounding_path: format!("{} (working set {} = {}B)", w.fn_name, w.desc, w.bytes), detail: format!(
            "working set {} = {} B ({}% of {} KiB L1D, {}% of {} KiB L2)",
            w.desc, w.bytes, l1p, profile.l1d_kib, l2p, profile.l2_kib
        ), fix, replace_hint, }) }
fn warshall_or_row_x8(dst: &mut [u64; 8], src: &[u64; 8]) { for j in 0..8 { dst[j] |= src[j]; } }
#[inline]
fn bit_get(bits: &[u64], r: usize, c: usize, w: usize) -> bool {
    bits.get(r.saturating_mul(w).saturating_add(c >> 6)).is_some_and(|&v| ((v >> (c & 63)) & 1) != 0) }
#[inline]
fn bit_set(bits: &mut [u64], r: usize, c: usize, w: usize) {
    if let Some(s) = bits.get_mut(r.saturating_mul(w).saturating_add(c >> 6)) { *s |= 1u64 << (c & 63); } }
fn witness_path(src: usize, dst: usize, adj: &[Vec<(usize, usize)>], reach: &[u64], w: usize, fns: &[FnRec],
) -> String { let (mut cur, mut out, mut vis) = (src, Vec::new(), BTreeSet::new());
    if let Some(f) = fns.get(cur) { out.push(f.full_name.as_str()); }
    vis.insert(cur);
    while cur != dst { let Some(n) = adj.get(cur).and_then(|es| { es.iter().find(|&&(v, _)| v == dst)
                .or_else(|| es.iter().find(|&&(v, _)| !vis.contains(&v) && bit_get(reach, v, dst, w)))
                .map(|&(v, _)| v) }) else { break; }; vis.insert(n);
        if let Some(f) = fns.get(n) { out.push(f.full_name.as_str()); }
        cur = n; }
    out.join(" -> ") }
fn fn_ctor_populates_field(toks: &[LT], s: usize, e: usize, sname: &str, fld: &str) -> bool {
    let mut i = s;
    while i < e { if id_at(toks, i).is_some_and(|w| w == "Self" || w == sname) && is_sym(toks, i + 1, "{") {
            let be = skip_pair(toks, i + 1, "{", "}");
            for k in (i + 2)..be.saturating_sub(1) { if is_id(toks, k, fld) { if is_sym(toks, k + 1, ":") {
                        if !(is_id(toks, k + 2, "None")
                            || (is_id(toks, k + 2, "Option") && is_id(toks, k + 4, "None")))
                        { return true; }
                    } else if matches!(tk(toks, k + 1), Some(TK::Sym("," | "}"))) { return true; } } }
            i = be; continue; }
        i += 1; }
    false }
fn is_mut_borrow_field(gt: &[LT], dot_pos: usize) -> bool {
    let mut p = dot_pos;
    while p >= 2 && id_at(gt, p - 1).is_some() && is_sym(gt, p - 2, ".") { p -= 2; }
    p >= 3 && id_at(gt, p - 1).is_some() && is_id(gt, p - 2, "mut") && is_sym(gt, p - 3, "&") }
fn enclosing_call_name(gt: &[LT], start: usize, pos: usize) -> Option<&str> {
    let (mut bk, mut d) = (pos, 0usize);
    while bk > start { bk -= 1;
        match tk(gt, bk) {
            Some(TK::Sym(")" | "]" | "}")) => d += 1, Some(TK::Sym("[" | "{")) => d = d.saturating_sub(1),
            Some(TK::Sym("(")) if d == 0 => { let mut c = bk; if c >= 2 && is_sym(gt, c - 1, ">") {
                    let mut ad = 1usize; c -= 1;
                    while c > start && ad > 0 { c -= 1;
                        match tk(gt, c) { Some(TK::Sym(">")) => ad += 1, Some(TK::Sym("<")) => ad -= 1, _
                            => {} }
                    }
                    if c >= 1 && is_sym(gt, c - 1, "::") { c -= 1; } }
                return id_at(gt, c.saturating_sub(1)); }
            Some(TK::Sym("(")) => d -= 1, Some(TK::Sym(";")) if d == 0 => return None, _ => {} } }
    None }
fn struct_ownership_closure(all_toks: &[Vec<LT>], struct_recs: &[StructRec], struct_names: &BTreeSet<String>,
) -> BTreeSet<(String, String)> { let mut owns = BTreeSet::<(String, String)>::new();
    for sr in struct_recs { let Some(toks) = all_toks.get(sr.file_idx) else { continue; };
        for &(_, ts, te) in &sr.fields { for t in sl(toks, ts, te) { if let TK::Id(w) = &t.k {
                    if struct_names.contains(w) { owns.insert((sr.name.clone(), w.clone())); } } } } }
    for _ in 0..4 { let cur: Vec<(String, String)> = owns.iter().cloned().collect();
        for (a, b) in &cur { for (c, d) in &cur { if b == c { owns.insert((a.clone(), d.clone())); } } } }
    owns }
fn owned_buf_fields(roots: &[String], owns: &BTreeSet<(String, String)>,
    fmeta: &BTreeMap<(String, String), FieldMeta>,) -> BTreeSet<String> {
    let mut tys: BTreeSet<String> = roots.iter().cloned().collect();
    for r in roots { for (a, b) in owns { if a == r { tys.insert(b.clone()); } } }
    fmeta.iter().filter(|((sn, _), fm)| tys.contains(sn) && fm.is_buf).map(|((_, fl),
        _)| fl.clone()).collect()
}
fn scan_warshall_cones(files: &[(String, String)], all_toks: &[Vec<LT>], struct_recs: &[StructRec],
    fns: &[FnRec],
    fmeta: &BTreeMap<(String, String), FieldMeta>, state_tys: &BTreeSet<String>, owns: &BTreeSet<(String,
        String)>,
    adj: &[Vec<(usize, usize)>], reach: &[u64], ww: usize, findings: &mut Vec<PerfFinding>,) {
    let clearing_fns: BTreeSet<&str> =
        fns.iter().filter(|f| f.clears_mut_param).map(|f| f.short_name.as_str()).collect();
    for (eid, ef) in fns.iter().enumerate() { if ef.vis == 0 { continue; }
        let state_params: Vec<String> =
            ef.mut_struct_params.iter().filter(|t| state_tys.contains(*t)).cloned().collect();
        if state_params.is_empty() { continue; }
        let (efile, allow_ret_vec) =
            (fn_file(files, ef.file_idx), ef.ret_any_vec && !ef.has_mut_vec
                && !ef.short_name.contains("_into"));
        let s_bufs =
            if ef.self_ty.is_none() { owned_buf_fields(&state_params, owns, fmeta) } else { BTreeSet::new() };
        let (mut read_f, mut cleared_f, mut has_reset, mut flagged_bypass) =
            (BTreeSet::new(), BTreeSet::new(), false, false);
        for (cid, cf) in fns.iter().enumerate() {
            if cid != eid && !bit_get(reach, eid, cid, ww) { continue; }
            let (cfile, path) = (fn_file(files, cf.file_idx),
                if cid == eid { ef.full_name.clone() } else { witness_path(eid, cid, adj, reach, ww, fns) },);
            let csrc = fn_src(files, cf.file_idx);
            for (aline, ak) in cf.top_allocs.iter().chain(cf.loop_allocs.iter()) {
                if cid == eid && allow_ret_vec && ak == "Vec::alloc" { continue; }
                let via = (cid != eid).then_some(cf.short_name.as_str());
                let hint = perf03_alloc_hint(csrc, *aline, *aline, ak, via);
                push_f(findings, (cfile, *aline, *aline, &cf.full_name), PerfRule::Perf03,
                    PerfSeverity::High, 0,
                    1_000_000, format!("{path} (zero-alloc contract, alloc {ak})"), format!(
                        "reusable-state entrypoint '{}' reaches unguarded heap allocation ({ak}) in '{}'",
                        ef.full_name, cf.full_name
                    ), "Eliminate allocation or guard cold growth with explicit if *.capacity() < check"
                        .into(),
                    hint,); }
            let Some(gt) = all_toks.get(cf.file_idx) else { continue; };
            for k in cf.body.0..cf.body.1 { if !s_bufs.is_empty() && is_sym(gt, k, ".") {
                    if let Some(nm) = id_at(gt, k + 1) {
                        if (nm == "reset" || nm.starts_with("reset_")) && is_sym(gt, k + 2, "(") {
                            has_reset = true; }
                        if nm == "checked_sub" && is_sym(gt, k + 2, "(")
                            && sl(gt, k + 3, skip_pair(gt, k + 2, "(", ")")).iter()
                                .any(|t| matches!(&t.k, TK::Id(id) if id.contains("epoch")))
                        { has_reset = true; }
                        if s_bufs.contains(nm) { if is_sym(gt, k + 2, ".")
                                && matches!(id_at(gt, k + 3), Some("clear" | "fill" | "reset"))
                            { cleared_f.insert(nm.to_string()); } else if is_mut_borrow_field(gt, k) {
                                if enclosing_call_name(gt, cf.body.0, k).is_some_and(|cn| {
                                    clearing_fns.contains(cn) || cn.starts_with("fill_")
                                        || cn.starts_with("reset")
                                        || cn.starts_with("clear") || cn.ends_with("_into")
                                }) { cleared_f.insert(nm.to_string()); }
                            } else if is_sym(gt, k + 2, "[") || (is_sym(gt, k + 2, ".")
                                    && matches!(id_at(gt, k + 3), Some("get" | "iter" | "as_slice")))
                            { read_f.insert(nm.to_string()); } } } }
                if ef.vis == 2 && !flagged_bypass {
                    let is_tovec = is_sym(gt, k, ".") && is_id(gt, k + 1, "to_vec") && is_sym(gt, k + 2, "(");
                    let is_14 = is_id(gt, k, "Vec") && is_sym(gt, k + 1, "::") && is_id(gt, k + 2,
                        "with_capacity")
                        && is_sym(gt, k + 3, "(") && {
                            let s14 = sl(gt, k + 4, skip_pair(gt, k + 3, "(", ")"));
                            s14.iter().any(|t| matches!(t.k, TK::Int(14, _)))
                                && s14.iter().any(|t| matches!(&t.k, TK::Id(x) if x == "len")) };
                    if is_tovec || is_14 { flagged_bypass = true; let bl = line_at(gt, k, cf.line);
                        let el = stmt_end_line(gt, k, cf.body.1, bl); let lsrc = src_line(csrc, bl);
                        let recv = extract_ident_before(lsrc, ".to_vec(")
                            .or_else(|| extract_ident_before(lsrc, ".len()")).unwrap_or("raw");
                        let rep = if is_tovec {
                            format!("Bypass::Raw({recv}) // zero-copy slice borrow replacing {recv}.to_vec()")
                        } else {
                            format!("Bypass::Raw({recv}) // zero-copy replacing Vec::with_capacity(14 + ...)")
                        }; let hint = fmt_replace_hint(csrc, bl, el, &rep);
                        push_f(findings, (cfile, bl, el, &cf.full_name), PerfRule::Perf09,
                            PerfSeverity::High, 0, 900_000, format!("{path} (raw-slice bypass copy)"),
              "reusable-buffer entrypoint copies raw slice via .to_vec() or fresh 14 + len() allocation"
                  .into(),
              "Return zero-copy disposition enum on fast-path bypass with 0 copies".into(), hint,); } } } }
        if !s_bufs.is_empty() && !has_reset {
            let unguarded: Vec<&str> = read_f.difference(&cleared_f).map(String::as_str).collect();
            if !unguarded.is_empty() { let esrc = fn_src(files, ef.file_idx);
                let clears = unguarded.iter().map(|b| format!("state.{b}.clear();")).collect::<Vec<_>>()
                    .join(" ");
                let hint = fmt_replace_hint(esrc, ef.line, ef.line, &clears);
                push_f(findings, (efile, ef.line, ef.line, &ef.full_name), PerfRule::Perf03,
                    PerfSeverity::High, 0,
                    800_000, format!("{} (unguarded persistent state: {})", ef.full_name,
                        unguarded.join(",")),
                    format!("persistent buffers [{}] read without .reset*(), .clear()/.fill(), or \
                        checked_sub(*epoch*)", unguarded.join(", ")),
                    "Reset/clear persistent buffers or gate slot reads with checked_sub(epoch_base)".into(),
                        hint,);
            } } }
    let fn_reads_fld = |gid: usize, fld: &str| -> bool { fns.get(gid).and_then(|gf| {
                all_toks.get(gf.file_idx)
                    .map(|t| (gf.body.0..gf.body.1).any(|k| is_sym(t, k, ".") && is_id(t, k + 1, fld)))
            }).unwrap_or(false) };
    for sr in struct_recs { let shared_state = state_tys.contains(&sr.name);
        let ssrc = fn_src(files, sr.file_idx);
        for (fld, ts, _) in &sr.fields {
            let Some(fm) = fmeta.get(&(sr.name.clone(),
                fld.clone())).filter(|m| m.pointee_bytes >= 4096) else {
                continue; };
            let fline = all_toks.get(sr.file_idx).map_or(sr.line, |t| line_at(t, *ts, sr.line));
            for (cid, cf) in fns.iter().enumerate() {
                if cf.self_ty.as_deref() != Some(sr.name.as_str()) || !all_toks.get(cf.file_idx)
                        .is_some_and(|t| fn_ctor_populates_field(t, cf.body.0, cf.body.1, &sr.name, fld))
                { continue; }
                if shared_state && (0..fns.len()).any(|gid| gid != cid && fn_reads_fld(gid, fld)) { continue;
                    }
                for (eid, ef) in fns.iter().enumerate() { let is_factory = ef.ret_ty_names.iter()
                        .any(|r| r == &sr.name || owns.contains(&(r.clone(), sr.name.clone())));
                    if ef.vis < 2 || eid == cid || is_factory || !bit_get(reach, eid, cid, ww) { continue; }
                    if !(0..fns.len()).any(|gid| {
                        gid != cid && (gid == eid || bit_get(reach, eid, gid, ww)) && fn_reads_fld(gid, fld)
                    }) { let rep = format!(
                            "// remove unused {}::{fld} or wrap as {fld}: Option<...> (None in {})",
                            sr.name, cf.full_name );
                        let hint = fmt_replace_hint(ssrc, fline, fline, &rep);
                        push_f(findings, (fn_file(files, sr.file_idx), fline, fline, &cf.full_name),
                            PerfRule::Perf09, PerfSeverity::High, fm.pointee_bytes,
                            (fm.pointee_bytes as u64).saturating_add(50_000),
                            format!("{} (dead field {}::{fld} = {}B)", witness_path(eid, cid, adj, reach, ww,
                                fns),
                                sr.name, fm.pointee_bytes
                            ), format!("constructor '{}' populates {} B field '{}' never read in '{}' cone",
                                cf.full_name, fm.pointee_bytes, fld, ef.full_name
                            ), "Split constructor or make heavy table Option<T> (None when unused)".into(),
                                hint,);
                        break; } } } } } }
fn expr_ring_slots(toks: &[LT], s: usize, e: usize, consts: &ConstMap,
    local_masks: &BTreeMap<String, usize>, ) -> Option<usize> { let mut p = s;
    while p < e { if is_sym(toks, p, "&") && p + 1 < e { let te = if is_sym(toks, p + 1, "(") {
                skip_pair(toks, p + 1, "(", ")").min(e) } else { let mut q = p + 1;
                while q < e && !matches!(tk(toks, q), Some(TK::Sym(")" | "]" | "," | ";")))
                    && !is_id(toks, q, "as")
                { q += 1; }
                q }; if let Some(m) = eval_const(toks, p + 1, te, consts) { if m > 0 {
                    let w = (m as usize).saturating_add(1); if w.is_power_of_two() { return Some(w); } } } }
        p += 1; }
    if let Some(v) = id_at(toks, s) { if s + 1 == e || is_id(toks, s + 1, "as") {
            return local_masks.get(v).copied(); } }
    None }
fn resolve_heap_chain(toks: &[LT], br_pos: usize, var_tys: &BTreeMap<String, String>,
    var_ebs: &BTreeMap<String, usize>, self_ty: Option<&str>, fmeta: &BTreeMap<(String, String), FieldMeta>,
) -> Option<(String, String, usize)> { let mut parts = Vec::<&str>::new(); let mut cur = br_pos;
    loop { if cur == 0 { break; }
        let Some(id) = id_at(toks, cur - 1) else { break }; parts.push(id);
        if cur >= 2 && is_sym(toks, cur - 2, ".") { cur -= 2; } else { break; } }
    if parts.is_empty() { return None; }
    parts.reverse(); if parts.len() == 1 { let v = parts[0];
        if matches!(var_tys.get(v).map(String::as_str), Some("Vec" | "Box")) {
            return Some((v.to_string(), v.to_string(), var_ebs.get(v).copied().unwrap_or(4))); }
        return None; }
    let root = parts[0]; let mut cur_ty = if root == "self" { self_ty.map(str::to_string)? } else {
        var_tys.get(root)?.clone() };
    for &fld in &parts[1..parts.len() - 1] {
        cur_ty = fmeta.get(&(cur_ty, fld.to_string()))?.ty_name.clone()?; }
    let last_fld = parts[parts.len() - 1]; let fm = fmeta.get(&(cur_ty, last_fld.to_string()))?;
    if fm.fixed_bytes == 0 && matches!(fm.ty_name.as_deref(), Some("Vec" | "Box")) {
        let owner = parts[..parts.len() - 1].join(".");
        return Some((owner, last_fld.to_string(), fm.elem_bytes.unwrap_or(4))); }
    None }
fn scan_unmasked_heap_dp<F: Fn(usize) -> Option<(usize, String)>>(files: &[(String, String)],
    all_toks: &[Vec<LT>], fns: &[FnRec], consts: &ConstMap, layouts: &LayoutMap,
    fmeta: &BTreeMap<(String, String), FieldMeta>, profile: &CpuProfile, best_hot_chain: F,
    findings: &mut Vec<PerfFinding>, ) { let l1_half = (profile.l1d_bytes() >> 1).max(1);
    for (fid, f) in fns.iter().enumerate() { if f.is_const { continue; }
        let Some(toks) = all_toks.get(f.file_idx) else { continue }; let hot_chain = best_hot_chain(fid);
        let (mut var_tys, mut var_ebs, mut local_masks) =
            (BTreeMap::<String, String>::new(), BTreeMap::<String, usize>::new(), BTreeMap::<String,
                usize>::new());
        let (mut p, sig_e) = (f.sig.0, f.sig.1);
        while p < sig_e { let pe = find_top_sym(toks, p, sig_e, ",").unwrap_or(sig_e);
            if let Some(col) = find_top_sym(toks, p, pe, ":") {
                if let Some(vn) = id_at(toks, col.saturating_sub(1)) { let mut ts = col + 1;
                    while ts < pe && (is_sym(toks, ts, "&") || is_id(toks, ts, "mut")) { ts += 1; }
                    ts = skip_path_prefix(toks, ts, pe);
                    if let Some(tn) = id_at(toks, ts).filter(|w| starts_upper(w)) {
                        var_tys.insert(vn.to_string(), tn.to_string()); if matches!(tn, "Vec" | "Box") {
                            let (eb, _) = elem_meta(toks, col + 1, pe, consts, layouts);
                            var_ebs.insert(vn.to_string(), eb.unwrap_or(4)); } } } }
            p = pe + 1; }
        let (bs, be) = f.body; let mut k = bs;
        while k < be { if is_id(toks, k, "let") { let se = skip_stmt(toks, k, be);
                let vp = k + 1 + usize::from(is_id(toks, k + 1, "mut"));
                if let Some(vn) = id_at(toks, vp) { if let Some(eq) = find_top_sym(toks, vp + 1, se, "=") {
                        if let Some(w) = expr_ring_slots(toks, eq + 1, se, consts, &local_masks) {
                            local_masks.insert(vn.to_string(), w); }
                        if matches!(id_at(toks, eq + 1), Some("Vec" | "Box"))
                            || (is_id(toks, eq + 1, "vec") && is_sym(toks, eq + 2, "!"))
                        { let ty = if is_id(toks, eq + 1, "Box") { "Box" } else { "Vec" };
                            var_tys.insert(vn.to_string(), ty.to_string());
                            var_ebs.entry(vn.to_string()).or_insert(4); } } } }
            k += 1; }
        let (mut i, mut loop_depth, mut pf, mut bstack) = (bs, 0usize, false, Vec::<bool>::new());
        let mut seen_dp = BTreeSet::<usize>::new();
        while i < be { match tk(toks, i) {
                Some(TK::Id(w)) if matches!(w.as_str(), "for" | "while" | "loop") => { pf = true; i += 1; }
                Some(TK::Sym("{")) => { bstack.push(pf); if pf { loop_depth += 1; }
                    pf = false; i += 1; }
                Some(TK::Sym("}")) => {
                    if bstack.pop().unwrap_or(false) { loop_depth = loop_depth.saturating_sub(1); }
                    i += 1; }
                Some(TK::Id(w)) if w == "if" && (loop_depth >= 1 || hot_chain.is_some()) => {
                    let ib = skip_to_lbrace(toks, i + 1, be);
                    let ic = if ib < be { skip_pair(toks, ib, "{", "}") } else { ib };
                    let cond = sl(toks, i + 1, ib);
                    let has_ord = cond.iter().any(|t| matches!(t.k, TK::Sym("<" | "<=" | ">" | ">=")));
                    if has_ord && ib < be && ic > ib + 1 { let mut cond_hit = None;
                        for q in (i + 1)..ib { if is_sym(toks, q, "[") {
                                if let Some(ch) = resolve_heap_chain(
                                    toks, q, &var_tys, &var_ebs, f.self_ty.as_deref(), fmeta, ) {
                                    let qe = skip_pair(toks, q, "[", "]"); let mask = expr_ring_slots(
                                        toks, q + 1, qe.saturating_sub(1), consts, &local_masks, );
                                    cond_hit = Some((ch, mask)); break; } } }
                        if let Some(((owner, fld, eb), cond_mask)) = cond_hit {
                            let (mut wrote_owner, mut max_eb, mut all_masked) = (false, eb,
                                cond_mask.is_some());
                            let mut max_w = cond_mask.unwrap_or(0);
                            for q in (ib + 1)..ic.saturating_sub(1) { if is_sym(toks, q, "[") {
                                    let qe = skip_pair(toks, q, "[", "]"); if is_sym(toks, qe, "=") {
                                        if let Some((wo, _, web)) = resolve_heap_chain(
                                            toks, q, &var_tys, &var_ebs, f.self_ty.as_deref(), fmeta, ) {
                                            if wo == owner { wrote_owner = true; max_eb = max_eb.max(web);
                                                match expr_ring_slots(
                                                    toks, q + 1, qe.saturating_sub(1), consts, &local_masks,
                                                ) { Some(w) => max_w = max_w.max(w),
                                                    None => all_masked = false, } } } } } }
                            let fits_l1 = all_masked && max_w > 0 && max_w.saturating_mul(max_eb) <= l1_half;
                            let line = line_at(toks, i, f.line);
                            if wrote_owner && !fits_l1 && seen_dp.insert(line) {
                                let el = line_at(toks, ic.saturating_sub(1), line).max(line);
                                let est_b = if all_masked && max_w > 0 { max_w.saturating_mul(max_eb)
                                } else { profile.l1d_bytes().saturating_mul(2) };
                                let w_fit = 1usize << (l1_half.checked_div(max_eb.max(1)).unwrap_or(1)
                                    .max(1).ilog2());
                                let eff_d = hot_chain.as_ref().map_or(loop_depth, |&(d, _)| d
                                    + loop_depth).max(1);
                                let path = match &hot_chain {
                                    Some((_, ch)) => format!("{ch} (unmasked heap DP {owner}.{fld})"),
                                    None => format!(
                                        "{} (loop depth {loop_depth} -> heap DP {owner}.{fld})", f.full_name
                                    ), }; let fsrc = fn_src(files, f.file_idx);
                                let l1_half_kib = profile.l1d_kib >> 1; let rep = format!(
                                    "let slot = idx & {}; // <= {l1_half_kib} KiB L1D/2 ring", w_fit - 1 );
                                let hint = fmt_replace_hint(fsrc, line, el, &rep); push_f(findings,
                                    (fn_file(files, f.file_idx), line, el, &f.full_name), PerfRule::Perf01,
                                    PerfSeverity::High, est_b, loop_mult(eff_d).saturating_mul(400), path,
                                    format!(
                                        "unmasked loop-carried read-after-write on heap buffer \
                                            '{owner}.{fld}' \
                                         (elem {max_eb} B) exceeds {} KiB L1D/2", profile.l1d_kib >> 1 ),
                                    format!("Mask index with & {} (W={} ring <= {} KiB L1D/2)",
                                        w_fit.saturating_sub(1), w_fit, profile.l1d_kib >> 1 ), hint, ); } }
                    }
                    i += 1; }
                _ => i += 1, } } } }
pub(crate) fn collect_crate_items(files: &[(String, String)], exclude_cfg_test: bool)
    -> (Vec<Vec<LT>>, usize, CollectOut) {
    let lexed = crate::common::parallel_map_indexed(files, |_, (_, src)| {
        (src.lines().count(), lex_rust_lines(src))
    });
    let (mut all_toks, mut total_lines) = (Vec::with_capacity(files.len()), 0usize);
    for (lc, toks) in lexed { total_lines += lc; all_toks.push(toks); }
    let mut col = CollectOut {
        consts: BTreeMap::new(), pending_consts: Vec::new(), structs: Vec::new(), enums: Vec::new(),
        fns: Vec::new(), };
    for (fi, toks) in all_toks.iter().enumerate() {
        collect_items_range(fi, toks, 0, toks.len(), exclude_cfg_test, None, &mut col); }
    for _ in 0..2 { for &(fi, ref nm, sz, cs, ce) in &col.pending_consts {
            if let Some(v) = all_toks.get(fi).and_then(|t| eval_const(t, cs, ce, &col.consts)) {
                col.consts.insert(nm.clone(), (v, sz)); } } }
    (all_toks, total_lines, col) }
struct CallQuery<'a> {
    caller: usize, file_idx: usize, qual: Option<&'a str>, recv_ty: Option<&'a str>, short: &'a str,
    is_m: bool, is_self: bool, }
fn resolve_call_target(q: &CallQuery<'_>, fns: &[FnRec], by_short: &BTreeMap<&str, Vec<usize>>,
    method_cnt: &BTreeMap<&str, usize>) -> Option<usize> {
    let cands = by_short.get(q.short)?;
    let c_self = fns.get(q.caller).and_then(|x| x.self_ty.as_deref());
    let is_std_m = matches!(q.short, "len" | "is_empty" | "clear" | "push" | "pop" | "get" | "iter"
        | "resize" | "reserve" | "fill" | "clone" | "new" | "default" | "reset");
    let uniq_m = q.is_m && !q.is_self && q.recv_ty.is_none() && !is_std_m
        && method_cnt.get(q.short).copied() == Some(1);
    cands.iter().copied().find(|&fid| {
        let Some(tf) = fns.get(fid) else { return false; };
        fid != q.caller && (if q.is_self { tf.self_ty.as_deref() == c_self
        } else if let Some(qual) = q.qual { if qual == "Self" || starts_upper(qual) {
                tf.self_ty.as_deref() == Some(if qual == "Self" { c_self.unwrap_or(qual) } else { qual })
            } else { tf.self_ty.is_none() } } else if let Some(rt) = q.recv_ty {
            tf.self_ty.as_deref() == Some(if rt == "Self" { c_self.unwrap_or(rt) } else { rt })
        } else if uniq_m { tf.self_ty.is_some()
        } else { tf.file_idx == q.file_idx || tf.self_ty.is_none() })
    }) }
const PERF10_FIX: &str = "Fuse sequential O(N) slice scans into a single-pass online Mealy state machine \
(P_scan = 1) with online/Dirichlet cost updates to halve L1D/L2 bandwidth";
fn split_top_commas(toks: &[LT], s: usize, e: usize, angles: bool) -> Vec<(usize, usize)> {
    let (mut out, mut start, mut d, mut k) = (Vec::new(), s, 0usize, s);
    while k < e { if !angles && d == 0 && is_sym(toks, k, "::") && is_sym(toks, k + 1, "<") {
            k = skip_pair(toks, k + 1, "<", ">").min(e); continue; }
        match tk(toks, k) { Some(TK::Sym("(" | "[" | "{")) => d += 1,
            Some(TK::Sym("<")) if angles => d += 1,
            Some(TK::Sym(")" | "]" | "}")) => d = d.saturating_sub(1),
            Some(TK::Sym(">")) if angles => d = d.saturating_sub(1),
            Some(TK::Sym(">>")) if angles => d = d.saturating_sub(2), Some(TK::Sym(",")) if d == 0 => {
                if start < k { out.push((start, k)); }
                start = k + 1; }
            _ => {} }
        k += 1; }
    if start < e { out.push((start, e)); }
    out }
fn is_imm_slice_ty(toks: &[LT], ts: usize, te: usize) -> bool {
    if !is_sym(toks, ts, "&") || !is_sym(toks, ts + 1, "[") { return false; }
    let be = skip_pair(toks, ts + 1, "[", "]");
    be == te && be == ts + 4 && id_at(toks, ts + 2).is_some_and(|w| prim_sz(w).is_some()) }
fn extract_slice_params(toks: &[LT], sig: (usize, usize)) -> (bool, Vec<(usize, String)>) {
    let (mut i, e) = sig; if is_sym(toks, i, "<") { i = skip_pair(toks, i, "<", ">").min(e); }
    if i >= e || !is_sym(toks, i, "(") { return (false, Vec::new()); }
    let pe = skip_pair(toks, i, "(", ")").min(e);
    let parts = split_top_commas(toks, i + 1, pe.saturating_sub(1), true);
    let (mut has_self, mut arg_idx, mut out) = (false, 0usize, Vec::new());
    for (mut ps, p_end) in parts {
        while ps + 1 < p_end && is_sym(toks, ps, "#") && is_sym(toks, ps + 1, "[") {
            ps = skip_pair(toks, ps + 1, "[", "]").min(p_end); }
        let col = find_top_sym(toks, ps, p_end, ":"); let name_end = col.unwrap_or(p_end);
        if sl(toks, ps, name_end).iter().any(|t| matches!(&t.k, TK::Id(w) if w == "self")) {
            has_self = true; continue; }
        let cur = arg_idx; arg_idx += 1; let Some(c) = col else { continue; };
        let np = if is_id(toks, ps, "mut") { ps + 1 } else { ps }; if let Some(nm) = id_at(toks, np) {
            if is_imm_slice_ty(toks, c + 1, p_end) { out.push((cur, nm.to_string())); } } }
    (has_self, out) }
fn has_multi_pass_ok(lines: &[&str], fn_line: usize) -> bool {
    let mut ln = fn_line.saturating_sub(1);
    while ln >= 1 { let t = lines.get(ln - 1).map_or("", |s| s.trim());
        if t.is_empty() || t.starts_with("#[") { ln -= 1; continue; }
        if t.starts_with("//") { if t.contains("@multi_pass_ok") { return true; }
            ln -= 1; continue; }
        break; }
    false }
fn is_slice_len_call(toks: &[LT], p: usize, e: usize, sname: &str) -> bool {
    p + 4 < e && id_at(toks, p) == Some(sname) && is_sym(toks, p + 1, ".")
        && is_id(toks, p + 2, "len") && is_sym(toks, p + 3, "(") && is_sym(toks, p + 4, ")") }
fn expr_is_full_len(toks: &[LT], s: usize, e: usize, sname: &str, aliases: &BTreeSet<String>) -> bool {
    let (ps, pe) = strip_lt_parens(toks, s, e); let rest = if is_slice_len_call(toks, ps, pe, sname) {
        ps + 5 } else if id_at(toks, ps).is_some_and(|w| aliases.contains(w)) { ps + 1
    } else { return false; }; if rest >= pe { return true; }
    if is_sym(toks, rest, ".") && matches!(id_at(toks, rest + 1), Some("saturating_sub" | "wrapping_sub"))
        && is_sym(toks, rest + 2, "(")
    { return skip_pair(toks, rest + 2, "(", ")") >= pe; }
    matches!(tk(toks, rest), Some(TK::Sym("-" | "&")))
        && !sl(toks, rest, pe).iter().any(|t| matches!(&t.k, TK::Id(w) if w == "min")) }
fn collect_tuple_aliases(toks: &[LT], lhs: (usize, usize), rhs: (usize, usize), sname: &str,
    aliases: &mut BTreeSet<String>) { let lp = split_top_commas(toks, lhs.0, lhs.1, false);
    let rp = split_top_commas(toks, rhs.0, rhs.1, false);
    for ((ls, le), (rs, re)) in lp.into_iter().zip(rp) {
        let k = if is_id(toks, ls, "mut") { ls + 1 } else { ls }; if k < le {
            if let Some(v) = id_at(toks, k) {
                if expr_is_full_len(toks, rs, re, sname, aliases) { aliases.insert(v.to_string()); } } } } }
fn collect_len_aliases(toks: &[LT], bs: usize, be: usize, sname: &str) -> BTreeSet<String> {
    let (mut aliases, mut i) = (BTreeSet::new(), bs);
    while i < be { if !is_id(toks, i, "let") { i += 1; continue; }
        let se = skip_stmt(toks, i, be); if let Some(eq) = find_top_sym(toks, i + 1, se, "=") {
            if is_sym(toks, i + 1, "(") && is_sym(toks, eq + 1, "(") {
                let le = skip_pair(toks, i + 1, "(", ")").min(eq);
                let re = skip_pair(toks, eq + 1, "(", ")").min(se);
                collect_tuple_aliases(toks, (i + 2, le.saturating_sub(1)),
                    (eq + 2, re.saturating_sub(1)), sname, &mut aliases); } else {
                let k = if is_id(toks, i + 1, "mut") { i + 2 } else { i + 1 };
                if let Some(v) = id_at(toks, k) {
                    if expr_is_full_len(toks, eq + 1, se, sname, &aliases) { aliases.insert(v.to_string()); }
                } } }
        i = se + 1; }
    aliases }
fn has_bounded_modifier(toks: &[LT], hs: usize, hb: usize, consts: &ConstMap) -> bool {
    for k in hs..hb { if !is_sym(toks, k, ".") { continue; }
        if matches!(id_at(toks, k + 1), Some("step_by" | "take")) && is_sym(toks, k + 2, "(") { return true; }
        if is_id(toks, k + 1, "min") && is_sym(toks, k + 2, "(") {
            let pe = skip_pair(toks, k + 2, "(", ")").min(hb);
            if eval_const(toks, k + 3, pe.saturating_sub(1), consts).is_some() { return true; } } }
    false }
fn span_refs_full_len(toks: &[LT], s: usize, e: usize, sname: &str, aliases: &BTreeSet<String>) -> bool {
    let mut k = s;
    while k < e { if is_sym(toks, k, "[") { k = skip_pair(toks, k, "[", "]").min(e); continue; }
        if is_slice_len_call(toks, k, e, sname) {
            return !(is_sym(toks, k + 5, ".") && is_id(toks, k + 6, "min")); }
        if (k == s || !is_sym(toks, k - 1, ".")) && id_at(toks, k).is_some_and(|w| aliases.contains(w)) {
            return !(is_sym(toks, k + 1, ".") && is_id(toks, k + 2, "min")); }
        k += 1; }
    false }
fn range_upper_refs_slice(toks: &[LT], es: usize, ee: usize, sname: &str,
    aliases: &BTreeSet<String>) -> bool {
    let (mut k, mut depth) = (es, 0usize);
    while k < ee { match tk(toks, k) {
            Some(TK::Sym("[")) => { k = skip_pair(toks, k, "[", "]").min(ee); continue; }
            Some(TK::Sym("(")) => depth += 1, Some(TK::Sym(")")) => depth = depth.saturating_sub(1),
            Some(TK::Sym(".." | "..=")) if depth <= 1 => { let mut ub = k + 1;
                while ub < ee && !matches!(tk(toks, ub), Some(TK::Sym(")" | "{" | ";"))) {
                    ub = match tk(toks, ub) { Some(TK::Sym("(")) => skip_pair(toks, ub, "(", ")").min(ee),
                        Some(TK::Sym("[")) => skip_pair(toks, ub, "[", "]").min(ee), _ => ub + 1, }; }
                if span_refs_full_len(toks, k + 1, ub, sname, aliases) { return true; } }
            _ => {} }
        k += 1; }
    false }
fn for_full_scan(toks: &[LT], hs: usize, hb: usize, sname: &str, aliases: &BTreeSet<String>,
    consts: &ConstMap) -> bool {
    if const_for_trip_count(toks, hs, hb, consts).is_some() || has_bounded_modifier(toks, hs, hb, consts) {
        return false; }
    let Some(in_pos) = (hs..hb).find(|&k| is_id(toks, k, "in")) else { return false; };
    let (es, ee) = (in_pos + 1, hb);
    if range_upper_refs_slice(toks, es, ee, sname, aliases) { return true; }
    let mut p = es;
    while p < ee && (is_sym(toks, p, "&") || is_sym(toks, p, "(") || is_id(toks, p, "mut")) { p += 1; }
    if id_at(toks, p) != Some(sname) { return false; }
    let nxt = p + 1; if nxt >= ee || is_sym(toks, nxt, ")") { return true; }
    if is_sym(toks, nxt, ".") && matches!(id_at(toks, nxt + 1), Some("iter" | "chunks" | "chunks_exact"
        | "rchunks" | "rchunks_exact" | "windows" | "as_ref" | "as_slice")) { return true; }
    if is_sym(toks, nxt, "[") { let be = skip_pair(toks, nxt, "[", "]").min(ee);
        let (is_, ie) = (nxt + 1, be.saturating_sub(1));
        if is_ + 1 == ie && is_sym(toks, is_, "..") { return true; }
        if let Some(dot) = (is_..ie).find(|&k| is_sym(toks, k, "..") || is_sym(toks, k, "..=")) {
            return span_refs_full_len(toks, dot + 1, ie, sname, aliases); } }
    false }
fn while_full_scan_cursor(toks: &[LT], hs: usize, hb: usize, sname: &str, aliases: &BTreeSet<String>,
    consts: &ConstMap) -> Option<String> {
    if is_id(toks, hs, "let") || has_bounded_modifier(toks, hs, hb, consts) { return None; }
    if let Some(amp) = (hs..hb).find(|&k| is_sym(toks, k, "&&")) {
        let stop = sl(toks, amp + 1, hb).iter().any(|t| match &t.k { TK::Sym("[" | "==" | "!=") => true,
            TK::Id(w) => w.starts_with("is_"), _ => false, }); if stop { return None; } }
    let (mut k, mut lhs_s) = (hs, hs);
    while k < hb { match tk(toks, k) {
            Some(TK::Sym("(")) => { k = skip_pair(toks, k, "(", ")").min(hb); continue; }
            Some(TK::Sym("[")) => { k = skip_pair(toks, k, "[", "]").min(hb); continue; }
            Some(TK::Sym("&&" | "||")) => { lhs_s = k + 1; }
            Some(TK::Sym("<" | "<=")) => {
                let rhs_e = ((k + 1)..hb).find(|&p| matches!(tk(toks, p), Some(TK::Sym("&&" | "||"))))
                    .unwrap_or(hb);
                let has_deref = sl(toks, lhs_s, k).iter().any(|t| matches!(t.k, TK::Sym("*")));
                if !has_deref && span_refs_full_len(toks, k + 1, rhs_e, sname, aliases) { let mut p = lhs_s;
                    while p < k && is_sym(toks, p, "(") { p += 1; }
                    if let Some(cur) = id_at(toks, p) { if cur != sname { return Some(cur.to_string()); } }
                } }
            _ => {} }
        k += 1; }
    None }
fn loop_full_scan_cursor(toks: &[LT], kw: usize, hb: usize, sname: &str, aliases: &BTreeSet<String>,
    consts: &ConstMap) -> Option<Option<String>> { if is_id(toks, kw, "for") {
        for_full_scan(toks, kw + 1, hb, sname, aliases, consts).then_some(None)
    } else if is_id(toks, kw, "while") {
        while_full_scan_cursor(toks, kw + 1, hb, sname, aliases, consts).map(Some) } else { None } }
fn skip_branch_chain(toks: &[LT], i: usize, be: usize) -> usize {
    if i >= be { return be; }
    let hb = skip_until_top_sym(toks, i.saturating_add(1), be, "{", false);
    let mut cur = if hb < be { skip_pair(toks, hb, "{", "}").min(be) } else { be };
    while cur < be && is_id(toks, cur, "else") {
        let ehb = skip_until_top_sym(toks, cur.saturating_add(1), be, "{", false);
        cur = if ehb < be { skip_pair(toks, ehb, "{", "}").min(be) } else { be }; }
    cur }
fn skip_nested_item_or_closure(toks: &[LT], i: usize, be: usize) -> Option<usize> {
    if matches!(id_at(toks, i), Some("fn" | "impl" | "struct" | "enum" | "trait" | "mod")) {
        let j = skip_to_body_or_semi(toks, i + 1, be);
        return Some(if is_sym(toks, j, "{") { skip_pair(toks, j, "{", "}").min(be) } else { (j
            + 1).min(be) });
    }
    if is_sym(toks, i, "||") { return Some(if is_sym(toks, i + 1, "{") {
            skip_pair(toks, i + 1, "{", "}").min(be)
        } else { skip_until_top_sym(toks, i + 1, be, ")", true) }); }
    if is_sym(toks, i, "|") { let lim = (i + 24).min(be);
        if let Some(cl) = ((i + 1)..lim).find(|&p| is_sym(toks, p, "|") || is_sym(toks, p, ";")
            || is_sym(toks, p, "{")).filter(|&p| is_sym(toks, p, "|"))
        { let mut j = cl + 1;
            if is_sym(toks, j, "->") { j = skip_until_top_sym(toks, j + 1, be, "{", false); }
            if is_sym(toks, j, "{") { return Some(skip_pair(toks, j, "{", "}").min(be)); } } }
    None }
fn fn_direct_scan_count(toks: &[LT], bs: usize, be: usize, sname: &str, consts: &ConstMap) -> (usize, usize) {
    let aliases = collect_len_aliases(toks, bs, be, sname);
    let (mut count, mut last_line, mut active_cur, mut i) = (0usize, 0usize, None::<String>, bs);
    while i < be {
        if matches!(id_at(toks, i), Some("if" | "match")) { i = skip_branch_chain(toks, i, be); continue; }
        if let Some(nxt) = skip_nested_item_or_closure(toks, i, be) { i = nxt; continue; }
        if matches!(id_at(toks, i), Some("for" | "while" | "loop")) {
            let hb = skip_until_top_sym(toks, i + 1, be, "{", false);
            let body_e = if hb < be { skip_pair(toks, hb, "{", "}").min(be) } else { be };
            if let Some(cur_opt) = loop_full_scan_cursor(toks, i, hb, sname, &aliases, consts) {
                let same = cur_opt.as_deref().is_some_and(|c| active_cur.as_deref() == Some(c));
                if !same { count += 1; last_line = line_at(toks, i, last_line); }
                active_cur = cur_opt; }
            i = body_e; continue; }
        if let Some(ref cur) = active_cur {
            if id_at(toks, i) == Some(cur.as_str()) && is_sym(toks, i + 1, "=") { active_cur = None; } }
        i += 1; }
    (count, last_line) }
fn arg_is_slice_param(toks: &[LT], s: usize, e: usize, sname: &str) -> bool {
    let (mut p, pe) = strip_lt_parens(toks, s, e); if is_sym(toks, p, "&") { p += 1; }
    if id_at(toks, p) != Some(sname) { return false; }
    let nxt = p + 1; if nxt >= pe { return true; }
    if is_sym(toks, nxt, ".") && matches!(id_at(toks, nxt + 1), Some("as_slice" | "as_ref"))
        && is_sym(toks, nxt + 2, "(") && is_sym(toks, nxt + 3, ")") && nxt + 4 == pe { return true; }
    is_sym(toks, nxt, "[") && is_sym(toks, nxt + 1, "..") && is_sym(toks, nxt + 2, "]") && nxt + 3 == pe }
fn call_lparen(toks: &[LT], i: usize, e: usize) -> Option<usize> {
    let mut ci = i + 1; if ci + 1 < e && is_sym(toks, ci, "::") && is_sym(toks, ci + 1, "<") {
        ci = skip_pair(toks, ci + 1, "<", ">"); }
    (ci < e && is_sym(toks, ci, "(")).then_some(ci) }
fn is_checksum_callee(short: &str) -> bool {
    short.starts_with("crc") || short.starts_with("checksum")
        || short.ends_with("_crc") || short.ends_with("_crc32") || short.ends_with("_checksum") }
fn collect_top_callee_scans(toks: &[LT], fidx: usize, f: &FnRec, sname: &str, fns: &[FnRec],
    by_short: &BTreeMap<&str, Vec<usize>>, method_cnt: &BTreeMap<&str, usize>, has_self: &[bool],
    scan_mask: &[u64]) -> (Vec<(usize, usize)>, usize) {
    let (bs, be) = f.body;
    let (mut seen, mut out, mut last_line, mut i) = (BTreeSet::new(), Vec::new(), 0usize, bs);
    while i < be {
        if matches!(id_at(toks, i), Some("if" | "match")) { i = skip_branch_chain(toks, i, be); continue; }
        if let Some(nxt) = skip_nested_item_or_closure(toks, i, be) { i = nxt; continue; }
        if matches!(id_at(toks, i), Some("for" | "while" | "loop")) {
            let hb = skip_until_top_sym(toks, i + 1, be, "{", false);
            i = if hb < be { skip_pair(toks, hb, "{", "}").min(be) } else { be }; continue; }
        let Some(short) = id_at(toks, i) else { i += 1; continue; };
        if matches!(short, "return" | "let" | "Some" | "Ok" | "Err" | "as") || is_checksum_callee(short) {
            i += 1; continue; }
        let Some(ci) = call_lparen(toks, i, be) else { i += 1; continue; };
        let is_m = i > bs && is_sym(toks, i - 1, ".");
        let is_self = is_m && i >= bs + 2 && is_id(toks, i - 2, "self");
        let qual = (!is_m && i >= bs + 2 && is_sym(toks, i - 1, "::")).then(|| id_at(toks, i - 2)).flatten();
        let q = CallQuery { caller: fidx, file_idx: f.file_idx, qual, recv_ty: None, short, is_m, is_self };
        if let Some(tid) = resolve_call_target(&q, fns, by_short, method_cnt) {
            let t_self = has_self.get(tid).copied().unwrap_or(false);
            let mask = scan_mask.get(tid).copied().unwrap_or(0);
            let valid_kind = if is_m { t_self } else { qual.is_some() || !t_self };
            if mask != 0 && valid_kind { let pe = skip_pair(toks, ci, "(", ")").min(be);
                let offset = usize::from(!is_m && t_self);
                let args = split_top_commas(toks, ci + 1, pe.saturating_sub(1), false);
                let hit = args.iter().enumerate().any(|(ai, &(as_, ae))| {
                    let bit = ai.wrapping_sub(offset) & 63;
                    ai >= offset && (ai - offset) < 64 && ((mask >> bit) & 1) == 1
                        && arg_is_slice_param(toks, as_, ae, sname) }); if hit && seen.insert(tid) {
                    let ln = line_at(toks, i, f.line); last_line = last_line.max(ln); out.push((tid, ln)); }
            } }
        i += 1; }
    (out, last_line) }
fn scan_multi_pass_slices(files: &[(String, String)], all_toks: &[Vec<LT>], fns: &[FnRec],
    consts: &ConstMap, by_short: &BTreeMap<&str, Vec<usize>>, method_cnt: &BTreeMap<&str, usize>,
    findings: &mut Vec<PerfFinding>) {
    let nf = fns.len();
    let (mut has_self, mut sparams, mut scan_mask) = (vec![false; nf], vec![Vec::new(); nf], vec![0u64; nf]);
    let mut direct_cnts: Vec<Vec<(usize, usize)>> = vec![Vec::new(); nf];
    for (fid, f) in fns.iter().enumerate() { let Some(toks) = all_toks.get(f.file_idx) else { continue; };
        let (hs, ps) = extract_slice_params(toks, f.sig);
        if let Some(slot) = has_self.get_mut(fid) { *slot = hs; }
        let (mut mask, mut cnts) = (0u64, Vec::with_capacity(ps.len()));
        for &(pidx, ref sname) in &ps {
            let (cnt, last_ln) = fn_direct_scan_count(toks, f.body.0, f.body.1, sname, consts);
            if cnt >= 1 && pidx < 64 { mask |= 1u64 << pidx; }
            cnts.push((cnt, last_ln)); }
        if let Some(slot) = scan_mask.get_mut(fid) { *slot = mask; }
        if let Some(slot) = sparams.get_mut(fid) { *slot = ps; }
        if let Some(slot) = direct_cnts.get_mut(fid) { *slot = cnts; } }
    let file_lines: Vec<Vec<&str>> = files.iter().map(|(_, s)| s.lines().collect()).collect();
    for (fid, f) in fns.iter().enumerate() { let ps = sparams.get(fid).map_or(&[][..], Vec::as_slice);
        if ps.is_empty() { continue; }
        let flines = file_lines.get(f.file_idx).map_or(&[][..], Vec::as_slice);
        if has_multi_pass_ok(flines, f.line) { continue; }
        let Some(toks) = all_toks.get(f.file_idx) else { continue; };
        let (file, fsrc) = (fn_file(files, f.file_idx), fn_src(files, f.file_idx));
        for (si, (_, sname)) in ps.iter().enumerate() {
            let (direct_loops, d_ln) = direct_cnts.get(fid).and_then(|v| v.get(si)).copied().unwrap_or((0,
                0));
            let (callees, c_ln) = collect_top_callee_scans(toks, fid, f, sname, fns, by_short, method_cnt,
                &has_self, &scan_mask); if callees.len() < 2 && direct_loops < 3 { continue; }
            let p_scan = if callees.len() >= 2 { callees.len().saturating_add(direct_loops) } else {
                direct_loops };
            let sev = if p_scan >= 3 { PerfSeverity::High } else { PerfSeverity::Medium };
            let score = 15_000u64.saturating_mul(p_scan as u64); let eln = d_ln.max(c_ln).max(f.line);
            let summary = if callees.len() >= 2 {
                callees.iter().filter_map(|&(tid, _)| fns.get(tid).map(|x| x.short_name.as_str()))
                    .collect::<Vec<_>>().join(" -> ")
            } else { format!("{direct_loops} sequential direct O(N) loops") };
            let hint = fmt_replace_hint(fsrc, f.line, eln, PERF10_FIX);
            push_f(findings, (file, f.line, eln, &f.full_name), PerfRule::Perf10, sev, 0, score,
                format!("{} (P_scan={} over slice '{}': {})", f.full_name, p_scan, sname, summary),
                format!("{} unconditional O(N) passes over slice '{}' ({})", p_scan, sname, summary),
                PERF10_FIX.into(), hint); } } }
#[derive(Clone)]
pub(crate) struct PreloadedCrate {
    pub(crate) all_toks: Vec<Vec<LT>>,
    pub(crate) total_lines: usize,
    pub(crate) col: CollectOut,
}
fn analyze_sources(files: &[(String, String)], profile: &CpuProfile, all_profiles: &[CpuProfile],
    opts: PerfOptions,) -> PerfReport {
    let (all_toks, total_lines, col) = collect_crate_items(files, opts.exclude_cfg_test);
    let pre = PreloadedCrate { all_toks, total_lines, col };
    analyze_preloaded(files, &pre, profile, all_profiles)
}
pub(crate) fn analyze_preloaded(
    files: &[(String, String)], pre: &PreloadedCrate,
    profile: &CpuProfile, all_profiles: &[CpuProfile],
) -> PerfReport { let t0 = perf_clock_start();
    let (all_toks, total_lines) = (pre.all_toks.as_slice(), pre.total_lines);
    let (consts, struct_recs, enum_recs, mut fns) =
        (pre.col.consts.clone(), pre.col.structs.clone(), pre.col.enums.clone(), pre.col.fns.clone());
    let mut layouts = LayoutMap::new();
    let mut fields = Vec::new();
    for _ in 0..2 { for sr in &struct_recs { let Some(toks) = all_toks.get(sr.file_idx) else { continue; };
            fields.clear();
            let mut all_pod = !sr.fields.is_empty();
            for &(_, ts, te) in &sr.fields {
                if let Some((sz, al, pod)) = ty_layout(toks, ts, te, &consts, &layouts) {
                    fields.push((sz, al)); all_pod &= pod; } else { all_pod = false; } }
            if all_pod {
                if !sr.repr_c && !sr.repr_packed { fields.sort_by(|a, b| b.1.cmp(&a.1)); }
                let (mut off, mut mal) = (0usize, sr.explicit_align.max(1));
                for grp in fields.chunks(2) {
                    let (mut sb, mut ab, mut m) = ([0usize; 2], [1usize; 2], 0u8);
                    for (k, &(fs, fa)) in grp.iter().enumerate() {
                        sb[k] = fs; ab[k] = if sr.repr_packed { 1 } else { fa.max(1) }; m |= 1u8 << k;
                    }
                    (off, mal) = layout_fields(off, mal, &sb, &ab, m);
                }
                let r = if sr.repr_packed { 0 } else { off.checked_rem(mal).unwrap_or(0) };
                let tot = if r == 0 { off } else { off.saturating_add(mal - r) };
                layouts.insert(sr.name.clone(), (tot, mal, true)); } } }
    let mut enum_bytes = BTreeMap::<String, (usize, usize)>::new();
    for er in &enum_recs { let Some(toks) = all_toks.get(er.file_idx) else { continue; };
        let mut best = (0usize, 0usize);
        for &(vs, ve) in &er.spans {
            if let Some((sz, es)) = pointee_bytes(toks, vs, ve, &consts, &layouts, &enum_bytes) {
                if sz > best.0 { best = (sz, es); } } }
        if best.0 > 0 { enum_bytes.insert(er.name.clone(), best); } }
    let aligned64: BTreeSet<String> = struct_recs.iter().filter(|sr| {
            sr.repr_c && sr.explicit_align == 64 && layouts.get(&sr.name).is_some_and(|&(sz, _, _)| sz == 64)
        }).map(|sr| sr.name.clone()).collect();
    let struct_names: BTreeSet<String> = struct_recs.iter().map(|s| s.name.clone()).collect();
    let owns = struct_ownership_closure(all_toks, &struct_recs, &struct_names);
    let mut structs_with_buf: BTreeSet<String> = struct_recs.iter().filter(|sr| {
            all_toks.get(sr.file_idx).is_some_and(|toks| { sr.fields.iter().any(|&(_, ts, te)| {
                    let s = skip_path_prefix(toks, ts, te);
                    is_sym(toks, s, "[") || matches!(id_at(toks, s), Some("Vec" | "Box")) }) })
        }).map(|sr| sr.name.clone()).collect();
    for (parent, child) in &owns {
        if structs_with_buf.contains(child) { structs_with_buf.insert(parent.clone()); } }
    let mut state_tys = BTreeSet::<String>::new();
    for f in &fns {
        for ty in &f.mut_struct_params { if structs_with_buf.contains(ty) { state_tys.insert(ty.clone()); } }
        if f.has_mut_self {
            if let Some(ref st) = f.self_ty { if structs_with_buf.contains(st) {
                state_tys.insert(st.clone()); } }
        } }
    let seeds: Vec<String> = state_tys.iter().cloned().collect();
    for s in &seeds {
        for (a, b) in &owns { if a == s && structs_with_buf.contains(b) { state_tys.insert(b.clone()); } } }
    let mut fmeta = BTreeMap::<(String, String), FieldMeta>::new();
    for sr in &struct_recs { let Some(toks) = all_toks.get(sr.file_idx) else { continue; };
        for (fname, ts, te) in &sr.fields {
            let ((eb, es), pb, s0) = (elem_meta(toks, *ts, *te, &consts, &layouts),
                pointee_bytes(toks, *ts, *te, &consts, &layouts, &enum_bytes).map_or(0, |x| x.0),
                skip_path_prefix(toks, *ts, *te),);
            let ty_name = id_at(toks, s0).filter(|w| starts_upper(w)).map(str::to_string);
            let is_buf = is_sym(toks, s0, "[") || matches!(ty_name.as_deref(), Some("Vec" | "Box"))
                || ty_name.as_ref().is_some_and(|tn| state_tys.contains(tn));
            let fb = fixed_arr_bytes(toks, *ts, *te, &consts, &layouts).unwrap_or(0);
            fmeta.insert((sr.name.clone(), fname.clone()),
                FieldMeta { is_buf, elem_bytes: eb, elem_struct: es, ty_name, pointee_bytes: pb,
                    fixed_bytes: fb },);
        } }
    let (mut fn_ret_box, mut vec_u8_fns, mut min_len_helpers) =
        (BTreeMap::new(), BTreeSet::new(), BTreeSet::new());
    for f in &fns { if f.ret_box_arr { let conc = f.ret_span.and_then(|(rs, re)| {
                all_toks.get(f.file_idx).and_then(|t| pointee_bytes(t, rs, re, &consts, &layouts,
                    &enum_bytes))
            }); fn_ret_box.insert(f.short_name.clone(), (conc.is_none(), conc)); }
        if f.ret_vec_u8 && !f.has_mut_vec { vec_u8_fns.insert(f.short_name.clone()); }
        if f.is_min_len_helper { min_len_helpers.insert(f.short_name.clone()); } }
    let (mut findings, mut worksets, mut calls, lb) =
        (Vec::new(), Vec::new(), Vec::new(), profile.line_bytes.max(1));
    for sr in &struct_recs { let Some(&(sz, al, true)) = layouts.get(&sr.name) else { continue; };
        if sr.fields.len() >= 2 && sz > 16 && sr.explicit_align == 0 && lb.checked_rem(sz).unwrap_or(1) != 0
            && sz.checked_rem(lb).unwrap_or(1) != 0
        { let target =
                if sz <= 40 { 32 } else { ((sz + lb - 1).checked_div(lb).unwrap_or(1)).saturating_mul(lb) };
            let lt = (sz + lb - 1).checked_div(lb).unwrap_or(0) + 1;
            let ssrc = fn_src(files, sr.file_idx);
            let sln = if sr.line > 1 && src_line(ssrc, sr.line.saturating_sub(1)).starts_with("#[repr") {
                sr.line.saturating_sub(1) } else { sr.line };
            let eln = sr.fields.last().and_then(|&(_, _, te)| {
                all_toks.get(sr.file_idx).map(|t| line_at(t, te, sr.line))
            }).unwrap_or(sr.line).max(sr.line);
            let attr = if sz < lb && src_line(ssrc, sln).contains("align(32)") { "#[repr(C)]".to_string()
            } else { format!("#[repr(C, align({}))]", if target <= 32 { 32 } else { lb }) };
            let rep = format!("{attr} struct {} {{ /* pack/pad to {target}B */ }}", sr.name);
            let hint = fmt_replace_hint(ssrc, sln, eln, &rep);
            push_f(&mut findings, (fn_file(files, sr.file_idx), sln, eln, &format!("struct {}", sr.name)),
                PerfRule::Perf02, if sz > lb { PerfSeverity::High } else { PerfSeverity::Medium }, sz,
                40 + (lt as u64).saturating_mul(25),
                format!("struct {} ({}B, align {}B, straddles up to {} cache lines)", sr.name, sz, al, lt),
                format!("struct '{}' is {} B (neither divisor nor multiple of {} B cache line)", sr.name, sz,
                    lb),
                format!("Pack/pad to {target} B with #[repr(C, align({}))]", if target <= 32 { 32 } else {
                    lb }),
                hint,); } }
    let tctx = TypeCtx {
        consts: &consts, layouts: &layouts, enums: &enum_bytes, fmeta: &fmeta, aligned64: &aligned64,
        state_tys: &state_tys, fn_ret_box: &fn_ret_box, vec_u8_fns: &vec_u8_fns,
            min_len_helpers: &min_len_helpers,
        l2_half_bytes: profile.l2_bytes() >> 1, };
    for (fidx, f) in fns.iter_mut().enumerate() { if let Some(toks) = all_toks.get(f.file_idx) {
            scan_fn_body(fidx, f, fn_file(files, f.file_idx), fn_src(files, f.file_idx), toks, &tctx,
                &mut worksets, &mut calls, &mut findings,); } }
    for w in &worksets {
        if let Some(pf) = eval_workset_finding(w, fn_file(files, w.file_idx), fn_src(files, w.file_idx),
            profile) {
            findings.push(pf); } }
    let (nf, mut edges_scanned) = (fns.len(), 0usize); let ww = nf.saturating_add(63) >> 6;
    let (mut adj, mut incoming, mut reach) = (vec![Vec::<(usize, usize)>::new(); nf],
        vec![Vec::<(usize, usize)>::new(); nf], vec![0u64; nf.saturating_mul(ww)],);
    let mut method_cnt = BTreeMap::<&str, usize>::new();
    let mut by_short = BTreeMap::<&str, Vec<usize>>::new();
    for (fid, f) in fns.iter().enumerate() {
        by_short.entry(f.short_name.as_str()).or_default().push(fid);
        if f.self_ty.is_some() { *method_cnt.entry(f.short_name.as_str()).or_insert(0) += 1; }
    }
    for c in &calls { let q = CallQuery { caller: c.caller, file_idx: c.file_idx, qual: c.qual.as_deref(),
            recv_ty: c.recv_ty.as_deref(), short: &c.short, is_m: c.is_m, is_self: c.is_self, };
        if let Some(tid) = resolve_call_target(&q, &fns, &by_short, &method_cnt) {
            bit_set(&mut reach, c.caller, tid, ww); if let Some(slot) = adj.get_mut(c.caller) {
                if !slot.iter().any(|&(t, d)| t == tid && d >= c.loop_depth) { slot.push((tid,
                    c.loop_depth)); }
            }
            if let Some(slot) = incoming.get_mut(tid) {
                if !slot.iter().any(|&(s, d)| s == c.caller && d >= c.loop_depth) {
                    slot.push((c.caller, c.loop_depth)); edges_scanned += 1; } } } }
    for k in 0..nf {
        let kb = k.saturating_mul(ww);
        if reach.get(kb..kb + ww).is_none_or(|row| row.iter().all(|&w| w == 0)) { continue; }
        for i in 0..nf { if bit_get(&reach, i, k, ww) {
                let ib = i.saturating_mul(ww); let mut j = 0usize;
                while j + 8 <= ww && kb + j + 8 <= reach.len() && ib + j + 8 <= reach.len() {
                    let mut src = [0u64; 8]; let mut dst = [0u64; 8];
                    src.copy_from_slice(&reach[kb + j..kb + j + 8]);
                    dst.copy_from_slice(&reach[ib + j..ib + j + 8]); warshall_or_row_x8(&mut dst, &src);
                    reach[ib + j..ib + j + 8].copy_from_slice(&dst); j += 8; }
                while j < ww { let kv = reach.get(kb.saturating_add(j)).copied().unwrap_or(0);
                    if let Some(slot) = reach.get_mut(ib.saturating_add(j)) { *slot |= kv; }
                    j += 1; } } } }
    let mut hot_edges = Vec::<(usize, usize, usize)>::new();
    for (u, es) in adj.iter().enumerate() {
        for &(v, ed) in es { if ed > 0 { hot_edges.push((u, v, ed)); } }
    }
    let best_hot_chain = |target: usize| -> Option<(usize, String)> {
        let (mut best_d, mut best_src) = (0usize, target);
        for &(u, v, ed) in &hot_edges {
            if v != target && !bit_get(&reach, v, target, ww) { continue; }
            let (mut d, mut root, mut vis) = (ed, u, BTreeSet::new()); vis.insert(u);
            while let Some(&(p, ped)) = incoming.get(root)
                .and_then(|inc| inc.iter().filter(|&&(p, _)| !vis.contains(&p)).max_by_key(|&&(_,
                    pd)| pd))
            { if ped == 0 && d >= 1 { break; }
                d = d.saturating_add(ped); root = p; vis.insert(p); }
            if d > best_d { best_d = d; best_src = root; } }
        (best_d > 0).then(|| (best_d, witness_path(best_src, target, &adj, &reach, ww, &fns))) };
    for (fid, f) in fns.iter().enumerate() { if f.top_allocs.is_empty() { continue; }
        let Some((d, chain)) = best_hot_chain(fid) else { continue; };
        let (file, fsrc) = (fn_file(files, f.file_idx), fn_src(files, f.file_idx));
        for (aline, ak) in &f.top_allocs {
            let hint = perf03_alloc_hint(fsrc, *aline, *aline, ak, Some(&f.short_name));
            push_f(&mut findings, (file, *aline, *aline, &f.full_name), PerfRule::Perf03, PerfSeverity::High,
                0,
                loop_mult(d).saturating_mul(250), format!("{chain} (caller loop depth {d}, alloc {ak})"),
                format!("callee '{}' allocates ({ak}) on hot caller loop path", f.full_name),
                "Pass reusable scratch state (&mut State / &mut Vec + .clear()) into callee".into(), hint,);
        } }
    scan_warshall_cones(files, all_toks, &struct_recs, &fns, &fmeta, &state_tys, &owns, &adj, &reach, ww,
        &mut findings,); scan_unmasked_heap_dp(
        files, all_toks, &fns, &consts, &layouts, &fmeta, profile, &best_hot_chain, &mut findings, );
    scan_multi_pass_slices(files, all_toks, &fns, &consts, &by_short, &method_cnt, &mut findings);
    let fn_idx: BTreeMap<&str, usize> = fns.iter().enumerate().map(|(i, f)| (f.full_name.as_str(),
        i)).collect();
    for pf in &mut findings { if matches!(pf.rule, PerfRule::Perf02 | PerfRule::Perf09 | PerfRule::Perf10)
            || pf.compounding_path.contains(" -> ") || pf.compounding_path.contains("zero-alloc")
            || pf.compounding_path.contains("unguarded persistent")
        { continue; }
        if let Some((d, chain)) = fn_idx.get(pf.fn_name.as_str()).and_then(|&fid| best_hot_chain(fid)) {
            pf.impact_score = pf.impact_score.saturating_mul(loop_mult(d));
            pf.compounding_path = format!("{chain} (caller loop depth {d})"); } }
    findings.sort_by(|a, b| { b.impact_score.cmp(&a.impact_score).then_with(|| b.severity.cmp(&a.severity))
            .then_with(|| a.file.cmp(&b.file)).then_with(|| a.line.cmp(&b.line)).then_with(|| a.rule.cmp(&b
                .rule))
    });
    findings.dedup_by(|a, b| a.rule == b.rule && a.file == b.file && a.line == b.line
        && a.fn_name == b.fn_name);
    let profile_comparison: Vec<ProfileResidencyRow> =
        ["zen2_rome", "zen4_genoa", "zen5_turin", "intel_sapphire_rapids"].into_iter()
            .filter_map(|cn| all_profiles.iter().find(|x| x.name == cn)).map(|p| ProfileResidencyRow {
                profile_name: p.name.clone(), l1d_kib: p.l1d_kib, l2_kib: p.l2_kib,
                    l1d_cliffs: worksets.iter()
                    .filter(|w| { !(w.is_state && w.bytes <= (p.l2_bytes() >> 1))
                            && w.bytes.saturating_mul(4) >= p.l1d_bytes().saturating_mul(3)
                    }).count(), l2_overflows: worksets.iter().filter(|w| w.bytes > p.l2_bytes()).count(), })
            .collect(); PerfReport {
        profile: profile.clone(), files_scanned: files.len(), lines_scanned: total_lines, fns_scanned: nf,
        edges_scanned, elapsed_us: perf_clock_us(t0), findings, profile_comparison,
            bench_telemetry: Vec::new(), }
}
#[must_use]
pub fn analyze_rust_source(file: &str, src: &str, profile: &CpuProfile, all_profiles: &[CpuProfile],
    opts: PerfOptions,
) -> PerfReport { analyze_sources(&[(file.to_string(), src.to_string())], profile, all_profiles, opts) }
pub(crate) fn load_crate_sources(dir: &Path, skip: &[String], exclude_cfg_test: bool,
) -> Result<Vec<(String, String)>, VerifyError> { let mut paths = Vec::new();
    collect_rs_files_opts(dir, skip, exclude_cfg_test, &mut paths)?; paths.sort();
    let loaded = crate::common::parallel_map_indexed(&paths, |_, p| {
        let txt = fs::read_to_string(p).map_err(|e| VerifyError::Io(format!("{}: {e}", p.display())))?;
        Ok::<_, VerifyError>((p.display().to_string(), txt))
    });
    let mut files = Vec::with_capacity(paths.len());
    for item in loaded { files.push(item?); }
    Ok(files) }
pub fn analyze_crate_perf(dir: &Path, skip: &[String], profile: &CpuProfile, all_profiles: &[CpuProfile],
    opts: PerfOptions,) -> Result<PerfReport, VerifyError> {
    let files = load_crate_sources(dir, skip, opts.exclude_cfg_test)?;
    Ok(analyze_sources(&files, profile, all_profiles, opts)) }
#[must_use]
pub fn run_zero_cc_bench(target: &Path, profile: &CpuProfile, spec_path: Option<&Path>) -> Vec<String> {
    let cand = env::var_os("ZERO_CC_BIN").map(PathBuf::from).filter(|p| p.is_file()).or_else(|| {
            env::var_os("HOME").map(|h| PathBuf::from(h).join("zero-cc/target/release/zero-cc"))
                .filter(|p| p.is_file())
        }).unwrap_or_else(|| PathBuf::from("zero-cc")); let mut cmd = Command::new(&cand);
    cmd.arg(target).arg("--cpu").arg(&profile.name).arg("--bench");
    if let Some(sp) = spec_path { cmd.arg("--cpu-spec").arg(sp); }
    match cmd.output() { Ok(out) => {
            let txt = format!("{}{}", String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr));
            let lines: Vec<String> = txt.lines().filter(|l| {
                    l.contains("ns/blk") || l.contains("GB/s") || l.contains("[BENCH") || l.contains("bench")
                }).map(|l| l.trim().into()).collect(); if !lines.is_empty() { lines
            } else if out.status.success() {
                vec![format!("zero-cc {} --cpu {} --bench ok (no bench rows)", target.display(),
                    profile.name)]
            } else { vec![format!("zero-cc bench skipped for {}: exit {}", target.display(), out.status)] }
        }
        Err(_) => vec!["zero-cc binary not found (skipped live --perf-bench)".into()], } }
