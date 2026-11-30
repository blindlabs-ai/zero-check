//! Tri-Oracle wire contract (`tri_oracle_catalyze_v1` / `tri_oracle_check_v1`),
//! zero-dependency JSON parser/emitter, `DEAD-KERNEL-01` detector, and default pipeline.
use crate::catalyze::{catalyze_preloaded, weighted_m_obs_permille};
use crate::fractal_1d::{audit_preloaded_decision_trees, DEFAULT_TREE_DEPTH_LIMIT};
use crate::lint_rs::{scan_rust_source_with_opts, LintOptions, LintReport, Severity};
use crate::perf_lint::{
    analyze_preloaded, collect_crate_items, id_at, is_sym, load_crate_sources,
    optimal_lanes_for_elem_bytes, resolve_cpu_profile, skip_pair, tk, FnRec, PerfOptions, PerfSeverity,
    PreloadedCrate, LT, TK,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;
use std::{env, fs, thread};
pub const CATALYZE_SCHEMA_V1: &str = "tri_oracle_catalyze_v1";
pub const CHECK_SCHEMA_V1: &str = "tri_oracle_check_v1";
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BlockerErrorKind { RegisterSpill, DivByZero, InvalidShift, OutOfBounds, UnsupportedIR, StatefulLoop }
const BLOCKER_KINDS: [(BlockerErrorKind, &str, &str); 6] = [
    (
        BlockerErrorKind::RegisterSpill,
        "RegisterSpill",
        "narrow loop lanes by 2x via optimal_lanes_for_elem_bytes or split accumulator pass",
    ),
    (
        BlockerErrorKind::DivByZero,
        "DivByZero",
        "guard divisor `!= 0` (or unsigned `.max(1)`) before `/` or `%`, or add `/// @domain`",
    ),
    (
        BlockerErrorKind::InvalidShift,
        "InvalidShift",
        "mask shift amount with `& 31` or `& 63`, or bound shift via `/// @domain`",
    ),
    (
        BlockerErrorKind::OutOfBounds,
        "OutOfBounds",
        "guard slice index with `.get(idx)`/`.get_mut(idx)` or prove bound via `/// @domain`",
    ),
    (
        BlockerErrorKind::UnsupportedIR,
        "UnsupportedIR",
        "rewrite kernel signature/body to flat `&[T]`/`&mut [T]` slices and scalar params",
    ),
    (
        BlockerErrorKind::StatefulLoop,
        "StatefulLoop",
        "fission serial loop state from parallel slice map or bound state into registers",
    ),
];
impl BlockerErrorKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str { BLOCKER_KINDS[self as usize].1 }
    #[must_use]
    pub const fn default_fix(self) -> &'static str { BLOCKER_KINDS[self as usize].2 }
    pub fn parse(s: &str) -> Result<Self, String> {
        for (kind, name, _) in BLOCKER_KINDS { if name == s { return Ok(kind); } }
        Err(format!("unknown BlockerErrorKind: {s}")) } }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum FindingSeverity { High, Medium, Low }
impl FindingSeverity {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self { Self::High => "HIGH", Self::Medium => "MEDIUM", Self::Low => "LOW" } }
    #[must_use]
    const fn rank(self) -> u8 { match self { Self::High => 0, Self::Medium => 1, Self::Low => 2 } } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegPressure {
    pub peak_gprs: usize, pub max_gprs: usize, pub peak_vecs: usize, pub max_vecs: usize,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledKernelEntry {
    pub fn_name: String, pub file: String, pub line: usize,
    pub et_exec_cycles: u64, pub reg_pressure: RegPressure, pub spill_count: usize, }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockerEntry {
    pub fn_name: String, pub file: String, pub line: usize,
    pub error_kind: BlockerErrorKind, pub detail: String, pub fix_hint: String,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CatalyzeSummary {
    pub total_fns: usize, pub compiled_count: usize, pub blocker_count: usize,
    pub skipped_count: usize, pub lowering_mass_permille: u32, }
#[derive(Clone, Debug, PartialEq)]
pub struct CatalyzeCrateReport {
    pub schema: &'static str, pub root: String, pub cpu: String, pub elapsed_ms: f64,
    pub compiled: Vec<CompiledKernelEntry>, pub blockers: Vec<BlockerEntry>, pub summary: CatalyzeSummary, }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckFinding {
    pub code: String, pub severity: FindingSeverity, pub file: String, pub line: usize,
    pub fn_name: String, pub detail: String, pub fix_hint: String, }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CensoredLoopEntry {
    pub file: String,
    pub line: usize,
    pub broken_line: usize,
    pub fn_name: String,
    pub weight: u64,
    pub blockers: Vec<String>,
    pub fix_hint: String,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenCertEntry {
    pub file: String, pub fn_name: String, pub line: usize, pub weight: u64,
}
#[derive(Clone, Debug, PartialEq)]
pub struct ZeroCheckReport {
    pub schema: &'static str, pub root: String, pub cpu: String, pub elapsed_ms: f64,
    pub findings: Vec<CheckFinding>, pub proven_loops: usize, pub censored_hot_loops: usize,
    pub m_obs_permille: u32, pub lowering_mass_permille: u32,
    pub top_censored_loops: Vec<CensoredLoopEntry>, pub hot_blockers: Vec<BlockerEntry>,
    pub proven_certs: Vec<ProvenCertEntry>, }
#[must_use]
pub fn permille_ratio(num: usize, den: usize) -> u32 {
    if den == 0 { 0 } else { (((num.min(den) as u128).saturating_mul(1000)) / (den as u128)) as u32 } }
#[must_use]
pub fn check_exit_code(rep: &ZeroCheckReport, min_m_obs: Option<u32>, safety_errs: usize) -> i32 {
    let blocking = rep.findings.iter().any(|f| {
        f.severity == FindingSeverity::High
            && matches!(f.code.as_str(), "PERF-01" | "PERF-05" | "DEAD-KERNEL-01")
    });
    if safety_errs > 0 || blocking || min_m_obs.is_some_and(|m| rep.m_obs_permille < m) { 1 } else { 0 } }
fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => { let _ = write!(out, "\\u{:04x}", c as u32); }
            c if c.is_ascii() => out.push(c),
            _ => out.push('?'), } }
    out.push('"'); }
fn push_json_kv(out: &mut String, prefix: &str, val: &str) {
    out.push_str(prefix);
    push_json_str(out, val); }
fn append_md_sanitized(dst: &mut String, raw: &str) {
    for ch in raw.chars() {
        match ch {
            '|' => dst.push_str("\\|"),
            '\n' | '\r' | '\t' => dst.push(' '),
            c if c.is_ascii() && (c as u32) >= 0x20 => dst.push(c),
            _ => dst.push('?'),
        }
    }
}
impl ZeroCheckReport {
    fn prioritized_finding_order(&self) -> Vec<usize> {
        let mut order: Vec<usize> = (0..self.findings.len()).collect();
        order.sort_by_key(|&idx| {
            let f = &self.findings[idx];
            let hi = f.severity == FindingSeverity::High
                && (matches!(f.code.as_str(), "DEAD-KERNEL-01" | "PERF-01" | "PERF-05")
                    || !f.code.starts_with("PERF-"));
            (u8::from(!hi), idx)
        });
        order
    }
    #[must_use]
    pub fn to_json(&self) -> String {
        let mut s = String::with_capacity(512);
        push_json_kv(&mut s, "{\"schema\":", self.schema);
        push_json_kv(&mut s, ",\"root\":", &self.root);
        push_json_kv(&mut s, ",\"cpu\":", &self.cpu);
        let _ = write!(s, ",\"elapsed_ms\":{:.3},\"findings\":[", self.elapsed_ms);
        for (i, f) in self.findings.iter().enumerate() {
            if i > 0 { s.push(','); }
            push_json_kv(&mut s, "{\"code\":", &f.code);
            push_json_kv(&mut s, ",\"severity\":", f.severity.as_str());
            push_json_kv(&mut s, ",\"file\":", &f.file);
            let _ = write!(s, ",\"line\":{},\"fn_name\":", f.line);
            push_json_str(&mut s, &f.fn_name);
            push_json_kv(&mut s, ",\"detail\":", &f.detail);
            push_json_kv(&mut s, ",\"fix_hint\":", &f.fix_hint);
            s.push('}'); }
        let _ = write!(
            s,
            "],\"proven_loops\":{},\"censored_hot_loops\":{},\"m_obs_permille\":{},\
             \"lowering_mass_permille\":{},\"top_censored_loops\":[",
            self.proven_loops, self.censored_hot_loops, self.m_obs_permille, self.lowering_mass_permille );
        for (i, c) in self.top_censored_loops.iter().enumerate() {
            if i > 0 { s.push(','); }
            push_json_kv(&mut s, "{\"file\":", &c.file);
            let _ = write!(
                s,
                ",\"line\":{},\"broken_line\":{},\"weight\":{},\"fn_name\":",
                c.line, c.broken_line, c.weight
            );
            push_json_str(&mut s, &c.fn_name);
            s.push_str(",\"blockers\":[");
            for (j, b) in c.blockers.iter().enumerate() {
                if j > 0 { s.push(','); }
                push_json_str(&mut s, b); }
            push_json_kv(&mut s, "],\"fix_hint\":", &c.fix_hint);
            s.push('}'); }
        s.push_str("],\"hot_blockers\":[");
        for (i, b) in self.hot_blockers.iter().enumerate() {
            if i > 0 { s.push(','); }
            push_json_kv(&mut s, "{\"fn_name\":", &b.fn_name);
            push_json_kv(&mut s, ",\"file\":", &b.file);
            let _ = write!(s, ",\"line\":{},\"error_kind\":", b.line);
            push_json_str(&mut s, b.error_kind.as_str());
            push_json_kv(&mut s, ",\"detail\":", &b.detail);
            push_json_kv(&mut s, ",\"fix_hint\":", &b.fix_hint);
            s.push('}'); }
        s.push_str("],\"proven_certs\":[");
        for (i, pc) in self.proven_certs.iter().enumerate() {
            if i > 0 { s.push(','); }
            push_json_kv(&mut s, "{\"file\":", &pc.file);
            push_json_kv(&mut s, ",\"fn_name\":", &pc.fn_name);
            let _ = write!(s, ",\"line\":{},\"weight\":{}}}", pc.line, pc.weight); }
        s.push_str("]}\n");
        s }
    #[must_use]
    pub fn to_markdown(&self) -> String {
        let mut md = String::with_capacity(512);
        md.push_str("# zero-check Tri-Oracle Report\n\n");
        md.push_str("| Root | CPU | Elapsed_ms | M_obs_Permille | Lowering_Permille | Proven_Loops | Censored_Loops | Findings | Hot_Blockers |\n");
        md.push_str("| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n| ");
        append_md_sanitized(&mut md, &self.root);
        md.push_str(" | ");
        append_md_sanitized(&mut md, &self.cpu);
        let _ = writeln!(
            md,
            " | {:.3} | {} | {} | {} | {} | {} | {} |",
            self.elapsed_ms, self.m_obs_permille, self.lowering_mass_permille,
            self.proven_loops, self.censored_hot_loops, self.findings.len(), self.hot_blockers.len()
        );
        if !self.top_censored_loops.is_empty() {
            md.push_str(
                "\n## Top Censored Loops\n\n\
                 | Location | Fn | Broken_Line | Weight | Blockers | Fix |\n\
                 | :--- | :--- | ---: | ---: | :--- | :--- |\n",
            );
            for c in self.top_censored_loops.iter().take(45) {
                let brk = c.broken_line.max(c.line).max(1);
                let w = c.weight.max(1);
                let blk_s = if c.blockers.is_empty() {
                    String::from("UnprovenLoop")
                } else {
                    c.blockers.join(", ")
                };
                let fix_s = if c.fix_hint.trim().is_empty() {
                    "extract bounded slice step or add /// @domain guard"
                } else {
                    c.fix_hint.as_str()
                };
                md.push_str("| ");
                append_md_sanitized(&mut md, if c.file.is_empty() { "<src>" } else { &c.file });
                let _ = write!(md, ":{} | ", c.line.max(1));
                append_md_sanitized(&mut md, if c.fn_name.is_empty() { "<fn>" } else { &c.fn_name });
                let _ = write!(md, " | {brk} | {w} | ");
                append_md_sanitized(&mut md, &blk_s);
                md.push_str(" | ");
                append_md_sanitized(&mut md, fix_s);
                md.push_str(" |\n");
            }
        }
        if !self.hot_blockers.is_empty() {
            md.push_str(
                "\n## Hot Blockers\n\n\
                 | Location | Fn | Kind | Detail | Fix |\n\
                 | :--- | :--- | :--- | :--- | :--- |\n",
            );
            for b in &self.hot_blockers {
                let det_s = if b.detail.trim().is_empty() { b.error_kind.as_str() } else { b.detail.as_str() };
                let fix_s = if b.fix_hint.trim().is_empty() {
                    b.error_kind.default_fix()
                } else {
                    b.fix_hint.as_str()
                };
                md.push_str("| ");
                append_md_sanitized(&mut md, if b.file.is_empty() { "<src>" } else { &b.file });
                let _ = write!(md, ":{} | ", b.line.max(1));
                append_md_sanitized(&mut md, if b.fn_name.is_empty() { "<fn>" } else { &b.fn_name });
                let _ = write!(md, " | {} | ", b.error_kind.as_str());
                append_md_sanitized(&mut md, det_s);
                md.push_str(" | ");
                append_md_sanitized(&mut md, fix_s);
                md.push_str(" |\n");
            }
        }
        if !self.findings.is_empty() {
            md.push_str("\n## Findings\n\n| Severity | Code | Location | Fn | Detail | Fix |\n| :--- | :--- | :--- | :--- | :--- | :--- |\n");
            for idx in self.prioritized_finding_order().into_iter().take(24) {
                let f = &self.findings[idx];
                let _ = write!(md, "| {} | ", f.severity.as_str());
                append_md_sanitized(&mut md, &f.code);
                md.push_str(" | ");
                append_md_sanitized(&mut md, &f.file);
                let _ = write!(md, ":{} | ", f.line);
                append_md_sanitized(&mut md, &f.fn_name);
                md.push_str(" | ");
                append_md_sanitized(&mut md, &f.detail);
                md.push_str(" | ");
                append_md_sanitized(&mut md, &f.fix_hint);
                md.push_str(" |\n");
            }
        }
        if !self.proven_certs.is_empty() {
            md.push_str("\n## Proven Certificates\n| File | Fn | Line | Weight |\n| :--- | :--- | ---: | ---: |\n");
            for pc in &self.proven_certs {
                md.push_str("| ");
                append_md_sanitized(&mut md, &pc.file);
                md.push_str(" | ");
                append_md_sanitized(&mut md, &pc.fn_name);
                let _ = writeln!(md, " | {} | {} |", pc.line, pc.weight);
            }
        }
        md
    }
    #[must_use]
    pub fn format_summary(&self, safety_errs: usize, files: usize, loc: usize) -> String {
        let mut s = String::new();
        let high_cnt = self.findings.iter().filter(|f| f.severity == FindingSeverity::High).count();
        let _ = writeln!(
            s,
            "[TRI-ORACLE] root={} cpu={} findings={} high={} proven_loops={} \
             censored_hot_loops={} M_obs={}/1000 lowering_mass={}/1000 hot_blockers={} wall={:.3}ms",
            self.root, self.cpu, self.findings.len(), high_cnt, self.proven_loops,
            self.censored_hot_loops, self.m_obs_permille, self.lowering_mass_permille,
            self.hot_blockers.len(), self.elapsed_ms );
        for idx in self.prioritized_finding_order().into_iter().take(24) {
            let f = &self.findings[idx];
            let _ = writeln!(
                s, "  [{}][{}] {}:{} fn={} | {} | fix: {}",
                f.code, f.severity.as_str(), f.file, f.line, f.fn_name, f.detail, f.fix_hint ); }
        for b in self.hot_blockers.iter().take(8) {
            let _ = writeln!(
                s, "  [HOT-BLOCKER][{}] {}:{} fn={} | {}",
                b.error_kind.as_str(), b.file, b.line, b.fn_name, b.detail ); }
        let _ = writeln!(
            s, "[ZERO-CHECK-V2] crates=1 files={} loc={} errors={} warnings={} M_obs={}/1000 wall={:.3} ms",
            files, loc, safety_errs, self.findings.len().saturating_sub(safety_errs),
            self.m_obs_permille, self.elapsed_ms );
        s } }
enum JVal { Null, Bool, Num(String), Str(String), Arr(Vec<JVal>), Obj(BTreeMap<String, JVal>) }
struct JsonCursor<'a> { bytes: &'a [u8], pos: usize }
impl<'a> JsonCursor<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b' ' | b'\n' | b'\r' | b'\t') {
            self.pos += 1; } }
    fn peek(&mut self) -> Option<u8> { self.skip_ws(); self.bytes.get(self.pos).copied() }
    fn parse_val(&mut self) -> Result<JVal, String> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JVal::Str),
            Some(b't') if self.bytes[self.pos..].starts_with(b"true") => { self.pos += 4; Ok(JVal::Bool) }
            Some(b'f') if self.bytes[self.pos..].starts_with(b"false") => { self.pos += 5; Ok(JVal::Bool) }
            Some(b'n') if self.bytes[self.pos..].starts_with(b"null") => { self.pos += 4; Ok(JVal::Null) }
            Some(b'-' | b'0'..=b'9') => self.parse_num(),
            _ => Err(format!("unexpected JSON token at byte {}", self.pos)), } }
    fn parse_str(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') { return Err(format!("expected '\"' at byte {}", self.pos)); }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' { return Ok(out); }
            if b == b'\\' {
                let esc = *self.bytes.get(self.pos).ok_or("truncated JSON escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'), b'\\' => out.push('\\'), b'/' => out.push('/'),
                    b'n' => out.push('\n'), b'r' => out.push('\r'), b't' => out.push('\t'),
                    b'u' => {
                        let hex = self.bytes.get(self.pos..self.pos.saturating_add(4))
                            .and_then(|sl| std::str::from_utf8(sl).ok())
                            .and_then(|s| u32::from_str_radix(s, 16).ok())
                            .ok_or("invalid \\uXXXX escape")?;
                        self.pos += 4;
                        out.push(char::from_u32(hex).unwrap_or('?')); }
                    _ => return Err(format!("invalid escape \\{}", esc as char)), }
            } else { out.push(b as char); } }
        Err("unterminated JSON string".into()) }
    fn parse_num(&mut self) -> Result<JVal, String> {
        let start = self.pos;
        if self.bytes.get(self.pos) == Some(&b'-') { self.pos += 1; }
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-')
        { self.pos += 1; }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|_| "invalid utf8 in JSON number")?;
        Ok(JVal::Num(s.to_string())) }
    fn parse_delimited(
        &mut self, close: u8, mut step: impl FnMut(&mut Self) -> Result<(), String>,
    ) -> Result<(), String> {
        self.pos += 1;
        if self.peek() == Some(close) { self.pos += 1; return Ok(()); }
        loop {
            step(self)?;
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(c) if c == close => { self.pos += 1; return Ok(()); }
                _ => return Err(format!("expected ',' or '{}' at byte {}", close as char, self.pos)), } } }
    fn parse_arr(&mut self) -> Result<JVal, String> {
        let mut arr = Vec::new();
        self.parse_delimited(b']', |cur| { arr.push(cur.parse_val()?); Ok(()) })?;
        Ok(JVal::Arr(arr)) }
    fn parse_obj(&mut self) -> Result<JVal, String> {
        let mut map = BTreeMap::new();
        self.parse_delimited(b'}', |cur| {
            let key = cur.parse_str()?;
            if cur.peek() != Some(b':') { return Err(format!("expected ':' at byte {}", cur.pos)); }
            cur.pos += 1;
            map.insert(key, cur.parse_val()?);
            Ok(())
        })?;
        Ok(JVal::Obj(map)) } }
impl JVal {
    fn as_map(&self, ctx: &str) -> Result<&BTreeMap<String, Self>, String> {
        if let Self::Obj(m) = self { Ok(m) } else { Err(format!("expected JSON object for {ctx}")) }
    }
    fn field_of<'a>(&'a self, key: &str, ctx: &str) -> Result<&'a Self, String> {
        self.as_map(ctx)?.get(key).ok_or_else(|| format!("missing field '{key}'"))
    }
    fn get_str(&self, key: &str, ctx: &str) -> Result<String, String> {
        if let Self::Str(s) = self.field_of(key, ctx)? { Ok(s.clone()) } else { Err(format!("non-string '{key}'")) }
    }
    fn get_u64(&self, key: &str, ctx: &str) -> Result<u64, String> {
        let Self::Num(n) = self.field_of(key, ctx)? else { return Err(format!("non-number '{key}'")); };
        n.parse::<u64>().map_err(|_| format!("bad u64 '{key}'"))
    }
    fn get_nonneg_f64(&self, key: &str, ctx: &str) -> Result<f64, String> {
        let Self::Num(n) = self.field_of(key, ctx)? else { return Err(format!("non-number '{key}'")); };
        let v = n.parse::<f64>().map_err(|_| format!("bad f64 '{key}'"))?;
        (v.is_finite() && v >= 0.0).then_some(v).ok_or_else(|| format!("non-finite or negative '{key}'"))
    }
}
pub fn parse_catalyze_markdown(raw: &str) -> Result<CatalyzeCrateReport, String> {
    let mut kpi: Option<Vec<String>> = None;
    let mut in_blockers = false;
    let mut blockers = Vec::new();
    for line in raw.lines() {
        let tr = line.trim();
        if tr.starts_with("## ") {
            in_blockers = tr == "## Blockers";
            continue;
        }
        if !tr.starts_with('|') || !tr.ends_with('|') || tr.len() < 2 {
            continue;
        }
        let (mut cells, mut cur, mut chars) = (Vec::new(), String::new(), tr[1..tr.len() - 1].chars());
        while let Some(ch) = chars.next() {
            if ch == '\\' {
                if let Some(nxt) = chars.next() { cur.push(nxt); }
            } else if ch == '|' {
                cells.push(cur.trim().to_string());
                cur.clear();
            } else {
                cur.push(ch);
            }
        }
        cells.push(cur.trim().to_string());
        if cells.iter().all(|c| c.is_empty() || c.bytes().all(|b| matches!(b, b'-' | b':' | b' '))) {
            continue;
        }
        if !in_blockers && cells.len() >= 8 && cells[0] != "Root" && kpi.is_none() {
            kpi = Some(cells);
            continue;
        }
        if !in_blockers || cells.len() < 4 || cells[0] == "Location" {
            continue;
        }
        let loc = core::mem::take(&mut cells[0]);
        let (file, ln_s) = loc.rsplit_once(':').ok_or("invalid markdown blocker Location")?;
        let line = ln_s.parse::<usize>().map_err(|_| "invalid markdown blocker line")?;
        let error_kind = BlockerErrorKind::parse(&cells[2])?;
        let detail = core::mem::take(&mut cells[3]);
        let raw_fix = if cells.len() >= 5 { core::mem::take(&mut cells[4]) } else { String::new() };
        let fix_hint = if raw_fix.is_empty() {
            format!("{} at L{line}", error_kind.default_fix())
        } else {
            raw_fix
        };
        blockers.push(BlockerEntry {
            fn_name: core::mem::take(&mut cells[1]),
            file: file.to_string(),
            line,
            error_kind,
            detail,
            fix_hint,
        });
    }
    let mut kc = kpi.ok_or("missing KPI row in catalyze markdown")?;
    let elapsed_ms = kc[2].parse::<f64>().map_err(|_| "bad Elapsed_ms in catalyze markdown")?;
    let core_p = kc[3].parse::<u32>().map_err(|_| "bad Core_Permille in catalyze markdown")?;
    let cnt_p = kc[4].parse::<u32>().map_err(|_| "bad Count_Permille in catalyze markdown")?;
    if core_p > 1000 || cnt_p > 1000 {
        return Err("catalyze markdown permille out of 0..=1000 range".into());
    }
    let compiled_count = kc[5].parse::<usize>().map_err(|_| "bad Compiled in catalyze markdown")?;
    let blocker_count = kc[6].parse::<usize>().map_err(|_| "bad Blockers in catalyze markdown")?;
    let skipped_count = kc[7].parse::<usize>().map_err(|_| "bad HostShell in catalyze markdown")?;
    let summary = CatalyzeSummary {
        total_fns: compiled_count + blocker_count + skipped_count,
        compiled_count,
        blocker_count,
        skipped_count,
        lowering_mass_permille: core_p.max(cnt_p),
    };
    Ok(CatalyzeCrateReport {
        schema: CATALYZE_SCHEMA_V1,
        root: core::mem::take(&mut kc[0]),
        cpu: core::mem::take(&mut kc[1]),
        elapsed_ms,
        compiled: Vec::new(),
        blockers,
        summary,
    })
}

pub fn parse_catalyze_json(raw: &str) -> Result<CatalyzeCrateReport, String> {
    if raw.trim_start().starts_with("# zero-cc Catalyze Report") {
        return parse_catalyze_markdown(raw);
    }
    let mut cur = JsonCursor { bytes: raw.as_bytes(), pos: 0 };
    let rv = cur.parse_val()?;
    let m = rv.as_map("root")?;
    let schema = rv.get_str("schema", "root")?;
    if schema != CATALYZE_SCHEMA_V1 {
        return Err(format!("invalid schema '{schema}' (expected '{CATALYZE_SCHEMA_V1}')"));
    }
    let root = rv.get_str("root", "root")?;
    let cpu = rv.get_str("cpu", "root")?;
    let elapsed_ms = rv.get_nonneg_f64("elapsed_ms", "root")?;
    let mut compiled = Vec::new();
    let Some(JVal::Arr(arr)) = m.get("compiled") else { return Err("missing compiled array".into()); };
    for item in arr {
        let om = item.as_map("compiled[]")?;
        let rp = om.get("reg_pressure").ok_or("missing reg_pressure")?;
        compiled.push(CompiledKernelEntry {
            fn_name: item.get_str("fn_name", "compiled[]")?,
            file: item.get_str("file", "compiled[]")?,
            line: item.get_u64("line", "compiled[]")? as usize,
            et_exec_cycles: item.get_u64("et_exec_cycles", "compiled[]")?,
            spill_count: item.get_u64("spill_count", "compiled[]")? as usize,
            reg_pressure: RegPressure {
                peak_gprs: rp.get_u64("peak_gprs", "reg_pressure")? as usize,
                max_gprs: rp.get_u64("max_gprs", "reg_pressure")? as usize,
                peak_vecs: rp.get_u64("peak_vecs", "reg_pressure")? as usize,
                max_vecs: rp.get_u64("max_vecs", "reg_pressure")? as usize,
            },
        });
    }
    let mut blockers = Vec::new();
    let Some(JVal::Arr(barr)) = m.get("blockers") else { return Err("missing blockers array".into()); };
    for item in barr {
        let line = item.get_u64("line", "blockers[]")? as usize;
        let error_kind = BlockerErrorKind::parse(&item.get_str("error_kind", "blockers[]")?)?;
        let detail = item.get_str("detail", "blockers[]")?;
        let raw_fix = item
            .as_map("blockers[]")?
            .get("fix_hint")
            .and_then(|v| match v {
                JVal::Str(s) => Some(s.clone()),
                _ => None,
            })
            .unwrap_or_default();
        let fix_hint = if raw_fix.is_empty() {
            format!("{} at L{line}", error_kind.default_fix())
        } else {
            raw_fix
        };
        blockers.push(BlockerEntry {
            fn_name: item.get_str("fn_name", "blockers[]")?,
            file: item.get_str("file", "blockers[]")?,
            line,
            error_kind,
            detail,
            fix_hint,
        });
    }
    let sv = m.get("summary").ok_or("missing summary")?;
    let sm = sv.as_map("summary")?;
    let raw_lmp = sv.get_u64("lowering_mass_permille", "summary")? as u32;
    if raw_lmp > 1000 {
        return Err("lowering_mass_permille out of 0..=1000 range".into());
    }
    let core_lmp = if sm.contains_key("core_lowering_mass_permille") {
        let c = sv.get_u64("core_lowering_mass_permille", "summary")? as u32;
        if c > 1000 {
            return Err("core_lowering_mass_permille out of 0..=1000 range".into());
        }
        Some(c)
    } else {
        None
    };
    let summary = CatalyzeSummary {
        total_fns: sv.get_u64("total_fns", "summary")? as usize,
        compiled_count: sv.get_u64("compiled_count", "summary")? as usize,
        blocker_count: sv.get_u64("blocker_count", "summary")? as usize,
        skipped_count: sv.get_u64("skipped_count", "summary")? as usize,
        lowering_mass_permille: core_lmp.unwrap_or(raw_lmp).max(raw_lmp),
    };
    if summary.compiled_count != compiled.len() || summary.blocker_count != blockers.len() {
        return Err("catalyze summary count mismatch".into());
    }
    Ok(CatalyzeCrateReport { schema: CATALYZE_SCHEMA_V1, root, cpu, elapsed_ms, compiled, blockers, summary })
}
fn collect_non_test_idents<'a>(toks: &'a [LT], out: &mut BTreeSet<&'a str>) {
    let mut i = 0;
    let mut skip_next_item = false;
    while i < toks.len() {
        if is_sym(toks, i, "#") && is_sym(toks, i + 1, "[") {
            let pe = skip_pair(toks, i + 1, "[", "]");
            let mut has_cfg = false;
            let mut has_test = false;
            for k in (i + 2)..pe.saturating_sub(1) {
                if let Some(w) = id_at(toks, k) {
                    if w == "cfg" {
                        has_cfg = true; }
                    if w == "test" {
                        has_test = true; } } }
            if has_cfg && has_test {
                skip_next_item = true; }
            i = pe;
            continue; }
        if skip_next_item {
            if is_sym(toks, i, "{") {
                i = skip_pair(toks, i, "{", "}");
                skip_next_item = false;
                continue; }
            if is_sym(toks, i, ";") {
                skip_next_item = false; }
            i += 1;
            continue; }
        if let Some(TK::Id(w)) = tk(toks, i) {
            out.insert(w.as_str()); }
        i += 1; } }
fn detect_dead_kernels_preloaded(
    files: &[(String, String)], all_toks: &[Vec<LT>], fns: &[FnRec],
) -> Vec<CheckFinding> {
    let mut findings = Vec::new();
    for (fi, (fpath, _)) in files.iter().enumerate() {
        let base = Path::new(fpath).file_name().and_then(|s| s.to_str()).unwrap_or(fpath);
        if !base.ends_with("_kernels.rs") {
            continue; }
        let mut sibling_ids = BTreeSet::new();
        for (oi, toks) in all_toks.iter().enumerate() {
            if oi != fi {
                collect_non_test_idents(toks, &mut sibling_ids); } }
        for f in fns.iter().filter(|f| f.file_idx == fi && f.vis == 2 && f.self_ty.is_none()) {
            let k = f.short_name.as_str();
            if k.starts_with("run_") || k.starts_with("register_") || k.starts_with("has_") {
                continue; }
            let cands = [
                k.to_string(),
                format!("run_{k}"),
                format!("{k}_batch"),
                format!("run_{k}_batch"),
            ];
            if !cands.iter().any(|c| sibling_ids.contains(c.as_str())) {
                findings.push(CheckFinding {
                    code: "DEAD-KERNEL-01".into(),
                    severity: FindingSeverity::High,
                    file: fpath.clone(),
                    line: f.line,
                    fn_name: f.short_name.clone(),
                    detail: format!(
                        "exported kernel '{k}' in {base} has 0 non-test call sites in sibling crate files"
                    ),
                    fix_hint: format!("Wire '{k}' into a production caller or remove the dead kernel stub"),
                }); } } }
    findings
}
#[must_use]
pub fn detect_dead_kernels(root: &Path, skip: &[String]) -> Vec<CheckFinding> {
    let Ok(files) = load_crate_sources(root, skip, true) else {
        return Vec::new(); };
    let (all_toks, _, col) = collect_crate_items(&files, true);
    detect_dead_kernels_preloaded(&files, &all_toks, &col.fns)
}
fn locate_zero_cc_bin() -> Option<PathBuf> {
    if let Some(p) = env::var_os("ZERO_CC_BIN").map(PathBuf::from) {
        if p.is_file() {
            return Some(p); } }
    if let Ok(exe) = env::current_exe() {
        let mut cur = exe.parent();
        for _ in 0..5 {
            let Some(dir) = cur else { break };
            let cand = dir.join("zero-cc/target/release/zero-cc");
            if cand.is_file() {
                return Some(cand); }
            cur = dir.parent(); } }
    let fallback = PathBuf::from(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../zero-cc/target/release/zero-cc"
    ));
    fallback.is_file().then_some(fallback) }
fn spawn_zero_cc_catalyze(root: &Path) -> Option<CatalyzeCrateReport> {
    if env::var("ZERO_ORACLE_DEPTH")
        .ok()
        .and_then(|v| v.parse::<u32>().ok())
        .unwrap_or(0)
        >= 1
    {
        return None;
    }
    let bin = locate_zero_cc_bin()?;
    let out = Command::new(bin)
        .env("ZERO_ORACLE_DEPTH", "1")
        .arg(root)
        .args(["--catalyze", "--format", "md"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None; }
    let raw = std::str::from_utf8(&out.stdout).ok()?;
    parse_catalyze_json(raw).ok() }
pub fn run_zero_check_checked(
    root: &Path,
    cat: Option<&Path>,
    min_m_obs: Option<u32>,
    cpu: &str,
    cpu_spec: Option<&Path>,
    skip: &[String],
) -> Result<(ZeroCheckReport, i32, usize, usize, usize), String> {
    let t0 = Instant::now();
    let (cpu_prof, all_profs) =
        resolve_cpu_profile(cpu, cpu_spec).map_err(|e| format!("cpu profile error: {e}"))?;
    let lint_opts = LintOptions { exclude_cfg_test: false, audit_external: false };
    let popts = PerfOptions { exclude_cfg_test: true };
    let (zcc_res, all_res) = thread::scope(|s| {
        let h_zcc = s.spawn(|| -> Result<Option<CatalyzeCrateReport>, String> {
            if let Some(p) = cat {
                let raw = fs::read_to_string(p)
                    .map_err(|e| format!("failed reading --catalyze-json {}: {e}", p.display()))?;
                parse_catalyze_json(&raw).map(Some)
            } else {
                Ok(spawn_zero_cc_catalyze(root)) }
        });
        let rest = load_crate_sources(root, skip, false)
            .map_err(|e| format!("source load failed: {e}"))
            .map(|all_files| {
                let subs = crate::common::parallel_map_indexed(&all_files, |_, (p, txt)| {
                    scan_rust_source_with_opts(p, txt, lint_opts)
                });
                let mut lint_r = LintReport::default();
                for sub in subs {
                    lint_r.files_scanned += sub.files_scanned;
                    lint_r.lines_scanned += sub.lines_scanned;
                    lint_r.bytes_scanned += sub.bytes_scanned;
                    lint_r.findings.extend(sub.findings);
                }
                let files: Vec<(String, String)> = all_files
                    .into_iter()
                    .filter(|(p, _)| !Path::new(p).components().any(|c| c.as_os_str() == "tests"))
                    .collect();
                let (all_toks, total_lines, col) = collect_crate_items(&files, true);
                let pre = PreloadedCrate { all_toks, total_lines, col };
                let (cat_r, perf_r, tree_r, dead_r) = thread::scope(|inner| {
                    let h_cat = inner.spawn(|| {
                        catalyze_preloaded(&files, &pre.all_toks, pre.total_lines, &pre.col, &cpu_prof, popts)
                    });
                    let h_perf = inner.spawn(|| analyze_preloaded(&files, &pre, &cpu_prof, &all_profs));
                    let trees = audit_preloaded_decision_trees(
                        &files, &pre.all_toks, &pre.col.fns, DEFAULT_TREE_DEPTH_LIMIT,
                    );
                    let dead = detect_dead_kernels_preloaded(&files, &pre.all_toks, &pre.col.fns);
                    (h_cat.join().expect("catalyze worker"), h_perf.join().expect("perf worker"), trees, dead)
                });
                (lint_r, cat_r, perf_r, tree_r, dead_r)
            });
        let zcc = h_zcc.join().unwrap_or_else(|_| Err("zero-cc worker thread panicked".to_string()));
        (zcc, rest)
    });
    let zcc_opt = zcc_res?;
    let (lint_r, cat_r, perf_r, tree_r, dead_r) = all_res?;
    let safety_errs = lint_r.error_count();
    let mut findings = Vec::new();
    for lf in lint_r.findings.iter().filter(|f| f.severity == Severity::Error) {
        findings.push(CheckFinding {
            code: format!("{:?}", lf.kind), severity: FindingSeverity::High, file: lf.file.clone(),
            line: lf.line, fn_name: String::new(), detail: lf.snippet.clone(),
            fix_hint: "Fix safety lint violation".into(),
        }); }
    for pf in &perf_r.findings {
        let sev = match pf.severity {
            PerfSeverity::High => FindingSeverity::High,
            PerfSeverity::Medium => FindingSeverity::Medium,
            PerfSeverity::Low => FindingSeverity::Low, };
        findings.push(CheckFinding {
            code: pf.rule.code().into(), severity: sev, file: pf.file.clone(), line: pf.line,
            fn_name: pf.fn_name.clone(), detail: pf.detail.clone(), fix_hint: pf.fix.clone(),
        }); }
    for tf in &tree_r {
        findings.push(CheckFinding {
            code: tf.kind.code().into(), severity: FindingSeverity::Medium, file: tf.file.clone(),
            line: tf.peak_line, fn_name: tf.fn_name.clone(),
            detail: format!("branch depth {} exceeds limit {}", tf.max_branch_depth, tf.limit),
            fix_hint: tf.recommendation.clone(),
        }); }
    let dead_cnt = dead_r.len();
    let dead_w: u64 = dead_r.iter().map(|d| {
        cat_r.proven_fn_weights.iter()
            .filter(|(f, nm, _)| f == &d.file && nm == &d.fn_name)
            .map(|(_, _, w)| *w).sum::<u64>()
    }).sum();
    findings.extend(dead_r);
    findings.sort_by(|a, b| {
        a.severity.rank().cmp(&b.severity.rank()).then_with(|| a.code.cmp(&b.code))
            .then_with(|| a.file.cmp(&b.file)).then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });
    let proven_loops = cat_r.proven_fns.saturating_sub(dead_cnt);
    let censored_hot_loops = cat_r.censored_hot_loops;
    let m_obs_permille = weighted_m_obs_permille(
        cat_r.proven_core_weight.saturating_sub(dead_w), cat_r.censored_core_weight,
        proven_loops, censored_hot_loops, );
    let top_censored_loops: Vec<CensoredLoopEntry> = cat_r.censored_entries.iter().take(45)
        .map(|c| CensoredLoopEntry {
            file: c.file.clone(),
            line: c.line,
            broken_line: c.broken_line,
            fn_name: c.fn_name.clone(),
            weight: c.weight,
            blockers: c.blockers.clone(),
            fix_hint: c.fix_hint.clone(),
        }).collect();
    let (lowering_mass_permille, mut hot_blockers) = match zcc_opt {
        Some(zr) => (zr.summary.lowering_mass_permille, zr.blockers),
        None => (0, Vec::new()), };
    let is_neon = cpu_prof.simd.contains("neon");
    let (max_gprs, vnm) = if is_neon { (28usize, "V-regs") } else { (14usize, "YMMs") };
    let opt_lanes = optimal_lanes_for_elem_bytes(cpu_prof.native_pipe_bits, 4);
    let narrow_lanes = (opt_lanes / 2).max(1);
    let spill_fix = format!(
        "narrow loop lanes by 2x ({opt_lanes} -> {narrow_lanes}) via \
         optimal_lanes_for_elem_bytes or split accumulator pass to <= {max_gprs} GPRs / \
         <= {} {vnm}",
        cpu_prof.vec_regs
    );
    for b in &mut hot_blockers {
        if b.error_kind == BlockerErrorKind::RegisterSpill {
            if !b.detail.contains("optimal_lanes_for_elem_bytes") {
                let _ = write!(b.detail, " | fix: {spill_fix}");
            }
            if !b.fix_hint.contains("optimal_lanes_for_elem_bytes") {
                b.fix_hint = spill_fix.clone();
            }
        }
    }
    let mut seen_blockers: BTreeSet<(String, String)> = hot_blockers.iter()
        .map(|b| (b.file.clone(), b.fn_name.clone())).collect();
    for (file, fn_name, line, detail) in cat_r.spill_blockers {
        if seen_blockers.insert((file.clone(), fn_name.clone())) {
            let fix_hint = detail
                .split_once(": ")
                .map_or_else(|| spill_fix.clone(), |(_, rhs)| rhs.to_string());
            hot_blockers.push(BlockerEntry {
                fn_name, file, line, error_kind: BlockerErrorKind::RegisterSpill, detail, fix_hint,
            }); } }
    let dead_set: BTreeSet<(&str, &str)> = findings
        .iter()
        .filter(|f| f.code == "DEAD-KERNEL-01")
        .map(|f| (f.file.as_str(), f.fn_name.as_str()))
        .collect();
    let proven_certs: Vec<ProvenCertEntry> = cat_r
        .proven_cert_rows
        .into_iter()
        .filter(|(file, fn_name, _, _)| {
            let sh = fn_name.rsplit("::").next().unwrap_or(fn_name.as_str());
            !dead_set.contains(&(file.as_str(), sh))
        })
        .map(|(file, fn_name, line, weight)| ProvenCertEntry { file, fn_name, line, weight })
        .collect();
    let rep = ZeroCheckReport {
        schema: CHECK_SCHEMA_V1, root: root.display().to_string(), cpu: cpu_prof.name,
        elapsed_ms: (t0.elapsed().as_micros() as f64) / 1000.0, findings, proven_loops,
        censored_hot_loops, m_obs_permille, lowering_mass_permille, top_censored_loops, hot_blockers,
        proven_certs, };
    let code = check_exit_code(&rep, min_m_obs, safety_errs);
    Ok((rep, code, safety_errs, lint_r.files_scanned, lint_r.lines_scanned)) }
#[must_use]
pub fn run_zero_check(root: &Path, cat: Option<&Path>, min_m_obs: Option<u32>) -> (ZeroCheckReport, i32) {
    match run_zero_check_checked(root, cat, min_m_obs, "auto", None, &[]) {
        Ok((rep, code, _, _, _)) => (rep, code),
        Err(msg) => (
            ZeroCheckReport {
                schema: CHECK_SCHEMA_V1, root: root.display().to_string(), cpu: "auto".into(),
                elapsed_ms: 0.0,
                findings: vec![CheckFinding {
                    code: "IO-ERR".into(), severity: FindingSeverity::High, file: root.display().to_string(),
                    line: 1, fn_name: String::new(), detail: msg,
                    fix_hint: "Verify target path and --catalyze-json input".into(),
                }],
                proven_loops: 0, censored_hot_loops: 0, m_obs_permille: 0, lowering_mass_permille: 0,
                top_censored_loops: Vec::new(), hot_blockers: Vec::new(), proven_certs: Vec::new(), },
            1,
        ), } }
