//! Closed-form O(1) 1D L1D/L2 cache-tier partitioning, SIMD lane reduction depths, fixed-point
//! Q4 surprisal gating, pure power-of-two primitives, and control-flow branch-depth auditing.
use crate::abstract_eval::VerifyError;
use crate::goal_prescribe::{log2_q8_u64, CorpusProfile, GoalError};
use crate::perf_lint::{collect_crate_items, line_at, load_crate_sources, sl, CpuProfile, LT, TK};
use std::fmt::Write as _;
use std::path::Path;

/// Tier-0 scalar register move-to-front slot count (4 registers, 0 extra index bits).
pub const TIER0_REG_MTF_SLOTS: usize = 4;
/// Default maximum permitted nested `if`/`match` branch depth inside one function.
pub const DEFAULT_TREE_DEPTH_LIMIT: usize = 3;
const FRAC1_KEYS: [&str; 7] = [
    "tier0_reg_slots", "tier1_l1d_near_slots", "tier1_l1d_dp_win", "tier2_l2_direct_slots",
    "d_ballot", "d_lce", "tau_surprisal_q4",
];

/// Closed-form L1D/L2 power-of-two table capacities, SIMD lane depths, and Q4 surprisal gate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fractal1dPlan {
    pub cpu_name: String,
    pub tier0_reg_slots: usize,
    pub tier1_l1d_near_slots: usize,
    pub tier1_l1d_dp_win: usize,
    pub tier2_l2_direct_slots: usize,
    pub d_ballot: u32,
    pub d_lce: u32,
    pub tau_surprisal_q4: u32,
}
impl Fractal1dPlan {
    pub const fn l1d_dp_bytes(&self) -> usize { self.tier1_l1d_dp_win * 16 }
    pub const fn l2_table_bytes(&self) -> usize { self.tier2_l2_direct_slots * 4 }
    pub const fn ballot_lanes(&self) -> usize { 1usize << (self.d_ballot & 7) }
    pub const fn lce_lanes(&self) -> usize { 1usize << (self.d_lce & 7) }
    pub fn to_json(&self) -> String {
        format!(
            "{{\"cpu\":\"{}\",\"tier0_reg_slots\":{},\"tier1_l1d_near_slots\":{},\
             \"tier1_l1d_dp_win\":{},\"tier2_l2_direct_slots\":{},\"d_ballot\":{},\"d_lce\":{},\
             \"tau_surprisal_q4\":{},\"l1d_dp_bytes\":{},\"l2_table_bytes\":{}}}",
            self.cpu_name, self.tier0_reg_slots, self.tier1_l1d_near_slots, self.tier1_l1d_dp_win,
            self.tier2_l2_direct_slots, self.d_ballot, self.d_lce, self.tau_surprisal_q4,
            self.l1d_dp_bytes(), self.l2_table_bytes(),
        )
    }
}

/// Finding kind emitted by the control-flow branch-depth auditor.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TreeAuditKind { ExcessiveDecisionTreeDepth }
impl TreeAuditKind {
    pub const fn code(self) -> &'static str {
        match self { Self::ExcessiveDecisionTreeDepth => "TREE-01" }
    }
}

/// Control-flow branch-depth finding for one Rust function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeDepthFinding {
    pub kind: TreeAuditKind,
    pub file: String,
    pub fn_name: String,
    pub line: usize,
    pub peak_line: usize,
    pub max_branch_depth: usize,
    pub limit: usize,
    pub recommendation: String,
}

/// Exact leading-bit index `floor(log2(x))` for `x in 1..=67_108_864` via 5 branchless shifts.
/// @domain x: 1..=67108864
pub const fn floor_log2_u64(x: u64) -> u32 {
    let s4 = if x >= (1u64 << 16) { 16u32 } else { 0 };
    let v4 = x >> s4;
    let s3 = if v4 >= (1u64 << 8) { 8u32 } else { 0 };
    let v3 = v4 >> s3;
    let s2 = if v3 >= (1u64 << 4) { 4u32 } else { 0 };
    let v2 = v3 >> s2;
    let s1 = if v2 >= (1u64 << 2) { 2u32 } else { 0 };
    let v1 = v2 >> s1;
    s4 + s3 + s2 + s1 + if v1 >= 2 { 1 } else { 0 }
}
/// O(1) half-cache power-of-two slot sizing: `1 << floor_log2(tier_bytes / (2 * slot_bytes))`.
/// @domain tier_bytes: 64..=16777216
/// @domain slot_bytes: 1..=64
pub const fn fractal_tier_slots(tier_bytes: usize, slot_bytes: usize) -> usize {
    let q = (tier_bytes / (slot_bytes * 2)) as u64;
    if q <= 1 { return 1; }
    let k = floor_log2_u64(q);
    let shift = if k > 24 { 24 } else { k };
    1usize << shift
}
/// Lossless power-of-two partition `(k, r) = (floor_log2(u), u - (1 << k))` for `u >= 1`.
/// @domain u: 1..=16777216
pub const fn pow2_split_u32(u: u32) -> (u32, u32) {
    let k = floor_log2_u64(u as u64);
    let shift = if k > 24 { 24 } else { k };
    (shift, u.saturating_sub(1u32 << shift))
}
/// Lossless inverse of `pow2_split_u32`: `(1 << k) + r`.
/// @domain k: 0..=24
/// @domain r: 0..=16777215
pub const fn pow2_join_u32(k: u32, r: u32) -> u32 { (1u32 << k).wrapping_add(r) }
/// Fixed-point Q4 cumulative surprisal gate `tau_q4` from `h1_bits_q8`, bounded to `[192, 384]`.
/// @domain h1_bits_q8: 0..=2048
pub const fn surprisal_threshold_q4(h1_bits_q8: u32) -> u32 {
    let scaled = (h1_bits_q8 >> 4) * 6;
    if scaled < 192 { 192 } else if scaled > 384 { 384 } else { scaled }
}
/// Deterministic Q4 surprisal skip predicate (`acc_surprisal_q4 >= tau_q4`, branch-free).
/// @domain acc_surprisal_q4: 0..=65535
/// @domain tau_q4: 1..=65535
pub const fn should_skip_by_surprisal_q4(acc_surprisal_q4: u32, tau_q4: u32) -> bool {
    acc_surprisal_q4 >= tau_q4
}

/// Extract 2-bit base-4 crumb (`0..=3`) at masked slot `idx & 15` from a `u32` word.
/// @domain word: 0..=4294967295
/// @domain idx: 0..=4294967295
pub const fn extract_crumb_u32(word: u32, idx: u32) -> u32 { (word >> ((idx & 15) << 1)) & 3 }
/// Extract 4-bit base-16 nibble (`0..=15`) at masked slot `idx & 15` from a `u64` word.
/// @domain word: 0..=9223372036854775807
/// @domain idx: 0..=4294967295
pub const fn extract_nibble_u64(word: u64, idx: u32) -> u64 { (word >> ((idx & 15) << 2)) & 0x0F }
/// Split dual 64-lane bitmasks `(m_lo, m_hi)` into disjoint states `(s1, s2)` (`s1 & s2 == 0`).
/// @domain m_lo: 0..=9223372036854775807
/// @domain m_hi: 0..=9223372036854775807
pub const fn dual_ballot_3state(m_lo: u64, m_hi: u64) -> (u64, u64) { (m_lo & !m_hi, m_lo & m_hi) }
/// Reversible 2-tap integer Haar sub-band forward lift `(x0, x1) -> (avg, diff)`.
/// @domain x0: -1073741824..=1073741823
/// @domain x1: -1073741824..=1073741823
pub const fn haar2_fwd_i32(x0: i32, x1: i32) -> (i32, i32) {
    let diff = x1.wrapping_sub(x0);
    (x0.wrapping_add(diff >> 1), diff)
}
/// Bit-exact integer inverse of `haar2_fwd_i32`: `(avg, diff) -> (x0, x1)`.
/// @domain avg: -1073741824..=1073741823
/// @domain diff: -1073741824..=1073741823
pub const fn haar2_inv_i32(avg: i32, diff: i32) -> (i32, i32) {
    let x0 = avg.wrapping_sub(diff >> 1);
    (x0, x0.wrapping_add(diff))
}
/// Zero-detail Haar-2 pruning predicate: true iff `(d0 | d1) == 0`.
/// @domain d0: -32768..=32767
/// @domain d1: -32768..=32767
pub const fn haar2_zero_detail(d0: i32, d1: i32) -> bool { (d0 | d1) == 0 }

fn match_pair_masks_x4(a: &[u8; 4], b: &[u8; 4], tgt: &[u8; 2], out: &mut [u32; 2]) {
    let (t0, t1, mut m0, mut m1) = (tgt[0], tgt[1], 0u32, 0u32);
    for j in 0..4 {
        let h0 = a[j] == t0;
        let h1 = h0 && b[j] == t1;
        m0 = if h0 { m0 | (1u32 << j) } else { m0 };
        m1 = if h1 { m1 | (1u32 << j) } else { m1 };
    }
    out[0] = m0; out[1] = m1;
}
/// Measure empirical order-1 cumulative fixed-point Q4 surprisal of `run` against `sample`.
pub fn measure_run_surprisal_q4(sample: &[u8], run: &[u8]) -> u32 {
    let Some(&first) = run.first() else { return 0; };
    let c0 = sample.iter().filter(|&&b| b == first).count() as u64;
    let mut acc = (log2_q8_u64(sample.len() as u64 + 1).saturating_sub(log2_q8_u64(c0 + 1)) >> 4) as u32;
    if sample.len() < 2 || run.len() < 2 { return acc; }
    for pair in run.windows(2) {
        let (mut row_cnt, mut pair_cnt, mut i) = (0u64, 0u64, 0usize);
        let tgt = [pair[0], pair[1]];
        while i + 5 <= sample.len() {
            let a: &[u8; 4] = sample[i..i + 4].try_into().unwrap_or(&[0u8; 4]);
            let b: &[u8; 4] = sample[i + 1..i + 5].try_into().unwrap_or(&[0u8; 4]);
            let mut masks = [0u32; 2];
            match_pair_masks_x4(a, b, &tgt, &mut masks);
            row_cnt += u64::from(masks[0].count_ones());
            pair_cnt += u64::from(masks[1].count_ones());
            i += 4;
        }
        for w in sample[i..].windows(2) {
            let hit = u64::from(w[0] == pair[0]);
            row_cnt += hit; pair_cnt += hit & u64::from(w[1] == pair[1]);
        }
        let step = log2_q8_u64(row_cnt + 1).saturating_sub(log2_q8_u64(pair_cnt + 1)) >> 4;
        acc = acc.saturating_add(step as u32);
    }
    acc
}

/// Derive O(1) L1D/L2 power-of-two table capacities, SIMD lane fold depths, and Q4 surprisal gate.
pub fn prescribe_fractal_1d(cpu: &CpuProfile, corpus: &CorpusProfile) -> Fractal1dPlan {
    let (l1d, l2) = (cpu.l1d_bytes().max(64), cpu.l2_bytes().max(64));
    Fractal1dPlan {
        cpu_name: cpu.name.clone(),
        tier0_reg_slots: TIER0_REG_MTF_SLOTS,
        tier1_l1d_near_slots: fractal_tier_slots(l1d, 4),
        tier1_l1d_dp_win: fractal_tier_slots(l1d, 16),
        tier2_l2_direct_slots: fractal_tier_slots(l2, 4),
        d_ballot: floor_log2_u64(cpu.optimal_lanes(4).max(1) as u64),
        d_lce: floor_log2_u64(cpu.optimal_lanes(1).max(1) as u64),
        tau_surprisal_q4: surprisal_threshold_q4(corpus.h1_bits_q8),
    }
}

/// Emit canonical `FRAC1` text representation of a `Fractal1dPlan`.
pub fn emit_frac1(plan: &Fractal1dPlan) -> String {
    format!(
        "FRAC1\ncpu={}\ntier0_reg_slots={}\ntier1_l1d_near_slots={}\ntier1_l1d_dp_win={}\n\
         tier2_l2_direct_slots={}\nd_ballot={}\nd_lce={}\ntau_surprisal_q4={}\n",
        plan.cpu_name, plan.tier0_reg_slots, plan.tier1_l1d_near_slots, plan.tier1_l1d_dp_win,
        plan.tier2_l2_direct_slots, plan.d_ballot, plan.d_lce, plan.tau_surprisal_q4,
    )
}

/// Parse canonical `FRAC1` text back into a validated `Fractal1dPlan` (fail-closed).
pub fn parse_frac1(src: &str) -> Result<Fractal1dPlan, GoalError> {
    let mut lines = src.lines().map(str::trim).filter(|l| !l.is_empty());
    if lines.next() != Some("FRAC1") {
        return Err(GoalError::ParseError("missing FRAC1 header".to_string()));
    }
    let (mut cpu_name, mut nums) = (String::new(), [None::<usize>; 7]);
    for line in lines {
        let Some((k, v)) = line.split_once('=') else {
            return Err(GoalError::ParseError(format!("malformed FRAC1 line '{line}'")));
        };
        if k == "cpu" {
            cpu_name = v.to_string();
        } else if let Some(idx) = FRAC1_KEYS.iter().position(|&key| key == k) {
            let val = v.parse::<usize>().map_err(|_| GoalError::ParseError(format!("invalid FRAC1 {k}='{v}'")))?;
            nums[idx] = Some(val);
        } else {
            return Err(GoalError::ParseError(format!("unknown FRAC1 key '{k}'")));
        }
    }
    if cpu_name.is_empty() { return Err(GoalError::ParseError("missing FRAC1 key 'cpu'".to_string())); }
    let mut v = [0usize; 7];
    for i in 0..7 {
        v[i] = nums[i].ok_or_else(|| GoalError::ParseError(format!("missing FRAC1 key '{}'", FRAC1_KEYS[i])))?;
    }
    let bad = !v[0..4].iter().all(|x| x.is_power_of_two())
        || v[4] > 6 || v[5] > 6 || v[6] == 0 || v[6] > u32::MAX as usize;
    if bad { return Err(GoalError::ParseError("FRAC1 invariant violation".to_string())); }
    Ok(Fractal1dPlan {
        cpu_name, tier0_reg_slots: v[0], tier1_l1d_near_slots: v[1], tier1_l1d_dp_win: v[2],
        tier2_l2_direct_slots: v[3], d_ballot: v[4] as u32, d_lce: v[5] as u32, tau_surprisal_q4: v[6] as u32,
    })
}

fn measure_branch_depth(toks: &[LT], body: (usize, usize)) -> (usize, usize) {
    let mut scopes: Vec<bool> = Vec::new();
    let (mut cur, mut max_d, mut peak) = (0usize, 0usize, line_at(toks, body.0, 1));
    let (mut pending, mut parens) = (false, 0usize);
    for tok in sl(toks, body.0, body.1) {
        match &tok.k {
            TK::Id(w) if w == "if" || w == "match" || w == "else" => pending = true,
            TK::Sym("(") | TK::Sym("[") => parens += 1,
            TK::Sym(")") | TK::Sym("]") => parens = parens.saturating_sub(1),
            TK::Sym("=>") | TK::Sym(";") => pending = false,
            TK::Sym("{") => {
                let is_branch = pending && parens == 0;
                pending = false;
                scopes.push(is_branch);
                cur += usize::from(is_branch);
                if cur > max_d {
                    max_d = cur;
                    peak = tok.line;
                }
            }
            TK::Sym("}") => {
                pending = false;
                cur = cur.saturating_sub(usize::from(scopes.pop().unwrap_or(false)));
            }
            _ => {}
        }
    }
    (max_d, peak)
}

pub(crate) fn audit_preloaded_decision_trees(
    files: &[(String, String)], all_toks: &[Vec<LT>], fns: &[crate::perf_lint::FnRec], limit: usize,
) -> Vec<TreeDepthFinding> {
    let mut findings = Vec::new();
    for f in fns {
        let Some(toks) = all_toks.get(f.file_idx) else { continue; };
        let (max_branch_depth, peak_line) = measure_branch_depth(toks, f.body);
        if max_branch_depth <= limit { continue; }
        let file = files.get(f.file_idx).map_or("", |x| x.0.as_str()).to_string();
        let recommendation = format!(
            "collapse depth-{max_branch_depth} branch tree in `{}` to <= {limit} via 1D \
             power-of-two table, fixed-point Q4 gate, or flat const lookup table",
            f.full_name,
        );
        findings.push(TreeDepthFinding {
            kind: TreeAuditKind::ExcessiveDecisionTreeDepth, file, fn_name: f.full_name.as_str().into(),
            line: f.line, peak_line, max_branch_depth, limit, recommendation,
        });
    }
    findings
}
fn audit_files_decision_trees(files: &[(String, String)], excl: bool, limit: usize) -> Vec<TreeDepthFinding> {
    let (all_toks, _, col) = collect_crate_items(files, excl);
    audit_preloaded_decision_trees(files, &all_toks, &col.fns, limit)
}
/// Audit nested `if`/`match` branch depth in one Rust source string.
pub fn audit_decision_tree_depth(file: &str, src: &str, limit: usize) -> Vec<TreeDepthFinding> {
    audit_files_decision_trees(&[(file.to_string(), src.to_string())], false, limit)
}
/// Audit nested `if`/`match` branch depth across a Rust file or crate directory.
pub fn audit_crate_decision_trees(
    path: &Path, skip: &[String], exclude_cfg_test: bool, limit: usize,
) -> Result<Vec<TreeDepthFinding>, VerifyError> {
    let files = load_crate_sources(path, skip, exclude_cfg_test)?;
    Ok(audit_files_decision_trees(&files, exclude_cfg_test, limit))
}

/// Format a human-readable `--fractal-prescribe` report across CPU profiles and branch findings.
pub fn format_fractal_report(
    target: &str, corpus: &CorpusProfile, plans: &[Fractal1dPlan],
    findings: &[TreeDepthFinding], limit: usize,
) -> String {
    let mut s = format!(
        "[FRACTAL-PRESCRIBE] target={target} sample={}B h0={:.2}b h1={:.2}b tree_limit={limit} findings={}\n",
        corpus.sample_bytes, corpus.h0_bits_q8 as f64 / 256.0, corpus.h1_bits_q8 as f64 / 256.0, findings.len(),
    );
    for p in plans {
        let _ = writeln!(
            s,
            "[FRAC1] cpu={} reg={} l1d_near={} l1d_dp={}({}KiB) l2_direct={}({}KiB) \
             d_ballot={}({}L) d_lce={}({}L) tau_q4={}",
            p.cpu_name, p.tier0_reg_slots, p.tier1_l1d_near_slots, p.tier1_l1d_dp_win,
            p.l1d_dp_bytes() / 1024, p.tier2_l2_direct_slots, p.l2_table_bytes() / 1024,
            p.d_ballot, p.ballot_lanes(), p.d_lce, p.lce_lanes(), p.tau_surprisal_q4,
        );
    }
    for f in findings {
        let _ = writeln!(
            s, "  {} {}:{}:{} fn={} depth={} limit={} -- {}",
            f.kind.code(), f.file, f.line, f.peak_line, f.fn_name, f.max_branch_depth, f.limit, f.recommendation,
        );
    }
    s
}
/// Format a JSON `--fractal-prescribe --emit-json` report.
pub fn format_fractal_json(
    target: &str, corpus: &CorpusProfile, plans: &[Fractal1dPlan],
    findings: &[TreeDepthFinding], limit: usize,
) -> String {
    let plans_json = plans.iter().map(Fractal1dPlan::to_json).collect::<Vec<_>>().join(",");
    let mut finds = Vec::with_capacity(findings.len());
    for f in findings {
        finds.push(format!(
            "{{\"code\":\"{}\",\"file\":\"{}\",\"fn\":\"{}\",\"line\":{},\"peak_line\":{},\"depth\":{},\"limit\":{}}}",
            f.kind.code(), f.file, f.fn_name, f.line, f.peak_line, f.max_branch_depth, f.limit,
        ));
    }
    format!(
        "{{\"target\":\"{target}\",\"sample_bytes\":{},\"h1_bits_q8\":{},\"tree_limit\":{limit},\
         \"plans\":[{plans_json}],\"tree_findings\":[{}]}}\n",
        corpus.sample_bytes, corpus.h1_bits_q8, finds.join(","),
    )
}
