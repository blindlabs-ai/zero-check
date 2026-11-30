//! Deterministic Goal-to-Blueprint Synthesis & Source Deviation Auditing for LZ/Entropy Codecs.
use crate::abstract_eval::VerifyError;
use crate::common::is_ident_continue;
use crate::perf_lint::CpuProfile;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
const DP_NODE_BYTES: usize = 16;
const MAX_CORPUS_SAMPLE: usize = 512 * 1024;
const LOG2_LO_A: u64 = 0x8676_6452_3F2C_1600;
const LOG2_LO_B: u64 = 0xF4E8_DCCF_C1B3_A596;
const LOG2_DELTA_M12: u64 = 0x0001_2223_4466_77AA;
const H34_SHIFTS: [(u32, u32); 9] = [
    (11, 13), (11, 14), (11, 15), (12, 13), (12, 14), (12, 15), (13, 13), (13, 14), (13, 15),
];
const P64_SPECS: [(usize, u32); 12] = [
    (16384, 13), (16384, 14), (16384, 15), (32768, 13), (32768, 14), (32768, 15),
    (65536, 13), (65536, 14), (65536, 15), (131072, 13), (131072, 14), (131072, 15),
];
const SKIP_PAIRS: [(u8, u8); 18] = [
    (4, 4), (8, 4), (8, 6), (8, 8), (12, 4), (12, 6), (12, 8), (12, 12),
    (16, 4), (16, 6), (16, 8), (16, 12), (16, 16), (24, 4), (24, 6), (24, 8), (24, 12), (24, 16),
];
crate::define_errors!(pub GoalError {
    Infeasible { profile: String, min_enc_mbps_q8: u32, min_dec_mbps_q8: u32 } => (
        "no feasible LZ blueprint for profile '{}' meeting enc>={} dec>={} (Q8 MB/s)",
        profile, min_enc_mbps_q8, min_dec_mbps_q8
    ),
    ParseError(msg: String) => ("blueprint parse error: {}", msg),
    InvalidGoal(msg: String) => ("invalid codec goal: {}", msg),
});
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodecGoal { pub min_enc_mbps_q8: u32, pub min_dec_mbps_q8: u32, pub cpu_mhz: u32 }
impl CodecGoal {
    #[must_use]
    pub const fn new(min_enc_mbps_q8: u32, min_dec_mbps_q8: u32, cpu_mhz: u32) -> Self {
        Self { min_enc_mbps_q8, min_dec_mbps_q8, cpu_mhz }
    }
}
impl Default for CodecGoal {
    fn default() -> Self { Self { min_enc_mbps_q8: 20 << 8, min_dec_mbps_q8: 200 << 8, cpu_mhz: 3200 } }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CorpusProfile {
    pub sample_bytes: usize, pub h0_bits_q8: u32, pub h1_bits_q8: u32, pub prefix_run_p90: u8,
    pub ws_byte_frac_q8: u16, pub repeat_mass_q12: [u16; 4], pub active_contexts: u16,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ChainKind { DirectTagChain, UntaggedRingU16, BallotIsoTagU16, TaggedRingU32 }
impl ChainKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DirectTagChain => "DirectTagChain", Self::UntaggedRingU16 => "UntaggedRingU16",
            Self::BallotIsoTagU16 => "BallotIsoTagU16", Self::TaggedRingU32 => "TaggedRingU32",
        }
    }
    pub fn from_str_name(s: &str) -> Result<Self, GoalError> {
        match s {
            "DirectTagChain" => Ok(Self::DirectTagChain), "UntaggedRingU16" => Ok(Self::UntaggedRingU16),
            "BallotIsoTagU16" => Ok(Self::BallotIsoTagU16), "TaggedRingU32" => Ok(Self::TaggedRingU32),
            _ => Err(GoalError::ParseError(format!("unknown chain_kind '{s}'"))),
        }
    }
    #[must_use]
    pub const fn slot_bytes(self) -> usize {
        match self {
            Self::DirectTagChain | Self::UntaggedRingU16 | Self::BallotIsoTagU16 => 2,
            Self::TaggedRingU32 => 4,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum OffsetCoding { HalfLog2, PureLog2 }
impl OffsetCoding {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self { Self::HalfLog2 => "HalfLog2", Self::PureLog2 => "PureLog2" }
    }
    pub fn from_str_name(s: &str) -> Result<Self, GoalError> {
        match s {
            "HalfLog2" => Ok(Self::HalfLog2), "PureLog2" => Ok(Self::PureLog2),
            _ => Err(GoalError::ParseError(format!("unknown offset_coding '{s}'"))),
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LzBlueprint {
    pub cpu_name: String, pub ways6: usize, pub lce_lanes: usize,
    pub hash3_buckets: usize, pub hash4_buckets: usize, pub hash6_buckets: usize,
    pub prev6_slots: usize, pub prev4_slots: usize, pub dp_win: usize,
    pub chain_kind: ChainKind, pub max_hops6: u8, pub interior_skip_min: u8,
    pub non_ws_skip_min: u8, pub recal_shift: u8, pub offset_coding: OffsetCoding,
    pub o1_max_top: u8, pub o1_hdr_bits_q4: u8,
}
impl LzBlueprint {
    #[must_use]
    pub const fn dp_bytes(&self) -> usize { dp_bytes_for_win(self.dp_win) }
    #[must_use]
    pub const fn arena_bytes(&self) -> usize {
        arena_bytes_for_layout(
            self.hash3_buckets, self.hash4_buckets, self.hash6_buckets,
            self.ways6, self.prev6_slots, self.chain_kind.slot_bytes(), self.prev4_slots,
        )
    }
    #[must_use]
    pub fn to_json(&self) -> String {
        format!(
            "{{\"cpu\":\"{}\",\"ways6\":{},\"lce_lanes\":{},\"hash3_buckets\":{},\"hash4_buckets\":{},\
            \"hash6_buckets\":{},\"prev6_slots\":{},\"prev4_slots\":{},\"dp_win\":{},\"chain_kind\":\"{}\",\
            \"max_hops6\":{},\"interior_skip_min\":{},\"non_ws_skip_min\":{},\"recal_shift\":{},\
            \"offset_coding\":\"{}\",\"o1_max_top\":{},\"o1_hdr_bits_q4\":{},\
            \"dp_bytes\":{},\"arena_bytes\":{}}}",
            self.cpu_name, self.ways6, self.lce_lanes, self.hash3_buckets, self.hash4_buckets,
            self.hash6_buckets, self.prev6_slots, self.prev4_slots, self.dp_win, self.chain_kind.as_str(),
            self.max_hops6, self.interior_skip_min, self.non_ws_skip_min, self.recal_shift,
            self.offset_coding.as_str(), self.o1_max_top, self.o1_hdr_bits_q4,
            self.dp_bytes(), self.arena_bytes(),
        )
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum GoalDeviationKind {
    L2ArenaOverflow, UntaggedChainLink, InteriorSkipCensorship, SuboptimalOffsetAlphabet, AlphabetCostSkew,
}
impl GoalDeviationKind {
    #[must_use]
    pub const fn code(self) -> &'static str {
        match self {
            Self::L2ArenaOverflow => "GOAL-01", Self::UntaggedChainLink => "GOAL-02",
            Self::InteriorSkipCensorship => "GOAL-03", Self::SuboptimalOffsetAlphabet => "GOAL-04",
            Self::AlphabetCostSkew => "GOAL-05",
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalDeviation {
    pub kind: GoalDeviationKind, pub line: usize, pub detail: String, pub replacement: String,
}
/// @domain dp_win: 1..=65536
#[must_use]
pub const fn dp_bytes_for_win(dp_win: usize) -> usize { dp_win * DP_NODE_BYTES }
/// @domain hash3: 1..=131072
/// @domain hash4: 1..=131072
/// @domain hash6: 1..=131072
/// @domain ways6: 1..=16
/// @domain prev6: 1..=262144
/// @domain prev6_elem: 2..=4
/// @domain prev4: 1..=131072
#[must_use]
pub const fn arena_bytes_for_layout(
    hash3: usize, hash4: usize, hash6: usize, ways6: usize,
    prev6: usize, prev6_elem: usize, prev4: usize,
) -> usize {
    hash3 * 4 + hash4 * 4 + hash6 * ways6 * 4 + prev6 * prev6_elem + prev4 * 2
}
/// @domain cpu_mhz: 100..=10000
/// @domain min_mbps_q8: 1..=262144
#[must_use]
pub const fn cycle_budget_q8(cpu_mhz: u32, min_mbps_q8: u32) -> u64 {
    ((cpu_mhz as u64) * 65536) / (min_mbps_q8 as u64)
}
/// @domain ways6: 1..=16
/// @domain l2_lat: 4..=64
/// @domain is_untagged: 0..=1
#[must_use]
pub const fn false_tag_load_cyc_q8(ways6: usize, l2_lat: u64, is_untagged: u64) -> u64 {
    if is_untagged == 0 { 0 } else { (((ways6 - 1) as u64) * l2_lat * 256) / (ways6 as u64) }
}
/// @domain skip_min: 1..=64
/// @domain prefix_p90: 0..=64
/// @domain repeat_mass: 0..=4096
#[must_use]
pub const fn prefix_censorship_bits_q8(skip_min: u64, prefix_p90: u64, repeat_mass: u64) -> u64 {
    if skip_min >= prefix_p90 { 0 } else { (prefix_p90 - skip_min) * (2048 + repeat_mass * 32) }
}
/// @domain sample_len: 0..=524288
/// @domain hash6_cap: 1..=2097152
/// @domain long_mass: 0..=4096
/// @domain is_direct: 0..=1
#[must_use]
pub const fn bucket_evict_loss_q8(
    sample_len: u64, hash6_cap: u64, long_mass: u64, is_direct: u64,
) -> u64 {
    if is_direct != 0 || sample_len <= hash6_cap || long_mass == 0 { 0 } else {
        let safe_len = if sample_len == 0 { 1 } else { sample_len };
        let evict_q12 = (sample_len.saturating_sub(hash6_cap) * 4096) / safe_len;
        (long_mass * evict_q12 * 48) >> 12
    }
}
/// @domain ways6: 1..=16
/// @domain vec_bits: 64..=512
#[must_use]
pub const fn insert_shift_cyc_q8(ways6: usize, vec_bits: usize) -> u64 {
    if ways6 <= 1 { 3 * 256 }
    else if vec_bits < 128 { (4 + (ways6 as u64) * 2) * 256 }
    else if ways6 <= 4 { 6 * 256 }
    else if ways6 <= 8 { 10 * 256 }
    else { 12 * 256 }
}
/// @domain ws_skip: 1..=64
/// @domain non_ws_skip: 1..=64
/// @domain ws_frac_q8: 0..=256
/// @domain insert_cyc_q8: 256..=16384
#[must_use]
pub const fn gated_skip_cyc_q8(
    ws_skip: u64, non_ws_skip: u64, ws_frac_q8: u64, insert_cyc_q8: u64,
) -> u64 {
    let eff_skip_q8 = ws_frac_q8 * ws_skip + (256 - ws_frac_q8) * non_ws_skip;
    (eff_skip_q8 * 1536) / 256 + (eff_skip_q8 * insert_cyc_q8) / 1024
}
/// Fixed-point Q8 `log2(x)` for `x >= 1` using exact piecewise-linear packed-register table.
/// @domain x: 0..=9223372036854775807
#[must_use]
pub fn log2_q8_u64(x: u64) -> u64 {
    if x <= 1 { return 0; }
    let k = (63 - x.leading_zeros()) as u64;
    let sh_r = k.saturating_sub(8) & 63;
    let sh_l = 8u64.saturating_sub(k) & 7;
    let m = if k >= 8 { x >> sh_r } else { x << sh_l };
    let frac = m.saturating_sub(256);
    let idx = (frac >> 4).min(15);
    let rem = frac & 15;
    let lo_pack: u64 = if idx < 8 { LOG2_LO_A } else { LOG2_LO_B };
    let lo = ((lo_pack as u64) >> ((idx & 7) << 3)) & 255;
    let delta = 12 + (((LOG2_DELTA_M12 as u64) >> (idx << 2)) & 15);
    (k << 8) + lo + ((delta * rem) >> 4)
}
/// @domain total: 0..=524288
const fn p90_threshold(total: u64) -> u64 { (total * 9 + 9) / 10 }
/// @domain acc: 0..=524288
/// @domain cnt: 0..=524288
const fn hist_acc_next(acc: u64, cnt: u32) -> u64 { acc + (cnt as u64) }
/// @domain idx: 0..=63
const fn hist_bin_len(idx: usize) -> u8 { (idx + 1) as u8 }
/// @domain key: 0..=281474976710655
const fn repeat_hash6_slot(key: u64) -> usize {
    (((key.wrapping_mul(0x9E37_79B9_7F4A_7C15)) >> 50) & 16383) as usize
}
/// @domain dist: 0..=524288
const fn repeat_dist_bin(dist: usize) -> usize {
    if dist <= 16_384 { 0 } else if dist <= 32_768 { 1 } else if dist <= 65_536 { 2 } else { 3 }
}
/// @domain hits: 0..=524288
/// @domain denom: 1..=524288
const fn q12_ratio(hits: u64, denom: u64) -> u16 {
    let q = (hits * 4096) / denom;
    if q > 4096 { 4096 } else { q as u16 }
}
/// @domain acc: 0..=4294967296
/// @domain cnt: 0..=524288
/// @domain log2_tot: 0..=4864
/// @domain log2_cnt: 0..=4864
const fn accumulate_entropy_q8(acc: u64, cnt: u64, log2_tot: u64, log2_cnt: u64) -> u64 {
    if cnt == 0 || log2_tot <= log2_cnt { acc } else { acc + cnt * (log2_tot - log2_cnt) }
}
/// @domain ws_bytes: 0..=524288
/// @domain sample_len: 1..=524288
const fn ws_frac_q8_ratio(ws_bytes: u64, sample_len: u64) -> u16 {
    let q = (ws_bytes * 256) / sample_len;
    if q > 256 { 256 } else { q as u16 }
}
/// @domain h0_acc: 0..=4294967296
/// @domain sample_len: 1..=524288
const fn h0_bits_from_acc(h0_acc: u64, sample_len: u64) -> u32 {
    let q = h0_acc / sample_len;
    if q > 2048 { 2048 } else { q as u32 }
}
/// @domain h1_acc: 0..=4294967296
/// @domain pairs: 1..=524288
/// @domain h0_bits_q8: 0..=2048
const fn h1_bits_from_acc(h1_acc: u64, pairs: u64, h0_bits_q8: u64) -> u32 {
    let q = h1_acc / pairs;
    if q > h0_bits_q8 { h0_bits_q8 as u32 } else { q as u32 }
}
/// @domain reach: 0..=16777216
/// @domain m3: 0..=4096
const fn reach_tier_miss_q8(reach: u64, m3: u64) -> u64 {
    if reach < 131_072 { m3 * 36 }
    else if reach < 262_144 { m3 * 18 }
    else if reach < 524_288 { m3 * 8 }
    else { 0 }
}
/// @domain o1_top: 0..=64
/// @domain active: 0..=256
/// @domain n_lit: 0..=65536
/// @domain gain_b: 0..=2048
const fn o1_cost_q8(o1_top: u64, active: u64, n_lit: u64, gain_b: u64) -> u64 {
    let k_used = if o1_top < active { o1_top } else { active };
    let total_o1_gain = n_lit * gain_b;
    let uncaptured = (total_o1_gain * 12 + k_used + 11) / (k_used + 12);
    k_used * (320 * 256) + o1_top * 512 + uncaptured
}
/// @domain arena_bytes: 0..=16777216
/// @domain l2_bytes: 0..=67108864
const fn arena_l2_pct(arena_bytes: usize, l2_bytes: usize) -> usize {
    let denom = if l2_bytes == 0 { 1 } else { l2_bytes };
    (arena_bytes * 100) / denom
}
/// @domain rs: 0..=524288
/// @domain h0_q8: 0..=2048
/// @domain row_bits: 0..=1073741824
/// @domain distinct: 0..=256
const fn is_active_context(rs: u64, h0_q8: u64, row_bits: u64, distinct: u64) -> bool {
    rs >= 32 && rs * h0_q8 > row_bits + distinct * (4 * 256)
}
/// @domain hops: 1..=16
/// @domain l2_lat: 4..=64
/// @domain extra_hop: 0..=16384
/// @domain lce_cyc_q8: 0..=16384
const fn hop_cost_cyc_q8(hops: u64, l2_lat: u64, extra_hop: u64, lce_cyc_q8: u64) -> u64 {
    hops * (l2_lat * 48 + extra_hop + lce_cyc_q8)
}
/// @domain non_ws_skip: 1..=64
/// @domain repeat_tot: 0..=16384
const fn non_ws_censor_bits_q8(non_ws_skip: u64, repeat_tot: u64) -> u64 {
    if repeat_tot > 0 && non_ws_skip < 6 { (6 - non_ws_skip) * (1024 + repeat_tot * 16) } else { 0 }
}
/// @domain lce_cyc_q8: 0..=16384
/// @domain off_dec_q8: 0..=4096
/// @domain o1_top: 0..=64
const fn dec_cost_cyc_q8(lce_cyc_q8: u64, off_dec_q8: u64, o1_top: u64) -> u64 {
    (8 << 8) + lce_cyc_q8 + off_dec_q8 + o1_top * 24
}
/// @domain prev6: 1024..=262144
/// @domain m1: 0..=4096
/// @domain m2: 0..=4096
/// @domain reach_miss: 0..=1048576
const fn prev6_tier_miss_q8(prev6: u64, m1: u64, m2: u64, reach_miss: u64) -> u64 {
    (if prev6 < 32_768 { m1 * 24 } else { 0 }) + (if prev6 < 65_536 { m2 * 28 } else { 0 }) + reach_miss
}
/// @domain b34: 0..=16777216
/// @domain b6: 0..=16777216
/// @domain b64: 0..=16777216
const fn arena_bytes_parts(b34: usize, b6: usize, b64: usize) -> usize { b34 + b6 + b64 }
/// @domain m34: 0..=134217728
/// @domain m6: 0..=134217728
/// @domain m64: 0..=134217728
/// @domain has_mass: 0..=1
const fn arena_unreached_bits_q8(m34: u64, m6: u64, m64: u64, has_mass: u64) -> u64 {
    if has_mass == 0 { 0 } else { (m34 + m6 + m64) * 16 }
}
/// @domain insert_cyc_q8: 0..=65536
/// @domain hop_cyc_q8: 0..=1048576
/// @domain skip_cyc_q8: 0..=1048576
/// @domain tail_cyc_q8: 0..=1048576
const fn enc_cost_cyc_q8(
    insert_cyc_q8: u64, hop_cyc_q8: u64, skip_cyc_q8: u64, tail_cyc_q8: u64,
) -> u64 {
    (36 << 8) + insert_cyc_q8 + hop_cyc_q8 + skip_cyc_q8 + tail_cyc_q8
}
/// @domain tail_bits_q8: 0..=1073741824
/// @domain arena_bits_q8: 0..=17179869184
/// @domain dp_bits_q8: 0..=1073741824
/// @domain censor_bits_q8: 0..=1073741824
const fn blueprint_total_bits_q8(
    tail_bits_q8: u64, arena_bits_q8: u64, dp_bits_q8: u64, censor_bits_q8: u64,
) -> u64 {
    tail_bits_q8 + arena_bits_q8 + dp_bits_q8 + censor_bits_q8
}
/// @domain n_eff: 4096..=65536
/// @domain repeat_tot: 0..=16384
const fn lit_budget_bytes(n_eff: u64, repeat_tot: u64) -> u64 {
    let cap = if repeat_tot > 3072 { 3072 } else { repeat_tot };
    (n_eff * (4096 - cap)) >> 12
}
/// @domain passes: 1..=16
/// @domain n_eff: 4096..=65536
const fn recal_cyc_cost_q8(passes: u64, n_eff: u64) -> u64 { (passes * 8192 * 256) / n_eff }
/// @domain o1_top: 1..=64
/// @domain n_eff: 4096..=65536
const fn cluster_cyc_cost_q8(o1_top: u64, n_eff: u64) -> u64 { (o1_top * o1_top * 64 * 256) / n_eff }
/// @domain lce_lanes: 1..=64
const fn lce_cyc_from_lanes(lce_lanes: u64) -> u64 { (64 / lce_lanes) * 32 }
/// @domain m_tot: 0..=16384
/// @domain ballot_cov: 1..=64
const fn ballot_miss_q8(m_tot: u64, ballot_cov: u64) -> u64 { (m_tot * 4) / ballot_cov }
/// @domain n_eff: 4096..=65536
/// @domain dp_sh: 9..=12
/// @domain repeat_tot: 0..=16384
const fn dp_miss_bits_q8(n_eff: u64, dp_sh: u32, repeat_tot: u64) -> u64 {
    if repeat_tot > 0 { (n_eff >> dp_sh) * 2048 } else { 0 }
}
/// @domain depth: 0..=65536
/// @domain opens: 0..=65536
/// @domain closes: 0..=65536
const fn brace_depth_step(depth: usize, opens: usize, closes: usize) -> usize {
    let up = depth + opens;
    if up > closes { up - closes } else { 0 }
}
#[repr(C, align(64))]
struct RunHistograms { ws: [u32; 64], rep: [u32; 64] }
fn hist_p90(hist: &[u32; 64], total: u32) -> u8 {
    if total == 0 { return 0; }
    let thresh = p90_threshold(total as u64);
    let mut acc = 0u64;
    for (idx, &cnt) in hist.iter().enumerate() {
        acc = hist_acc_next(acc, cnt);
        if acc >= thresh { return hist_bin_len(idx); }
    }
    64
}
fn measure_prefix_run_p90(sample: &[u8]) -> u8 {
    let n = sample.len();
    if n == 0 { return 0; }
    let mut hists = RunHistograms { ws: [0u32; 64], rep: [0u32; 64] };
    let (mut total_lines, mut indented_lines, mut rep_runs, mut rep_bytes) = (0u32, 0u32, 0u32, 0usize);
    let mut i = 0usize;
    while i < n {
        if i == 0 || sample[i - 1] == b'\n' {
            total_lines += 1;
            let ws = sample[i..].iter().take_while(|&&c| matches!(c, b' ' | b'\t')).count();
            if ws > 0 { indented_lines += 1; hists.ws[ws.min(64) - 1] += 1; }
        }
        let b = sample[i];
        let run = sample[i..].iter().take_while(|&&c| c == b).count();
        if run >= 2 { rep_runs += 1; rep_bytes += run; hists.rep[run.min(64) - 1] += 1; }
        i += run;
    }
    let ws_p90 = if indented_lines >= 4 && indented_lines.saturating_mul(8) >= total_lines {
        hist_p90(&hists.ws, indented_lines)
    } else { 0 };
    let rep_p90 = if rep_runs >= 4 && rep_bytes.saturating_mul(20) >= n {
        hist_p90(&hists.rep, rep_runs)
    } else { 0 };
    ws_p90.max(rep_p90)
}
fn hash6_slots_x4(keys: &[u64; 4], mul_blk: &[u64; 2], out_ls: &mut [u64; 4]) {
    let (mul, blk) = (mul_blk[0], mul_blk[1]);
    for j in 0..4 {
        let slot = (keys[j].wrapping_mul(mul) >> 50) & 16383;
        out_ls[j] = if (slot >> 10) == blk { (slot & 1023) | 1024 } else { 0 };
    }
}
/// @domain base: 0..=524288
fn accum_repeat_hits(
    keys: &[u64; 4], prev_keys: &[u64; 4], prev_pos1: &[u32; 4],
    tagged: &[u64; 4], base: usize, out_hit_bin: &mut [u8; 4],
) {
    for j in 0..4 {
        let hit = tagged[j] != 0 && prev_pos1[j] != 0 && prev_keys[j] == keys[j];
        let dist = (base + j + 1).saturating_sub(prev_pos1[j] as usize);
        out_hit_bin[j] = if hit { (repeat_dist_bin(dist) + 1) as u8 } else { 0 };
    }
}
fn measure_repeat_mass_q12(sample: &[u8]) -> [u16; 4] {
    if sample.len() < 7 { return [0; 4]; }
    let positions = sample.len() - 5;
    let mut t_keys = [0u64; 1024];
    let mut t_pos1 = [0u32; 1024];
    let mut hits = [0u64; 4];
    for blk in 0..16usize {
        t_keys.fill(0);
        t_pos1.fill(0);
        let (mul_blk, mut i) = ([0x9E37_79B9_7F4A_7C15u64, blk as u64], 0usize);
        while i + 9 <= sample.len() {
            let keys: [u64; 4] = std::array::from_fn(|j| {
                let w = &sample[i + j..i + j + 6];
                u64::from_le_bytes([w[0], w[1], w[2], w[3], w[4], w[5], 0, 0])
            });
            let mut tagged = [0u64; 4];
            hash6_slots_x4(&keys, &mul_blk, &mut tagged);
            if (tagged[0] | tagged[1] | tagged[2] | tagged[3]) != 0 {
                let (mut prev_keys, mut prev_pos1, mut out_bins) = ([0u64; 4], [0u32; 4], [0u8; 4]);
                for j in 0..4 {
                    let tag = tagged[j];
                    if tag != 0 {
                        let idx = (tag & 1023) as usize;
                        prev_keys[j] = t_keys[idx];
                        prev_pos1[j] = t_pos1[idx];
                        t_keys[idx] = keys[j];
                        t_pos1[idx] = (i + j + 1) as u32;
                    }
                }
                accum_repeat_hits(&keys, &prev_keys, &prev_pos1, &tagged, i, &mut out_bins);
                for b in out_bins {
                    if b != 0 {
                        hits[((b - 1) & 3) as usize] += 1;
                    }
                }
            }
            i += 4;
        }
        for (off, w) in sample[i..].windows(6).enumerate() {
            let key = u64::from_le_bytes([w[0], w[1], w[2], w[3], w[4], w[5], 0, 0]);
            let slot = repeat_hash6_slot(key);
            if (slot >> 10) == blk {
                let ls = slot & 1023;
                let prev_key = t_keys[ls];
                let prev_pos1 = t_pos1[ls];
                if prev_pos1 != 0 && prev_key == key {
                    hits[repeat_dist_bin((i + off + 1).saturating_sub(prev_pos1 as usize))] += 1;
                }
                t_keys[ls] = key;
                t_pos1[ls] = (i + off + 1) as u32;
            }
        }
    }
    let d = positions as u64;
    [q12_ratio(hits[0], d), q12_ratio(hits[1], d), q12_ratio(hits[2], d), q12_ratio(hits[3], d)]
}
fn match_hi_nibble_x16(
    src: &[u8; 16], blk_buf: &[u8; 1], out_lo: &mut [u8; 16], out_hi: &mut [u8; 16],
    out_mask: &mut [u32; 1],
) {
    let (blk, mut mask) = (blk_buf[0], 0u32);
    for j in 0..16 {
        let b = src[j];
        let hi = b >> 4;
        out_lo[j] = b & 15;
        out_hi[j] = hi;
        mask = if hi == blk { mask | (1u32 << j) } else { mask };
    }
    out_mask[0] = mask;
}
fn accum_tile_mask(win: &[u8; 17], lo: &[u8; 16], m: u32, out_slots: &mut [u16; 16]) {
    for lane in 0..16 {
        let active = ((m >> lane) & 1) != 0;
        let lr = (lo[lane] as u16) & 15;
        let nx = win[lane + 1] as u16;
        out_slots[lane] = if active { 0x1000u16 | (lr << 8) | nx } else { 0 };
    }
}
fn scan_nonzero_x16(counts: &[u32; 16], out: &mut [u32; 3]) {
    let (mut mask, mut cnt, mut total) = (0u32, 0u32, 0u32);
    for j in 0..16 {
        let c = counts[j];
        let nz = c != 0;
        mask = if nz { mask | (1u32 << j) } else { mask };
        cnt = if nz { cnt + 1 } else { cnt };
        total = total.wrapping_add(c);
    }
    out[0] = mask; out[1] = cnt; out[2] = total;
}
/// @domain chunk: 0..=524288
/// @domain m: 0..=15
/// @domain log2_r: 0..=4864
/// @domain row_bits: 0..=1073741824
fn accum_row_mask(chunk: &[u32; 4], m: u32, log2_r: u64, mut row_bits: u64) -> u64 {
    for lane in 0..4usize {
        if ((m >> lane) & 1) != 0 {
            let cu = chunk[lane] as u64;
            row_bits = accumulate_entropy_q8(row_bits, cu, log2_r, log2_q8_u64(cu));
        }
    }
    row_bits
}
fn fill_tile_for_blk(
    sample: &[u8], blk: usize, tile: &mut [u32; 4096], row_sum: &mut [u32; 16],
) {
    let (blk_u8, mut i) = ([blk as u8], 0usize);
    while i + 17 <= sample.len() {
        let sc: &[u8; 16] = sample[i..i + 16].try_into().unwrap_or(&[0u8; 16]);
        let (mut lo, mut hi, mut m) = ([0u8; 16], [0u8; 16], [0u32; 1]);
        match_hi_nibble_x16(sc, &blk_u8, &mut lo, &mut hi, &mut m);
        if m[0] != 0 {
            let w17: &[u8; 17] = sample[i..i + 17].try_into().unwrap_or(&[0u8; 17]);
            let mut slots = [0u16; 16];
            accum_tile_mask(w17, &lo, m[0], &mut slots);
            for s in slots {
                if s != 0 {
                    let idx = (s & 0x0FFF) as usize;
                    let lr = (idx >> 8) & 15;
                    tile[idx] += 1;
                    row_sum[lr] += 1;
                }
            }
        }
        i += 16;
    }
    for w in sample[i..].windows(2) {
        let p = w[0] as usize;
        if (p >> 4) == blk {
            let lr = p & 15;
            tile[(lr << 8) | (w[1] as usize)] += 1;
            row_sum[lr] += 1;
        }
    }
}
fn score_tile_rows(tile: &[u32; 4096], row_sum: &[u32; 16], h0_bits_q8: u32) -> (u64, u16) {
    let (mut h1_acc, mut active_contexts) = (0u64, 0u16);
    for (lr, &rs) in row_sum.iter().enumerate() {
        if rs > 0 {
            let log2_r = log2_q8_u64(rs as u64);
            let (mut row_bits, mut distinct) = (0u64, 0u64);
            for blk16 in 0..16usize {
                let base = (lr << 8) + blk16 * 16;
                let chunk: &[u32; 16] = tile[base..base + 16].try_into().unwrap_or(&[0u32; 16]);
                let mut nz = [0u32; 3];
                scan_nonzero_x16(chunk, &mut nz);
                distinct += nz[1] as u64;
                for q in 0..4usize {
                    let c4: &[u32; 4] = chunk[q * 4..q * 4 + 4].try_into().unwrap_or(&[0u32; 4]);
                    row_bits = accum_row_mask(c4, (nz[0] >> (q * 4)) & 15, log2_r, row_bits);
                }
            }
            h1_acc += row_bits;
            if is_active_context(rs as u64, h0_bits_q8 as u64, row_bits, distinct) {
                active_contexts += 1;
            }
        }
    }
    (h1_acc, active_contexts)
}
impl CorpusProfile {
    #[must_use]
    pub fn from_bytes(sample: &[u8]) -> Self {
        let n = sample.len();
        if n == 0 {
            return Self {
                sample_bytes: 0, h0_bits_q8: 0, h1_bits_q8: 0, prefix_run_p90: 0,
                ws_byte_frac_q8: 0, repeat_mass_q12: [0; 4], active_contexts: 0,
            };
        }
        let mut counts = [0u32; 256];
        for &b in sample { counts[b as usize] += 1; }
        let ws_bytes = (counts[b' ' as usize] as u64) + (counts[b'\t' as usize] as u64)
            + (counts[b'\n' as usize] as u64) + (counts[b'\r' as usize] as u64);
        let ws_byte_frac_q8 = ws_frac_q8_ratio(ws_bytes, n as u64);
        let log2_n = log2_q8_u64(n as u64);
        let mut h0_acc = 0u64;
        for c in counts {
            let cu = c as u64;
            h0_acc = accumulate_entropy_q8(h0_acc, cu, log2_n, log2_q8_u64(cu));
        }
        let h0_bits_q8 = h0_bits_from_acc(h0_acc, n as u64);
        if n == 1 {
            return Self {
                sample_bytes: 1, h0_bits_q8, h1_bits_q8: h0_bits_q8, prefix_run_p90: 0,
                ws_byte_frac_q8, repeat_mass_q12: [0; 4], active_contexts: 0,
            };
        }
        let (mut tile, mut row_sum) = ([0u32; 4096], [0u32; 16]);
        let (mut h1_acc, mut active_contexts) = (0u64, 0u16);
        for blk in 0..16usize {
            tile.fill(0);
            row_sum.fill(0);
            fill_tile_for_blk(sample, blk, &mut tile, &mut row_sum);
            let (blk_h1, blk_act) = score_tile_rows(&tile, &row_sum, h0_bits_q8);
            h1_acc += blk_h1;
            active_contexts += blk_act;
        }
        let h1_bits_q8 = h1_bits_from_acc(h1_acc, (n - 1) as u64, h0_bits_q8 as u64);
        Self {
            sample_bytes: n, h0_bits_q8, h1_bits_q8,
            prefix_run_p90: measure_prefix_run_p90(sample), ws_byte_frac_q8,
            repeat_mass_q12: measure_repeat_mass_q12(sample), active_contexts,
        }
    }
    pub fn from_path(path: &Path) -> Result<Self, VerifyError> {
        let mut buf = Vec::new();
        if path.is_file() {
            let bytes = fs::read(path).map_err(|e| VerifyError::Io(format!("{}: {e}", path.display())))?;
            buf.extend_from_slice(&bytes[..bytes.len().min(MAX_CORPUS_SAMPLE)]);
        } else {
            let mut files = Vec::new();
            collect_corpus_files(path, &mut files)?;
            files.sort();
            for fp in files {
                if buf.len() >= MAX_CORPUS_SAMPLE { break; }
                let bytes = fs::read(&fp).map_err(|e| VerifyError::Io(format!("{}: {e}", fp.display())))?;
                buf.extend_from_slice(&bytes[..bytes.len().min(MAX_CORPUS_SAMPLE - buf.len())]);
            }
        }
        Ok(Self::from_bytes(&buf))
    }
}
fn collect_corpus_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), VerifyError> {
    for entry in fs::read_dir(dir).map_err(|e| VerifyError::Io(format!("{}: {e}", dir.display())))? {
        let p = entry.map_err(|e| VerifyError::Io(e.to_string()))?.path();
        let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
        if p.is_dir() {
            if !matches!(name, "target" | ".git") { collect_corpus_files(&p, out)?; }
        } else if p.is_file() {
            out.push(p);
        }
    }
    Ok(())
}
#[derive(Clone, Copy)]
struct ArenaChoice {
    hash3: u32, hash4: u32, hash6: u32, prev6: u32, prev4: u32, bytes: u32, unreached_bits_q8: u64,
}
#[derive(Clone, Copy)]
struct BlueprintSpec {
    ways6: usize, lce_lanes: usize, arena: ArenaChoice, dp_win: usize, chain_kind: ChainKind,
    max_hops6: u8, interior_skip_min: u8, non_ws_skip_min: u8, recal_shift: u8,
    offset_coding: OffsetCoding, o1_max_top: u8, o1_hdr_bits_q4: u8,
}
impl BlueprintSpec {
    fn into_blueprint(self, cpu_name: String) -> LzBlueprint {
        LzBlueprint {
            cpu_name, ways6: self.ways6, lce_lanes: self.lce_lanes,
            hash3_buckets: self.arena.hash3 as usize, hash4_buckets: self.arena.hash4 as usize,
            hash6_buckets: self.arena.hash6 as usize, prev6_slots: self.arena.prev6 as usize,
            prev4_slots: self.arena.prev4 as usize, dp_win: self.dp_win,
            chain_kind: self.chain_kind, max_hops6: self.max_hops6,
            interior_skip_min: self.interior_skip_min, non_ws_skip_min: self.non_ws_skip_min,
            recal_shift: self.recal_shift, offset_coding: self.offset_coding,
            o1_max_top: self.o1_max_top, o1_hdr_bits_q4: self.o1_hdr_bits_q4,
        }
    }
}
#[derive(Clone, Copy)]
struct TailOption {
    recal_shift: u8, off_coding: OffsetCoding, o1_top: u8,
    tail_cyc_q8: u64, dec_cyc_q8: u64, tail_bits_q8: u64,
}
fn best_arena_for_chain(
    ways6: usize, l2_cap: usize, chain: ChainKind, hops: u8, corpus: &CorpusProfile,
) -> Option<ArenaChoice> {
    let m0 = corpus.repeat_mass_q12[0] as u64;
    let m1 = corpus.repeat_mass_q12[1] as u64;
    let m2 = corpus.repeat_mass_q12[2] as u64;
    let m3 = corpus.repeat_mass_q12[3] as u64;
    let m_tot = m0 + m1 + m2 + m3;
    let has_mass = u64::from(m_tot > 0);
    let long_mass = m1 + m2 + m3;
    let sample_u64 = (corpus.sample_bytes as u64).min(MAX_CORPUS_SAMPLE as u64);
    let is_direct = u64::from(matches!(chain, ChainKind::DirectTagChain));
    let slot_b = chain.slot_bytes();
    let eff_hops = match chain {
        ChainKind::UntaggedRingU16 => (hops as usize).div_ceil(ways6.max(1)),
        ChainKind::DirectTagChain => hops as usize,
        ChainKind::BallotIsoTagU16 | ChainKind::TaggedRingU32 => (hops as usize) + (ways6 / 2),
    };
    let ballot_cov = match chain {
        ChainKind::BallotIsoTagU16 | ChainKind::TaggedRingU32 => (hops as u64) + (ways6 as u64),
        ChainKind::DirectTagChain => hops as u64,
        ChainKind::UntaggedRingU16 => (hops as u64).div_ceil((ways6 as u64).max(1)),
    };
    let ballot_miss = ballot_miss_q8(m_tot, ballot_cov.max(1));
    let m_hash6_base = (m_tot * 32768) / (ways6.max(1) as u64);
    let h34_tbl = H34_SHIFTS.map(|(h3_sh, h4_sh)| {
        let (h3, h4) = (1usize << h3_sh, 1usize << h4_sh);
        (h3 as u32, h4 as u32, h3 * 4 + h4 * 4, (m_tot >> (h3_sh - 8)) + (m_tot >> (h4_sh - 10)))
    });
    let h6_tbl = [12u32, 13, 14, 15, 16, 17].map(|h6_sh| {
        let h6 = 1usize << h6_sh;
        let cap = (h6 as u64) * (ways6 as u64);
        let h6_miss = bucket_evict_loss_q8(sample_u64, cap, long_mass, is_direct) + (m_hash6_base >> h6_sh);
        (h6 as u32, h6 * ways6 * 4, h6_miss)
    });
    let p64_tbl = P64_SPECS.map(|(p6, p4_sh)| {
        let p4 = 1usize << p4_sh;
        let reach = p6.saturating_mul(eff_hops.max(1)) as u64;
        let p6_miss = prev6_tier_miss_q8(p6 as u64, m1, m2, reach_tier_miss_q8(reach, m3));
        (p6 as u32, p4 as u32, p6 * slot_b + p4 * 2, p6_miss + ballot_miss + (m_tot >> (p4_sh - 9)))
    });
    let mut best: Option<ArenaChoice> = None;
    for (hash3, hash4, b34, m34) in h34_tbl {
        for (hash6, b6, m6) in h6_tbl {
            for (prev6, prev4, b64, m64) in p64_tbl {
                let bytes = arena_bytes_parts(b34, b6, b64);
                if bytes <= l2_cap {
                    let cand = ArenaChoice {
                        hash3, hash4, hash6, prev6, prev4, bytes: bytes as u32,
                        unreached_bits_q8: arena_unreached_bits_q8(m34, m6, m64, has_mass),
                    };
                    let better = match best {
                        None => true,
                        Some(cur) => {
                            (cand.unreached_bits_q8, cand.bytes, cand.prev6, cand.hash6)
                                < (cur.unreached_bits_q8, cur.bytes, cur.prev6, cur.hash6)
                        }
                    };
                    if better { best = Some(cand); }
                }
            }
        }
    }
    best
}
/// Deterministically synthesize the unique optimal `LzBlueprint` for `(cpu, goal, corpus)`.
pub fn prescribe_lz_blueprint(
    cpu: &CpuProfile, goal: &CodecGoal, corpus: &CorpusProfile,
) -> Result<LzBlueprint, GoalError> {
    if goal.cpu_mhz < 100 || goal.cpu_mhz > 10_000 {
        return Err(GoalError::InvalidGoal(format!("cpu_mhz={} out of 100..=10000", goal.cpu_mhz)));
    }
    let (simd_ways, lce_lanes) = (cpu.optimal_lanes(4), cpu.optimal_lanes(1));
    let (l1_cap, l2_cap) = (cpu.l1d_bytes() / 2, (cpu.l2_bytes() * 31) / 32);
    let enc_cap_q8 = if goal.min_enc_mbps_q8 == 0 {
        u64::MAX
    } else { cycle_budget_q8(goal.cpu_mhz, goal.min_enc_mbps_q8) };
    let dec_cap_q8 = if goal.min_dec_mbps_q8 == 0 {
        u64::MAX
    } else { cycle_budget_q8(goal.cpu_mhz, goal.min_dec_mbps_q8) };
    let l2_lat = if cpu.l2_kib >= 2048 { 16u64 } else if cpu.l2_kib >= 1024 { 14u64 } else { 12u64 };
    let ballot_lat = if cpu.vec_bits >= 256 { 2u64 } else { 3u64 };
    let lce_cyc_q8 = lce_cyc_from_lanes((lce_lanes as u64).max(1));
    let n_eff = (corpus.sample_bytes as u64).max(4096).min(65536);
    let repeat_tot = corpus.repeat_mass_q12.iter().map(|&v| v as u64).sum::<u64>();
    let ws_frac_q8 = (corpus.ws_byte_frac_q8 as u64).min(256);
    let gain_b = corpus.h0_bits_q8.saturating_sub(corpus.h1_bits_q8) as u64;
    let active_ctx = corpus.active_contexts as u64;
    let n_lit = lit_budget_bytes(n_eff, repeat_tot);
    let o1_hdr_q4 = if n_eff <= 32_768 { 72u8 } else { 64u8 };
    let dp_tbl = [9u32, 10, 11, 12].map(|s| (1usize << s, dp_miss_bits_q8(n_eff, s, repeat_tot)));
    let chain_tbl = [
        (1usize, ChainKind::DirectTagChain), (simd_ways, ChainKind::UntaggedRingU16),
        (simd_ways, ChainKind::BallotIsoTagU16), (simd_ways, ChainKind::TaggedRingU32),
    ]
    .map(|(ways6, chain)| {
        let is_untagged = u64::from(matches!(chain, ChainKind::UntaggedRingU16));
        let false_load = false_tag_load_cyc_q8(ways6, l2_lat, is_untagged);
        let insert_cyc_q8 = insert_shift_cyc_q8(ways6, cpu.vec_bits);
        let extra_hop = match chain {
            ChainKind::DirectTagChain => l2_lat * 16, ChainKind::UntaggedRingU16 => false_load,
            ChainKind::BallotIsoTagU16 => ballot_lat * 32, ChainKind::TaggedRingU32 => 96,
        };
        (ways6, chain, insert_cyc_q8, extra_hop)
    });
    let skip_tbl = SKIP_PAIRS.map(|(ws_skip, non_ws_skip)| {
        let censor_bits = if ws_frac_q8 > 0 {
            prefix_censorship_bits_q8(ws_skip as u64, corpus.prefix_run_p90 as u64, repeat_tot)
                + non_ws_censor_bits_q8(non_ws_skip as u64, repeat_tot)
        } else {
            prefix_censorship_bits_q8(non_ws_skip as u64, corpus.prefix_run_p90 as u64, repeat_tot)
        };
        (ws_skip, non_ws_skip, censor_bits)
    });
    let recal_lut = [
        (1u8, recal_cyc_cost_q8(8, n_eff), if repeat_tot > 0 { 512u64 } else { 0 }),
        (2u8, recal_cyc_cost_q8(4, n_eff), if repeat_tot > 0 { 1024u64 } else { 0 }),
        (3u8, recal_cyc_cost_q8(3, n_eff), if repeat_tot > 0 { 1536u64 } else { 0 }),
    ];
    let o1_lut = [8u8, 16, 24, 32, 48].map(|top| {
        (top, cluster_cyc_cost_q8(top as u64, n_eff), o1_cost_q8(top as u64, active_ctx, n_lit, gain_b))
    });
    let off_lut = [
        (OffsetCoding::HalfLog2, 384u64, 40 * 8 * 256u64),
        (OffsetCoding::PureLog2, 128u64, 20 * 8 * 256u64),
    ];
    let tail_lut: Vec<TailOption> = recal_lut.into_iter().flat_map(|(recal_shift, recal_cyc, recal_bits)| {
        off_lut.into_iter().flat_map(move |(off_coding, off_dec, off_bits)| {
            o1_lut.into_iter().filter_map(move |(o1_top, cluster_cyc, o1_bits)| {
                let dec_cyc_q8 = dec_cost_cyc_q8(lce_cyc_q8, off_dec, o1_top as u64);
                (dec_cyc_q8 <= dec_cap_q8).then_some(TailOption {
                    recal_shift, off_coding, o1_top,
                    tail_cyc_q8: recal_cyc + cluster_cyc, dec_cyc_q8,
                    tail_bits_q8: recal_bits + off_bits + o1_bits,
                })
            })
        })
    }).collect();
    let mut best: Option<((u64, u64, u64, usize), BlueprintSpec)> = None;
    for (dp_win, dp_miss_bits) in dp_tbl {
        if dp_bytes_for_win(dp_win) > l1_cap { continue; }
        for (ways6, chain, insert_cyc_q8, chain_extra_hop) in chain_tbl {
            if ways6 <= 1 && !matches!(chain, ChainKind::DirectTagChain) { continue; }
            for hops in [1u8, 2, 4, 6] {
                let Some(arena) = best_arena_for_chain(ways6, l2_cap, chain, hops, corpus) else { continue; };
                let hop_cyc_q8 = hop_cost_cyc_q8(hops as u64, l2_lat, chain_extra_hop, lce_cyc_q8);
                for (ws_skip, non_ws_skip, censor_bits) in skip_tbl {
                    let skip_cyc_q8 = gated_skip_cyc_q8(
                        ws_skip as u64, non_ws_skip as u64, ws_frac_q8, insert_cyc_q8,
                    );
                    for tail in tail_lut.iter().copied() {
                        let enc_cyc_q8 = enc_cost_cyc_q8(
                            insert_cyc_q8, hop_cyc_q8, skip_cyc_q8, tail.tail_cyc_q8,
                        );
                        if enc_cyc_q8 > enc_cap_q8 { continue; }
                        let total_bits_q8 = blueprint_total_bits_q8(
                            tail.tail_bits_q8, arena.unreached_bits_q8, dp_miss_bits, censor_bits,
                        );
                        let key = (total_bits_q8, enc_cyc_q8, tail.dec_cyc_q8, arena.bytes as usize);
                        let better = match best { None => true, Some((b_key, _)) => key < b_key };
                        if better {
                            best = Some((key, BlueprintSpec {
                                ways6, lce_lanes, arena, dp_win, chain_kind: chain, max_hops6: hops,
                                interior_skip_min: ws_skip, non_ws_skip_min: non_ws_skip,
                                recal_shift: tail.recal_shift, offset_coding: tail.off_coding,
                                o1_max_top: tail.o1_top, o1_hdr_bits_q4: o1_hdr_q4,
                            }));
                        }
                    }
                }
            }
        }
    }
    best.map(|(_, spec)| spec.into_blueprint(cpu.name.clone())).ok_or_else(|| GoalError::Infeasible {
        profile: cpu.name.clone(),
        min_enc_mbps_q8: goal.min_enc_mbps_q8, min_dec_mbps_q8: goal.min_dec_mbps_q8,
    })
}
/// Emit a deterministic, `#![forbid(unsafe_code)]`, zero-warning Rust blueprint module.
#[must_use]
pub fn emit_lz_blueprint_rust(bp: &LzBlueprint) -> String {
    format!(
        "#![forbid(unsafe_code)]\n\
         //! Deterministic `zero-check` LZ blueprint for CPU profile `{}`.\n\n\
         pub const BLUEPRINT_CPU: &str = \"{}\";\n\
         pub const WAYS6: usize = {};\npub const LCE_LANES: usize = {};\n\
         pub const HASH3_BUCKETS: usize = {};\npub const HASH4_BUCKETS: usize = {};\n\
         pub const HASH6_BUCKETS: usize = {};\npub const PREV6_SLOTS: usize = {};\n\
         pub const PREV4_SLOTS: usize = {};\npub const DP_WIN: usize = {};\n\
         pub const CHAIN_KIND: &str = \"{}\";\npub const MAX_HOPS6: u8 = {};\n\
         pub const INTERIOR_SKIP_MIN: u8 = {};\npub const NON_WS_SKIP_MIN: u8 = {};\n\
         pub const RECAL_SHIFT: u8 = {};\npub const OFFSET_CODING: &str = \"{}\";\n\
         pub const O1_MAX_TOP: u8 = {};\npub const O1_HDR_BITS_Q4: u8 = {};\n\
         pub const DP_BYTES: usize = {};\npub const ARENA_BYTES: usize = {};\n",
        bp.cpu_name, bp.cpu_name, bp.ways6, bp.lce_lanes, bp.hash3_buckets, bp.hash4_buckets,
        bp.hash6_buckets, bp.prev6_slots, bp.prev4_slots, bp.dp_win, bp.chain_kind.as_str(),
        bp.max_hops6, bp.interior_skip_min, bp.non_ws_skip_min, bp.recal_shift,
        bp.offset_coding.as_str(), bp.o1_max_top, bp.o1_hdr_bits_q4, bp.dp_bytes(), bp.arena_bytes(),
    )
}
fn parse_const_str<'a>(src: &'a str, name: &str) -> Result<&'a str, GoalError> {
    let prefix = format!("pub const {name}: &str = \"");
    for line in src.lines() {
        if let Some(val) = line.trim().strip_prefix(&prefix).and_then(|r| r.strip_suffix("\";")) {
            return Ok(val);
        }
    }
    Err(GoalError::ParseError(format!("missing string const {name}")))
}
fn parse_const_usize(src: &str, name: &str, ty: &str) -> Result<usize, GoalError> {
    let prefix = format!("pub const {name}: {ty} = ");
    for line in src.lines() {
        if let Some(raw) = line.trim().strip_prefix(&prefix).and_then(|r| r.strip_suffix(';')) {
            return raw.trim().replace('_', "").parse::<usize>()
                .map_err(|e| GoalError::ParseError(format!("bad {name}: {e}")));
        }
    }
    Err(GoalError::ParseError(format!("missing numeric const {name}")))
}
/// Deterministically parse an emitted Rust LZ blueprint back into `LzBlueprint`.
pub fn parse_lz_blueprint_rust(src: &str) -> Result<LzBlueprint, GoalError> {
    let u8_of = |name: &str| -> Result<u8, GoalError> {
        let v = parse_const_usize(src, name, "u8")?;
        u8::try_from(v).map_err(|_| GoalError::ParseError(format!("{name} exceeds u8")))
    };
    let bp = LzBlueprint {
        cpu_name: parse_const_str(src, "BLUEPRINT_CPU")?.to_string(),
        ways6: parse_const_usize(src, "WAYS6", "usize")?,
        lce_lanes: parse_const_usize(src, "LCE_LANES", "usize")?,
        hash3_buckets: parse_const_usize(src, "HASH3_BUCKETS", "usize")?,
        hash4_buckets: parse_const_usize(src, "HASH4_BUCKETS", "usize")?,
        hash6_buckets: parse_const_usize(src, "HASH6_BUCKETS", "usize")?,
        prev6_slots: parse_const_usize(src, "PREV6_SLOTS", "usize")?,
        prev4_slots: parse_const_usize(src, "PREV4_SLOTS", "usize")?,
        dp_win: parse_const_usize(src, "DP_WIN", "usize")?,
        chain_kind: ChainKind::from_str_name(parse_const_str(src, "CHAIN_KIND")?)?,
        max_hops6: u8_of("MAX_HOPS6")?, interior_skip_min: u8_of("INTERIOR_SKIP_MIN")?,
        non_ws_skip_min: u8_of("NON_WS_SKIP_MIN")?, recal_shift: u8_of("RECAL_SHIFT")?,
        offset_coding: OffsetCoding::from_str_name(parse_const_str(src, "OFFSET_CODING")?)?,
        o1_max_top: u8_of("O1_MAX_TOP")?, o1_hdr_bits_q4: u8_of("O1_HDR_BITS_Q4")?,
    };
    let pow2_fields = [
        ("WAYS6", bp.ways6), ("HASH3_BUCKETS", bp.hash3_buckets), ("HASH4_BUCKETS", bp.hash4_buckets),
        ("HASH6_BUCKETS", bp.hash6_buckets), ("PREV6_SLOTS", bp.prev6_slots),
        ("PREV4_SLOTS", bp.prev4_slots), ("DP_WIN", bp.dp_win),
    ];
    for (name, v) in pow2_fields {
        if !v.is_power_of_two() {
            return Err(GoalError::ParseError(format!("{name}={v} is not a power of two")));
        }
    }
    if bp.non_ws_skip_min == 0 || bp.non_ws_skip_min > bp.interior_skip_min {
        return Err(GoalError::ParseError(format!(
            "NON_WS_SKIP_MIN={} out of 1..={}", bp.non_ws_skip_min, bp.interior_skip_min
        )));
    }
    Ok(bp)
}
fn parse_first_uint(s: &str) -> Option<usize> {
    s.chars().skip_while(|c| !c.is_ascii_digit()).take_while(|c| c.is_ascii_digit() || *c == '_')
        .filter(|&c| c != '_').collect::<String>().parse().ok()
}
fn contains_ident(line: &str, needle: &str) -> bool {
    let bytes = line.as_bytes();
    line.match_indices(needle).any(|(pos, _)| {
        let before_ok = pos == 0 || bytes.get(pos - 1).is_none_or(|&c| !is_ident_continue(c));
        let after_ok = bytes.get(pos + needle.len()).is_none_or(|&c| !is_ident_continue(c));
        before_ok && after_ok
    })
}
fn is_cost_norm_skew_line(code: &str) -> bool {
    let uses_half_or_wide =
        contains_ident(code, "HALF_LOG2_SLOTS") || contains_ident(code, "NUM_OFF_CODES");
    if !uses_half_or_wide || contains_ident(code, "NUM_LOG2_OFF_CODES") { return false; }
    code.contains("oc_cnt") || code.contains("oc_global") || code.contains("oc_seen")
        || code.contains("off_code_cost") || code.contains("slice_to_q4")
        || code.contains("counts_to_q4") || code.contains("0..HALF_LOG2_SLOTS")
        || contains_ident(code, "CostModelQ4")
}
fn detect_alphabet_cost_skew(src: &str, bp: &LzBlueprint) -> Option<GoalDeviation> {
    if bp.offset_coding != OffsetCoding::PureLog2 || !contains_ident(src, "CostModelQ4") {
        return None;
    }
    let mk_skew = |line: usize| GoalDeviation {
        kind: GoalDeviationKind::AlphabetCostSkew, line,
        detail: "PureLog2 CostModelQ4 normalizes over HALF_LOG2_SLOTS / NUM_OFF_CODES".into(),
        replacement: "normalize CostModelQ4 offset slots over NUM_LOG2_OFF_CODES".into(),
    };
    let has_fn = src.lines().any(|l| {
        let c = l.split("//").next().unwrap_or("").trim();
        c.starts_with("fn ") || c.starts_with("pub fn ") || c.contains(" fn ")
    });
    if !has_fn {
        let has_pure = src.contains("pure_log2: true")
            || contains_ident(src, "PureLog2") || contains_ident(src, "NUM_LOG2_OFF_CODES");
        if has_pure {
            for (line_no, raw) in (1usize..).zip(src.lines()) {
                if is_cost_norm_skew_line(raw.split("//").next().unwrap_or("").trim()) {
                    return Some(mk_skew(line_no));
                }
            }
        }
        return None;
    }
    let (mut in_fn, mut depth) = (false, 0usize);
    let (mut fn_pure_true, mut fn_pure_false, mut fn_uses_log2_n) = (false, false, false);
    let mut fn_skew_line: Option<usize> = None;
    for (line_no, raw) in (1usize..).zip(src.lines()) {
        let code = raw.split("//").next().unwrap_or("").trim();
        if code.is_empty() { continue; }
        let starts_fn = code.starts_with("fn ")
            || code.starts_with("pub fn ") || code.starts_with("pub(crate) fn ");
        if starts_fn && !in_fn {
            in_fn = true; depth = 0; fn_pure_true = false;
            fn_pure_false = false; fn_uses_log2_n = false; fn_skew_line = None;
        }
        if !in_fn { continue; }
        if code.contains("pure_log2: true") || contains_ident(code, "PureLog2") { fn_pure_true = true; }
        if code.contains("pure_log2: false") { fn_pure_false = true; }
        if contains_ident(code, "NUM_LOG2_OFF_CODES") { fn_uses_log2_n = true; }
        if fn_skew_line.is_none() && is_cost_norm_skew_line(code) { fn_skew_line = Some(line_no); }
        let opens = code.matches('{').count();
        let closes = code.matches('}').count();
        depth = brace_depth_step(depth, opens, closes);
        if (opens > 0 || closes > 0) && depth == 0 {
            if let Some(skew_ln) = fn_skew_line {
                if fn_pure_true && !fn_pure_false && !fn_uses_log2_n { return Some(mk_skew(skew_ln)); }
            }
            in_fn = false;
        }
    }
    None
}
/// Deterministically audit Rust codec source against a synthesized `LzBlueprint`.
#[must_use]
pub fn audit_source_against_blueprint(src: &str, bp: &LzBlueprint) -> Vec<GoalDeviation> {
    let mut out = Vec::new();
    let has_ballot_filter = src.contains("ballot") || src.contains("iso_tag") || src.contains("tag_mask");
    let (mut arena_accum, mut arena_first_line) = (0usize, 0usize);
    for (line_no, raw) in (1usize..).zip(src.lines()) {
        let code = raw.split("//").next().unwrap_or("").trim();
        if code.is_empty() { continue; }
        for (pat, elem_b) in [("[u32;", 4usize), ("[u16;", 2usize), ("0u32;", 4usize), ("0u16;", 2usize)] {
            let Some(pos) = code.find(pat) else { continue; };
            let Some(cnt) = parse_first_uint(&code[pos + pat.len()..]) else { continue; };
            let bytes = cnt.saturating_mul(elem_b);
            if bytes >= 4096 {
                if arena_first_line == 0 { arena_first_line = line_no; }
                arena_accum = arena_accum.saturating_add(bytes);
            }
            if bytes >= 4096 && bytes > bp.arena_bytes() {
                out.push(GoalDeviation {
                    kind: GoalDeviationKind::L2ArenaOverflow, line: line_no,
                    detail: format!("ring/table {}B exceeds L2 arena budget {}B", bytes, bp.arena_bytes()),
                    replacement: format!(
                        "const PREV6_SLOTS: usize = {}; // Box<[u16; {}]> ({}B arena)",
                        bp.prev6_slots, bp.prev6_slots, bp.arena_bytes()
                    ),
                });
            }
            if elem_b == 2 && bp.chain_kind == ChainKind::BallotIsoTagU16
                && !has_ballot_filter && (code.contains("prev") || code.contains("chain"))
            {
                out.push(GoalDeviation {
                    kind: GoalDeviationKind::UntaggedChainLink, line: line_no,
                    detail: "u16 chain link declared without SIMD tag-ballot pre-filter".into(),
                    replacement: format!(
                        "let mask = ballot_eq_u32_{}w(tags, cur_tag); // BallotIsoTagU16", bp.ways6
                    ),
                });
            }
        }
        let is_skip_line = contains_ident(code, "INTERIOR_SKIP_MIN")
            || contains_ident(code, "skip_min")
            || (code.contains("mlen >=") && (code.contains("skip") || code.contains("insert")));
        if is_skip_line {
            let rhs_val = code.split_once(">=").or_else(|| code.split_once('='))
                .and_then(|(_, rhs)| parse_first_uint(rhs));
            if let Some(val) = rhs_val.filter(|&v| v > 0 && v < bp.interior_skip_min as usize) {
                out.push(GoalDeviation {
                    kind: GoalDeviationKind::InteriorSkipCensorship, line: line_no,
                    detail: format!("interior skip threshold {} < prescribed {}", val, bp.interior_skip_min),
                    replacement: format!("const INTERIOR_SKIP_MIN: u8 = {};", bp.interior_skip_min),
                });
            }
        }
        let has_half = contains_ident(code, "HalfLog2") || contains_ident(code, "half_log2");
        let has_pure = contains_ident(code, "PureLog2") || contains_ident(code, "pure_log2");
        if bp.offset_coding == OffsetCoding::PureLog2 && has_half {
            out.push(GoalDeviation {
                kind: GoalDeviationKind::SuboptimalOffsetAlphabet, line: line_no,
                detail: "HalfLog2 offset alphabet widens two-part MDL table vs PureLog2".into(),
                replacement: "pub const OFFSET_CODING: &str = \"PureLog2\";".into(),
            });
        } else if bp.offset_coding == OffsetCoding::HalfLog2 && has_pure {
            out.push(GoalDeviation {
                kind: GoalDeviationKind::SuboptimalOffsetAlphabet, line: line_no,
                detail: "PureLog2 offset alphabet deviates from prescribed HalfLog2".into(),
                replacement: "pub const OFFSET_CODING: &str = \"HalfLog2\";".into(),
            });
        }
    }
    if let Some(skew) = detect_alphabet_cost_skew(src, bp) { out.push(skew); }
    if arena_accum > bp.arena_bytes()
        && !out.iter().any(|d| d.kind == GoalDeviationKind::L2ArenaOverflow)
    {
        out.push(GoalDeviation {
            kind: GoalDeviationKind::L2ArenaOverflow, line: arena_first_line.max(1),
            detail: format!("aggregate arena {}B exceeds L2 budget {}B", arena_accum, bp.arena_bytes()),
            replacement: format!(
                "const HASH6_BUCKETS: usize = {}; const PREV6_SLOTS: usize = {};",
                bp.hash6_buckets, bp.prev6_slots
            ),
        });
    }
    out
}
/// Format human-readable `--prescribe-lz` report across one or more CPU profiles.
#[must_use]
pub fn format_prescribe_report(
    target: &str, goal: &CodecGoal, corpus: &CorpusProfile,
    entries: &[(CpuProfile, LzBlueprint, Vec<GoalDeviation>)],
) -> String {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "[PRESCRIBE-LZ] target={} sample={}B h0={:.2}b h1={:.2}b p90_run={} ws_q8={} rep_q12={:?} ctx={} \
         goal=enc>={:.1}MB/s,dec>={:.1}MB/s@{}MHz",
        target, corpus.sample_bytes, (corpus.h0_bits_q8 as f64) / 256.0,
        (corpus.h1_bits_q8 as f64) / 256.0, corpus.prefix_run_p90, corpus.ws_byte_frac_q8,
        corpus.repeat_mass_q12, corpus.active_contexts, (goal.min_enc_mbps_q8 as f64) / 256.0,
        (goal.min_dec_mbps_q8 as f64) / 256.0, goal.cpu_mhz,
    );
    for (cpu, bp, devs) in entries {
        let _ = writeln!(
            s,
            "  [BLUEPRINT] cpu={} l1d={}K l2={}K ways6={} lce={} h3={} h4={} h6={} p6={} p4={} dp={} \
             chain={} hops={} skip>={}/{} recal={} off={} o1_top={} o1_hdr_q4={} arena={}B({}%L2) devs={}",
            cpu.name, cpu.l1d_kib, cpu.l2_kib, bp.ways6, bp.lce_lanes, bp.hash3_buckets,
            bp.hash4_buckets, bp.hash6_buckets, bp.prev6_slots, bp.prev4_slots, bp.dp_win,
            bp.chain_kind.as_str(), bp.max_hops6, bp.interior_skip_min, bp.non_ws_skip_min,
            bp.recal_shift, bp.offset_coding.as_str(), bp.o1_max_top, bp.o1_hdr_bits_q4,
            bp.arena_bytes(), arena_l2_pct(bp.arena_bytes(), cpu.l2_bytes()), devs.len(),
        );
        for d in devs {
            let _ = writeln!(s, "    [{}] L{}: {} | fix: {}", d.kind.code(), d.line, d.detail, d.replacement);
        }
    }
    s
}
/// Format deterministic JSON output for `--prescribe-lz --emit-json`.
#[must_use]
pub fn format_prescribe_json(
    target: &str, goal: &CodecGoal, corpus: &CorpusProfile,
    entries: &[(CpuProfile, LzBlueprint, Vec<GoalDeviation>)],
) -> String {
    let mut rows = Vec::with_capacity(entries.len());
    for (_, bp, devs) in entries {
        let dev_json: Vec<String> = devs.iter().map(|d| format!(
            "{{\"code\":\"{}\",\"line\":{},\"detail\":\"{}\"}}",
            d.kind.code(), d.line, d.detail.replace('"', "\\\"")
        )).collect();
        rows.push(format!("{{\"blueprint\":{},\"deviations\":[{}]}}", bp.to_json(), dev_json.join(",")));
    }
    format!(
        "{{\"target\":\"{}\",\"goal\":{{\"min_enc_mbps_q8\":{},\"min_dec_mbps_q8\":{},\"cpu_mhz\":{}}},\
        \"corpus\":{{\"sample_bytes\":{},\"h0_bits_q8\":{},\"h1_bits_q8\":{},\"prefix_run_p90\":{},\
        \"ws_byte_frac_q8\":{},\"repeat_mass_q12\":[{},{},{},{}],\
        \"active_contexts\":{}}},\"results\":[{}]}}\n",
        target.replace('"', "\\\""), goal.min_enc_mbps_q8, goal.min_dec_mbps_q8, goal.cpu_mhz,
        corpus.sample_bytes, corpus.h0_bits_q8, corpus.h1_bits_q8, corpus.prefix_run_p90,
        corpus.ws_byte_frac_q8, corpus.repeat_mass_q12[0], corpus.repeat_mass_q12[1],
        corpus.repeat_mass_q12[2], corpus.repeat_mass_q12[3], corpus.active_contexts, rows.join(","),
    )
}
