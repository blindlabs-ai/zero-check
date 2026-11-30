//! Stage III Matzinger Co-Stimulatory `LinterMorphism` Gate (`linter_morphism`).
//!
//! Enforces Polly Matzinger's Danger / Co-Stimulatory Autoimmune Brake over deterministic
//! compiler/linter rewrite descriptors: a rewrite is admitted if and only if it strictly
//! improves verified mass, eliminates hardware spills, or shrinks uncovered dark matter
//! WHILE introducing zero wire-size bloat (`delta_wire_bytes <= 0`) and zero latency
//! regression (`delta_p50_us <= 0`).

use crate::tri_oracle::{BlockerErrorKind, CensoredLoopEntry, CheckFinding, ZeroCheckReport};

/// Canonical rule IDs emitted by `synthesize_linter_morphisms`.
pub const MORPH_RULE_REG_SPILL: u16 = 1;
pub const MORPH_RULE_PERF_BASE: u16 = 100;
pub const MORPH_RULE_TREE_01: u16 = 201;
pub const MORPH_RULE_CENSORED_LOOP: u16 = 300;

/// Typed cost/benefit vector of a candidate source-or-MIR linter rewrite.
#[repr(C, align(32))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinterMorphism {
    pub rule_id: u16,
    pub delta_verified_mass: i64,
    pub delta_spills: i32,
    pub delta_wire_bytes: i32,
    pub delta_p50_us: i32,
}

/// Matzinger Co-Stimulatory Admission Predicate:
/// Requires at least one strict structural gain (`delta_verified_mass > 0`,
/// `delta_spills < 0`, or `dark_after < dark_before`) AND zero autoimmune damage
/// (`delta_wire_bytes <= 0` and `delta_p50_us <= 0`).
/// @domain dark_after: 0..=9223372036854775807
/// @domain dark_before: 0..=9223372036854775807
#[must_use]
pub const fn admit_linter_rewrite(
    m: &LinterMorphism,
    dark_after: u64,
    dark_before: u64,
) -> bool {
    let has_gain = m.delta_verified_mass > 0 || m.delta_spills < 0 || dark_after < dark_before;
    let zero_damage = m.delta_wire_bytes <= 0 && m.delta_p50_us <= 0;
    has_gain && zero_damage
}

/// Map a finding rule code (`PERF-01`..`PERF-10`, `TREE-01`) to its canonical `u16` rule ID.
#[must_use]
pub fn rule_code_to_id(code: &str) -> Option<u16> {
    if code == "TREE-01" {
        return Some(MORPH_RULE_TREE_01);
    }
    let idx = code.strip_prefix("PERF-")?.parse::<u16>().ok()?;
    (1..=10).contains(&idx).then_some(MORPH_RULE_PERF_BASE + idx)
}

/// Human-readable canonical tag for a `LinterMorphism::rule_id`.
#[must_use]
pub const fn morphism_rule_name(rule_id: u16) -> &'static str {
    match rule_id {
        MORPH_RULE_REG_SPILL => "RegisterSpill",
        101 => "PERF-01",
        102 => "PERF-02",
        103 => "PERF-03",
        104 => "PERF-04",
        105 => "PERF-05",
        106 => "PERF-06",
        107 => "PERF-07",
        108 => "PERF-08",
        109 => "PERF-09",
        110 => "PERF-10",
        MORPH_RULE_TREE_01 => "TREE-01",
        MORPH_RULE_CENSORED_LOOP..=331 => "ZC-ELIG-01",
        _ => "UNKNOWN",
    }
}

fn finding_to_morphism(f: &CheckFinding) -> Option<LinterMorphism> {
    let rule_id = rule_code_to_id(&f.code)?;
    let (delta_verified_mass, delta_wire_bytes, delta_p50_us) = match rule_id {
        // Ring-masked L1D DP: shrinks working set and eliminates cache-miss stalls.
        101 => (64, 0, -4),
        // Cache-line struct alignment: zero wire change, fewer split-line loads.
        102 => (16, 0, -1),
        // Scratch-buffer reuse (`&mut Vec` + `.clear()`): eliminates heap alloc in hot loop.
        103 => (32, 0, -3),
        // Const/Barrett reciprocal: replaces runtime `div`/`rem`.
        104 => (48, 0, -2),
        // Acyclic SIMD / flat array layout replacing pointer chase.
        105 => (96, 0, -5),
        // Multi-pass slice fusion into single-pass Mealy machine (`P_scan = 1`).
        110 => (80, 0, -3),
        // Branch-tree flattening (`TREE-01`) into 1D lookup / Q4 gate.
        MORPH_RULE_TREE_01 => (24, 0, -1),
        106..=109 => (20, 0, -1),
        _ => return None,
    };
    Some(LinterMorphism {
        rule_id,
        delta_verified_mass,
        delta_spills: 0,
        delta_wire_bytes,
        delta_p50_us,
    })
}

fn censored_loop_to_morphism(entry: &CensoredLoopEntry) -> LinterMorphism {
    let mut blocker_bits = 0u16;
    let mut p50_gain = 1i32;
    for b in &entry.blockers {
        match b.as_str() {
            "StructFieldIndex" => {
                blocker_bits |= 1;
                p50_gain += 1;
            }
            "EarlyBranch" => {
                blocker_bits |= 2;
                p50_gain += 1;
            }
            "RuntimeDivMod" => {
                blocker_bits |= 4;
                p50_gain += 3;
            }
            "MixedSerialScc" => {
                blocker_bits |= 8;
                p50_gain += 2;
            }
            "HorizontalBallot" => {
                blocker_bits |= 16;
                p50_gain += 2;
            }
            _ => {}
        }
    }
    LinterMorphism {
        rule_id: MORPH_RULE_CENSORED_LOOP + (blocker_bits & 31),
        delta_verified_mass: 128 + i64::from(blocker_bits) * 8,
        delta_spills: 0,
        delta_wire_bytes: 0,
        delta_p50_us: -p50_gain,
    }
}

/// Synthesize deterministic, co-stimulatory `LinterMorphism` descriptors from a `ZeroCheckReport`.
/// Every emitted descriptor satisfies `admit_linter_rewrite` against the report's dark-matter count.
#[must_use]
pub fn synthesize_linter_morphisms(rep: &ZeroCheckReport) -> Vec<LinterMorphism> {
    let mut out = Vec::new();
    let dark_before = (rep.censored_hot_loops + rep.hot_blockers.len()) as u64;

    for blk in &rep.hot_blockers {
        if blk.error_kind == BlockerErrorKind::RegisterSpill {
            let m = LinterMorphism {
                rule_id: MORPH_RULE_REG_SPILL,
                delta_verified_mass: 64,
                delta_spills: -1,
                delta_wire_bytes: 0,
                delta_p50_us: -2,
            };
            if admit_linter_rewrite(&m, dark_before.saturating_sub(1), dark_before) {
                out.push(m);
            }
        }
    }

    for f in &rep.findings {
        if let Some(m) = finding_to_morphism(f) {
            if admit_linter_rewrite(&m, dark_before, dark_before) {
                out.push(m);
            }
        }
    }

    for c in &rep.top_censored_loops {
        let m = censored_loop_to_morphism(c);
        if admit_linter_rewrite(&m, dark_before.saturating_sub(1), dark_before) {
            out.push(m);
        }
    }

    out
}
