#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use zero_check::{
    all_supported_cpu_specs, audit_crate_decision_trees, audit_decision_tree_depth,
    dual_ballot_3state, emit_frac1, extract_crumb_u32, extract_nibble_u64, floor_log2_u64,
    format_fractal_json, format_fractal_report, fractal_tier_slots, haar2_fwd_i32, haar2_inv_i32,
    haar2_zero_detail, measure_run_surprisal_q4, parse_frac1, pow2_join_u32, pow2_split_u32,
    prescribe_fractal_1d, prescribe_lz_blueprint, should_skip_by_surprisal_q4,
    surprisal_threshold_q4, verify_rust_functions, ArchProfile, CodecGoal, CorpusProfile,
    GoalError, RefineConfig, TreeAuditKind, DEFAULT_TREE_DEPTH_LIMIT, TIER0_REG_MTF_SLOTS,
};

fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn synthetic_indented_rust_corpus() -> Vec<u8> {
    let mut s = String::with_capacity(48_000);
    for tpl in 0..96 {
        let tag = format!("k{tpl:03}");
        s.push_str(&format!("pub fn kernel_{tag}(src: &[u8], dst: &mut [u8]) -> usize {{\n"));
        s.push_str(&format!("    let mut acc_{tag} = {tpl}usize;\n"));
        s.push_str("    for idx in 0..src.len().min(dst.len()) {\n");
        s.push_str("        if src[idx] != 0 {\n");
        s.push_str(&format!(
            "            dst[idx] = src[idx].wrapping_add({}u8);\n",
            (tpl % 17) + 1
        ));
        s.push_str(&format!("            acc_{tag} = acc_{tag}.wrapping_add(dst[idx] as usize);\n"));
        s.push_str("        }\n");
        s.push_str("    }\n");
        s.push_str(&format!("    acc_{tag}\n"));
        s.push_str("}\n");
    }
    s.into_bytes()
}

fn synthetic_zero_padded_binary() -> Vec<u8> {
    let mut out = Vec::with_capacity(24_576);
    let mut rng = 0x5EED_C0DE_1234_5678u64;
    for blk in 0..256 {
        out.extend_from_slice(&[0u8; 64]);
        let mut word = splitmix64_next(&mut rng) ^ (blk as u64);
        for _ in 0..4 {
            out.extend_from_slice(&word.to_le_bytes());
            word = splitmix64_next(&mut rng);
        }
    }
    out
}

#[test]
fn all_13_cpus_cache_bounds_simd_depths_and_lz_blueprint_parity() {
    let cpus = all_supported_cpu_specs().expect("all 13 CPU profiles");
    assert_eq!(cpus.len(), 13);
    let corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());
    let goal = CodecGoal::default();

    let mut zen2_l2 = 0usize;
    let mut zen4_l2 = 0usize;
    for cpu in &cpus {
        let plan = prescribe_fractal_1d(cpu, &corpus);
        assert_eq!(plan, prescribe_fractal_1d(cpu, &corpus), "O(1) prescription must be idempotent");
        assert_eq!(plan.cpu_name, cpu.name);
        assert_eq!(plan.tier0_reg_slots, TIER0_REG_MTF_SLOTS);
        assert!(plan.tier0_reg_slots.is_power_of_two());
        assert!(plan.tier1_l1d_near_slots.is_power_of_two());
        assert!(plan.tier1_l1d_dp_win.is_power_of_two());
        assert!(plan.tier2_l2_direct_slots.is_power_of_two());

        // Half-cache residency envelope for 64 B cache lines on commodity L1D/L2 silicon.
        assert!(plan.tier1_l1d_near_slots * 4 <= cpu.l1d_bytes() / 2);
        assert!(plan.l1d_dp_bytes() <= cpu.l1d_bytes() / 2);
        assert!(plan.l2_table_bytes() <= cpu.l2_bytes() / 2);

        // Exact SIMD register lane reduction depths for u32 ballot and u8 LCE vectors.
        assert_eq!(1usize << plan.d_ballot, cpu.optimal_lanes(4));
        assert_eq!(plan.ballot_lanes(), cpu.optimal_lanes(4));
        assert_eq!(1usize << plan.d_lce, cpu.optimal_lanes(1));
        assert_eq!(plan.lce_lanes(), cpu.optimal_lanes(1));

        // Cross-check against full LzBlueprint prescription on the same CPU profile.
        let bp = prescribe_lz_blueprint(cpu, &goal, &corpus).expect("LzBlueprint feasible");
        assert_eq!(plan.lce_lanes(), bp.lce_lanes);
        assert!(bp.dp_bytes() <= cpu.l1d_bytes() / 2);
        assert!(bp.arena_bytes() <= (cpu.l2_bytes() * 31) / 32);
        if cpu.name == "zen2_rome" {
            assert_eq!(plan.tier2_l2_direct_slots, 65_536);
            assert_eq!(plan.l2_table_bytes(), 256 * 1024);
            zen2_l2 = plan.tier2_l2_direct_slots;
        }
        if cpu.name == "zen4_genoa" {
            assert_eq!(plan.tier2_l2_direct_slots, 131_072);
            assert_eq!(plan.l2_table_bytes(), 512 * 1024);
            zen4_l2 = plan.tier2_l2_direct_slots;
        }

        // Canonical FRAC1 text roundtrip and idempotence.
        let text = emit_frac1(&plan);
        let parsed = parse_frac1(&text).expect("valid FRAC1 roundtrip");
        assert_eq!(parsed, plan);
        assert_eq!(emit_frac1(&parsed), text);
    }
    assert_eq!(zen2_l2, 65_536);
    assert_eq!(zen4_l2, 131_072);
    assert_ne!(zen2_l2, zen4_l2);
}

#[test]
fn frac1_parse_fails_closed_on_malformed_or_out_of_invariant_text() {
    let cpus = all_supported_cpu_specs().expect("cpu specs");
    let zen2 = cpus.iter().find(|c| c.name == "zen2_rome").expect("zen2_rome");
    let corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());
    let plan = prescribe_fractal_1d(zen2, &corpus);
    let valid = emit_frac1(&plan);
    assert!(parse_frac1(&valid).is_ok());

    let bad_cases = [
        valid.replacen("FRAC1\n", "", 1),
        format!("{valid}malformed_no_equals\n"),
        format!("{valid}extra_key=42\n"),
        valid.replace(&format!("tau_surprisal_q4={}", plan.tau_surprisal_q4), "tau_surprisal_q4=0"),
        valid.replace("tier2_l2_direct_slots=65536", "tier2_l2_direct_slots=65535"),
        valid.replace(&format!("d_ballot={}", plan.d_ballot), "d_ballot=7"),
        valid.replace(&format!("d_lce={}", plan.d_lce), "d_lce=7"),
        valid.replace("tier0_reg_slots=4", "tier0_reg_slots=abc"),
        valid.replace("cpu=zen2_rome", "cpu="),
        "FRAC1\ncpu=zen2_rome\n".to_string(),
    ];
    for bad in &bad_cases {
        let res = parse_frac1(bad);
        assert!(
            matches!(res, Err(GoalError::ParseError(_))),
            "expected fail-closed ParseError for:\n{bad}"
        );
    }
}

#[test]
fn cumulative_q4_surprisal_gate_separates_runs_with_zero_ascii_literals() {
    // Source-scan law: src/fractal_1d.rs must contain zero hardcoded ASCII whitespace literals.
    let src_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/fractal_1d.rs");
    let src = fs::read_to_string(&src_path).expect("read src/fractal_1d.rs");
    let forbidden_literals = [
        "b' '", "' '", "b'\\t'", "'\\t'", "b'\\n'", "'\\n'", "b'\\r'", "'\\r'",
        "0x20", "0x09", "0x0a", "0x0d", "is_ascii_whitespace",
    ];
    for lit in &forbidden_literals {
        assert!(
            !src.contains(lit),
            "src/fractal_1d.rs must not contain ASCII whitespace literal `{lit}`"
        );
    }

    // Indented Rust corpus: 12-space low-entropy run vs 12-byte high-entropy identifier run.
    let rust_bytes = synthetic_indented_rust_corpus();
    let rust_corpus = CorpusProfile::from_bytes(&rust_bytes);
    let tau_rust = surprisal_threshold_q4(rust_corpus.h1_bits_q8);
    assert!((192..=384).contains(&tau_rust));

    let low_run = b"            ";
    let high_run = b"kernel_q9z7x";
    let low_q4 = measure_run_surprisal_q4(&rust_bytes, low_run);
    let high_q4 = measure_run_surprisal_q4(&rust_bytes, high_run);
    assert!(low_q4 < tau_rust, "expected low_q4={low_q4} < tau={tau_rust}");
    assert!(high_q4 >= tau_rust, "expected high_q4={high_q4} >= tau={tau_rust}");
    let skip_low = should_skip_by_surprisal_q4(low_q4, tau_rust);
    let skip_high = should_skip_by_surprisal_q4(high_q4, tau_rust);
    assert!(!skip_low);
    assert!(skip_high);
    assert_ne!(skip_low, skip_high);

    // Zero-padded binary corpus: 12-byte zero run vs 12-byte high-entropy binary run.
    let bin_bytes = synthetic_zero_padded_binary();
    let bin_corpus = CorpusProfile::from_bytes(&bin_bytes);
    let tau_bin = surprisal_threshold_q4(bin_corpus.h1_bits_q8);
    let zero_q4 = measure_run_surprisal_q4(&bin_bytes, &[0u8; 12]);
    let rand_q4 = measure_run_surprisal_q4(
        &bin_bytes,
        &[0xA1, 0x3F, 0x9C, 0x52, 0xE4, 0x17, 0x8B, 0x60, 0xD3, 0x4E, 0x79, 0x2C],
    );
    assert!(zero_q4 < tau_bin, "expected zero_q4={zero_q4} < tau_bin={tau_bin}");
    assert!(rand_q4 >= tau_bin, "expected rand_q4={rand_q4} >= tau_bin={tau_bin}");
    assert_ne!(
        should_skip_by_surprisal_q4(zero_q4, tau_bin),
        should_skip_by_surprisal_q4(rand_q4, tau_bin),
    );
}

#[test]
fn tree01_auditor_flags_nested_if_allows_flat_ladder_and_self_audits_clean() {
    let deep_src = r#"
pub fn deep_nested(x: u32) -> u32 {
    if x > 1 {
        if x > 2 {
            if x > 3 {
                if x > 4 {
                    if x > 5 {
                        if x > 6 {
                            if x > 7 {
                                if x > 8 {
                                    return 8;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    0
}
"#;
    let flat_src = r#"
pub fn flat_ladder(x: u32) -> u32 {
    if x == 1 {
        10
    } else if x == 2 {
        20
    } else if x == 3 {
        30
    } else if x == 4 {
        40
    } else if x == 5 {
        50
    } else if x == 6 {
        60
    } else if x == 7 {
        70
    } else {
        80
    }
}
"#;
    let deep_findings = audit_decision_tree_depth("deep.rs", deep_src, DEFAULT_TREE_DEPTH_LIMIT);
    assert_eq!(deep_findings.len(), 1);
    assert_eq!(deep_findings[0].kind, TreeAuditKind::ExcessiveDecisionTreeDepth);
    assert_eq!(deep_findings[0].kind.code(), "TREE-01");
    assert_eq!(deep_findings[0].max_branch_depth, 8);
    assert_eq!(deep_findings[0].limit, DEFAULT_TREE_DEPTH_LIMIT);

    let flat_at_limit = audit_decision_tree_depth("flat.rs", flat_src, 1);
    assert!(flat_at_limit.is_empty(), "flat else-if ladder must stay at depth 1");
    let flat_at_zero = audit_decision_tree_depth("flat.rs", flat_src, 0);
    assert_eq!(flat_at_zero.len(), 1);
    assert_eq!(flat_at_zero[0].max_branch_depth, 1);
    assert_ne!(deep_findings[0].max_branch_depth, flat_at_zero[0].max_branch_depth);

    // Self-audit src/fractal_1d.rs at strict limit=2: must yield 0 findings.
    let src_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/fractal_1d.rs");
    let self_findings = audit_crate_decision_trees(&src_path, &[], false, 2).expect("self audit");
    assert!(
        self_findings.is_empty(),
        "src/fractal_1d.rs must have max_branch_depth <= 2, found: {self_findings:?}"
    );
}

#[test]
fn pow2_base4_crumb_base16_nibble_dual_ballot_and_source_guard() {
    // Source-scan guard: src/fractal_1d.rs contains zero legacy non-power-of-two tokens.
    let src_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/fractal_1d.rs");
    let src = fs::read_to_string(&src_path).expect("read src/fractal_1d.rs");
    let forbidden = [
        concat!("0x", "AAAB"),
        concat!("div", "3"),
        concat!("tr", "it"),
        concat!("subband", "3"),
    ];
    for tok in &forbidden {
        assert!(!src.contains(tok), "src/fractal_1d.rs must not contain `{tok}`");
    }

    // Exhaustive 2-bit crumb extraction on single-slot patterns + wraparound index masking.
    for slot in 0u32..16 {
        for v in 0u32..4 {
            let word = v << (slot * 2);
            assert_eq!(extract_crumb_u32(word, slot), v);
            assert_eq!(extract_crumb_u32(word, slot + 16), v);
            assert_eq!(extract_crumb_u32(word, slot + 160), v);
        }
    }
    // Exhaustive 4-bit nibble extraction on single-slot patterns + wraparound index masking.
    for slot in 0u32..16 {
        for v in 0u64..16 {
            let word = v << (slot * 4);
            assert_eq!(extract_nibble_u64(word, slot), v);
            assert_eq!(extract_nibble_u64(word, slot + 16), v);
            assert_eq!(extract_nibble_u64(word, slot + 256), v);
        }
    }

    // SplitMix64 reconstruction + counterfactual knockouts for base-4 crumbs and base-16 nibbles.
    let mut rng = 0x9E37_79B9_7F4A_7C15u64;
    for _ in 0..4_096 {
        let w64 = splitmix64_next(&mut rng);
        let w32 = w64 as u32;
        let mut rebuilt32 = 0u32;
        let mut rebuilt64 = 0u64;
        for idx in 0u32..16 {
            let c = extract_crumb_u32(w32, idx);
            assert!(c <= 3);
            rebuilt32 |= c << (idx * 2);
            let n = extract_nibble_u64(w64, idx);
            assert!(n <= 0x0F);
            rebuilt64 |= n << (idx * 4);
        }
        assert_eq!(rebuilt32, w32);
        assert_eq!(rebuilt64, w64);
        let slot = (w32 >> 28) & 15;
        assert_ne!(
            extract_crumb_u32(w32, slot),
            extract_crumb_u32(w32 ^ (1u32 << (slot * 2)), slot),
        );
        assert_ne!(
            extract_nibble_u64(w64, slot),
            extract_nibble_u64(w64 ^ (1u64 << (slot * 4)), slot),
        );
    }

    // Exhaustive 2-bit truth table + SplitMix64 64-lane disjointness for dual_ballot_3state.
    assert_eq!(dual_ballot_3state(0, 0), (0, 0));
    assert_eq!(dual_ballot_3state(0, 1), (0, 0));
    assert_eq!(dual_ballot_3state(1, 0), (1, 0));
    assert_eq!(dual_ballot_3state(1, 1), (0, 1));
    assert_ne!(dual_ballot_3state(1, 0), dual_ballot_3state(1, 1));
    for _ in 0..4_096 {
        let m_lo = splitmix64_next(&mut rng);
        let m_hi = splitmix64_next(&mut rng);
        let (s1, s2) = dual_ballot_3state(m_lo, m_hi);
        assert_eq!(s1 & s2, 0, "states must be bit-disjoint");
        assert_eq!(s1 | s2, m_lo, "active states must partition m_lo");
        assert_eq!(s2, m_lo & m_hi);
        if m_lo != 0 {
            assert_ne!(dual_ballot_3state(m_lo, m_hi), dual_ballot_3state(m_lo, !m_hi));
        }
    }
}

#[test]
fn power_of_two_floor_log2_pow2_split_join_and_tier_slots() {
    for k in 0u32..=26 {
        let pow = 1u64 << k;
        assert_eq!(floor_log2_u64(pow), k);
        if pow > 1 {
            assert_eq!(floor_log2_u64(pow - 1), k - 1);
        }
        if k >= 1 && pow < 67_108_864 {
            assert_eq!(floor_log2_u64(pow + 1), k);
        }
    }

    for u in 1u32..=65_536 {
        let (k, r) = pow2_split_u32(u);
        assert!(r < (1u32 << k));
        assert_eq!(pow2_join_u32(k, r), u);
    }
    for &u in &[131_071u32, 131_072, 1_048_575, 1_048_576, 16_777_215, 16_777_216] {
        let (k, r) = pow2_split_u32(u);
        assert_eq!(pow2_join_u32(k, r), u);
    }

    assert_eq!(fractal_tier_slots(32 * 1024, 16), 1_024);
    assert_eq!(fractal_tier_slots(512 * 1024, 4), 65_536);
    assert_eq!(fractal_tier_slots(1024 * 1024, 4), 131_072);
    assert_eq!(fractal_tier_slots(64, 64), 1);
}

#[test]
fn reversible_haar2_subband_roundtrip_zero_detail_and_self_audit() {
    let fixed_pairs: &[(i32, i32)] = &[
        (0, 0),
        (42, 42),
        (i32::MIN, i32::MIN),
        (i32::MAX, i32::MAX),
        (i32::MIN, i32::MAX),
        (-1_000_000_000, 1_000_000_000),
        (10, 21),
        (-5, 7),
    ];
    for &(x0, x1) in fixed_pairs {
        let (avg, diff) = haar2_fwd_i32(x0, x1);
        assert_eq!(haar2_inv_i32(avg, diff), (x0, x1));
        assert_eq!(haar2_zero_detail(diff, 0), x0 == x1);
        if x0 == x1 {
            assert_eq!(avg, x0);
        }
    }

    let mut rng = 0xD1B5_4A32_D192_ED03u64;
    for _ in 0..10_000 {
        let w = splitmix64_next(&mut rng);
        let x0 = w as i32;
        let x1 = (w >> 32) as i32;
        let (avg, diff) = haar2_fwd_i32(x0, x1);
        assert_eq!(haar2_inv_i32(avg, diff), (x0, x1));
        assert_eq!(haar2_zero_detail(diff, 0), x0 == x1);
        assert_ne!(haar2_inv_i32(avg.wrapping_add(1), diff), (x0, x1));
        assert_ne!(haar2_inv_i32(avg, diff.wrapping_add(1)), (x0, x1));
    }

    assert!(haar2_zero_detail(0, 0));
    assert_ne!(haar2_zero_detail(0, 0), haar2_zero_detail(1, 0));
    assert_ne!(haar2_zero_detail(0, 0), haar2_zero_detail(0, -1));

    // Self-audit src/fractal_1d.rs through zero-check symbolic prover: 0 failures, all pow2 proven.
    let src_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/fractal_1d.rs");
    let src = fs::read_to_string(&src_path).expect("read src/fractal_1d.rs");
    let report = verify_rust_functions(
        "src/fractal_1d.rs", &src, ArchProfile::X86_64Avx2, RefineConfig::default(),
    );
    assert!(report.failed.is_empty(), "fractal_1d proof failures: {:?}", report.failed);
    let proven_names: Vec<&str> = report.proven.iter().map(|(n, _)| n.as_str()).collect();
    for expected in [
        "pow2_split_u32", "pow2_join_u32", "extract_crumb_u32", "extract_nibble_u64",
        "dual_ballot_3state", "haar2_fwd_i32", "haar2_inv_i32", "haar2_zero_detail",
    ] {
        assert!(proven_names.contains(&expected), "expected `{expected}` in proven set: {proven_names:?}");
    }
}

#[test]
fn cli_fractal_prescribe_all_cpus_and_emit_json() {
    let bin = env!("CARGO_BIN_EXE_zero-check");
    let target = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/fractal_1d.rs");

    // Law 1: bespoke --fractal-prescribe flag must fail closed.
    let rejected = Command::new(bin)
        .args(["--fractal-prescribe", "--cpu", "all"])
        .arg(&target)
        .output()
        .expect("run zero-check --fractal-prescribe");
    assert!(!rejected.status.success(), "--fractal-prescribe must fail closed");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("unknown flag"));

    // Plain zero-check <path> runs default Tri-Oracle pipeline cleanly.
    let text_out = Command::new(bin).arg(&target).output().expect("run plain zero-check");
    assert!(
        text_out.status.success(),
        "CLI failed: {}",
        String::from_utf8_lossy(&text_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&text_out.stdout);
    assert!(stdout.contains("[TRI-ORACLE]"));
    assert!(stdout.contains("findings=0"));

    // --format json and --emit-json emit tri_oracle_check_v1 schema.
    let json_out = Command::new(bin)
        .args(["--cpu", "zen2_rome", "--format", "json"])
        .arg(&target)
        .output()
        .expect("run zero-check --format json");
    assert!(
        json_out.status.success(),
        "CLI JSON failed: {}",
        String::from_utf8_lossy(&json_out.stderr)
    );
    let jstdout = String::from_utf8_lossy(&json_out.stdout);
    assert!(jstdout.contains("\"schema\":\"tri_oracle_check_v1\""));
    assert!(jstdout.contains("\"findings\":[]"));
    assert!(jstdout.contains("\"cpu\":\"zen2_rome\""));
    assert!(jstdout.contains("\"lowering_mass_permille\":"));

    // Verify non-empty finding formatting in both report and JSON helpers.
    let cpus = all_supported_cpu_specs().expect("cpu specs");
    let corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());
    let plans = vec![prescribe_fractal_1d(&cpus[0], &corpus)];
    let deep = "pub fn f(x: u32) { if x > 0 { if x > 1 { if x > 2 { if x > 3 {} } } } }";
    let findings = audit_decision_tree_depth("synth.rs", deep, 3);
    assert_eq!(findings.len(), 1);
    let rep = format_fractal_report("synth.rs", &corpus, &plans, &findings, 3);
    let jrep = format_fractal_json("synth.rs", &corpus, &plans, &findings, 3);
    assert!(rep.contains("TREE-01 synth.rs:"));
    assert!(jrep.contains("\"code\":\"TREE-01\""));
}
