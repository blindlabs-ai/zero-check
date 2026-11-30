#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use zero_check::{
    all_supported_cpu_specs, audit_source_against_blueprint, emit_lz_blueprint_rust,
    parse_lz_blueprint_rust, prescribe_lz_blueprint, ChainKind, CodecGoal, CorpusProfile,
    GoalDeviationKind, GoalError, OffsetCoding,
};

fn splitmix64_bytes(len: usize, seed: u64) -> Vec<u8> {
    let mut state = seed;
    let mut out = Vec::with_capacity(len);
    while out.len() < len {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        let bytes = z.to_le_bytes();
        let take = (len - out.len()).min(8);
        out.extend_from_slice(&bytes[..take]);
    }
    out
}

fn append_rust_template(s: &mut String, tpl: usize) {
    let tag = format!("k{tpl:03}");
    s.push_str(&format!("pub fn kernel_{tag}(src_{tag}: &[u8], dst_{tag}: &mut [u8]) -> usize {{\n"));
    s.push_str(&format!("    let mut acc_{tag} = {tpl}usize;\n"));
    s.push_str(&format!("    let lim_{tag} = src_{tag}.len().min(dst_{tag}.len());\n"));
    s.push_str(&format!("    for idx_{tag} in 0..lim_{tag} {{\n"));
    s.push_str(&format!("        let b_{tag} = src_{tag}[idx_{tag}];\n"));
    s.push_str(&format!("        if b_{tag} != {}u8 {{\n", (tpl % 251) + 1));
    s.push_str(&format!("            if idx_{tag} + 4 < lim_{tag} {{\n"));
    s.push_str(&format!(
        "                dst_{tag}[idx_{tag}] = b_{tag}.wrapping_add({}u8);\n",
        (tpl % 13) + 1
    ));
    s.push_str(&format!(
        "                acc_{tag} = acc_{tag}.wrapping_add(dst_{tag}[idx_{tag}] as usize);\n"
    ));
    s.push_str("            }\n");
    s.push_str("        }\n");
    s.push_str("    }\n");
    s.push_str(&format!("    acc_{tag}\n"));
    s.push_str("}\n");
}

fn synthetic_indented_rust_corpus() -> Vec<u8> {
    let mut s = String::with_capacity(64_000);
    for tpl in 0..76 {
        append_rust_template(&mut s, tpl);
    }
    for tpl in 24..40 {
        append_rust_template(&mut s, tpl);
    }
    for tpl in 0..32 {
        append_rust_template(&mut s, tpl);
    }
    s.into_bytes()
}

fn large_indented_rust_corpus() -> Vec<u8> {
    let mut s = String::with_capacity(110_000);
    for tpl in 0..112 {
        append_rust_template(&mut s, tpl);
    }
    for tpl in 0..112 {
        append_rust_template(&mut s, tpl);
    }
    s.into_bytes()
}

#[test]
fn cold_start_empty_and_singleton_corpus() {
    let empty = CorpusProfile::from_bytes(&[]);
    assert_eq!(empty.sample_bytes, 0);
    assert_eq!(empty.h0_bits_q8, 0);
    assert_eq!(empty.h1_bits_q8, 0);
    assert_eq!(empty.prefix_run_p90, 0);
    assert_eq!(empty.repeat_mass_q12, [0; 4]);
    assert_eq!(empty.active_contexts, 0);

    let one = CorpusProfile::from_bytes(&[0x42]);
    assert_eq!(one.sample_bytes, 1);
    assert_eq!(one.h0_bits_q8, 0);
    assert_eq!(one.h1_bits_q8, 0);

    let cpus = all_supported_cpu_specs().expect("cpu specs");
    assert_eq!(cpus.len(), 13);
    let goal = CodecGoal::default();
    for cpu in &cpus {
        let bp = prescribe_lz_blueprint(cpu, &goal, &empty).expect("cold start feasible");
        assert!(bp.dp_bytes() <= cpu.l1d_bytes() / 2);
        assert!(bp.arena_bytes() <= (cpu.l2_bytes() * 31) / 32);
    }
}

#[test]
fn idempotence_cache_bounds_and_roundtrip_all_13_cpus() {
    let cpus = all_supported_cpu_specs().expect("cpu specs");
    assert_eq!(cpus.len(), 13);
    let goal = CodecGoal::default();
    let corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());
    assert!(corpus.prefix_run_p90 >= 12);
    assert!(corpus.ws_byte_frac_q8 > 40);
    assert!(corpus.repeat_mass_q12[0] > 0);
    assert!(
        corpus.repeat_mass_q12[1] > 0 && corpus.repeat_mass_q12[2] > 0,
        "synthetic corpus must span 16..64 KiB repeat distance: {:?}",
        corpus.repeat_mass_q12
    );
    assert!(corpus.active_contexts > 8);

    for cpu in &cpus {
        let bp1 = prescribe_lz_blueprint(cpu, &goal, &corpus).expect("feasible blueprint");
        let bp2 = prescribe_lz_blueprint(cpu, &goal, &corpus).expect("idempotent blueprint");
        assert_eq!(bp1, bp2, "prescribe must be deterministic for {}", cpu.name);
        assert!(
            bp1.ways6 == 1 || bp1.ways6 == cpu.optimal_lanes(4),
            "ways6={} must be DirectTagChain(1) or SIMD lanes for {}",
            bp1.ways6,
            cpu.name
        );
        assert_eq!(bp1.lce_lanes, cpu.optimal_lanes(1));
        assert!(bp1.non_ws_skip_min < bp1.interior_skip_min);
        assert!(bp1.non_ws_skip_min <= 8);
        assert!(bp1.dp_bytes() <= cpu.l1d_bytes() / 2, "L1D bound for {}", cpu.name);
        assert!(
            bp1.arena_bytes() <= (cpu.l2_bytes() * 31) / 32,
            "L2 bound for {}",
            cpu.name
        );
        assert!(bp1.hash3_buckets.is_power_of_two());
        assert!(bp1.hash4_buckets.is_power_of_two());
        assert!(bp1.hash6_buckets.is_power_of_two());
        assert!(bp1.prev6_slots.is_power_of_two());
        assert!(bp1.prev4_slots.is_power_of_two());
        assert!(bp1.dp_win.is_power_of_two());

        let emitted = emit_lz_blueprint_rust(&bp1);
        let parsed = parse_lz_blueprint_rust(&emitted).expect("roundtrip parse");
        assert_eq!(parsed, bp1, "parse(emit(bp)) == Ok(bp) for {}", cpu.name);
        assert!(
            audit_source_against_blueprint(&emitted, &bp1).is_empty(),
            "emitted blueprint must have zero self-deviations for {}",
            cpu.name
        );
    }
}

#[test]
fn counterfactual_knockout_cpus_and_corpora() {
    let cpus = all_supported_cpu_specs().expect("cpu specs");
    let find_cpu = |name: &str| cpus.iter().find(|c| c.name == name).expect("cpu profile");
    let zen2 = find_cpu("zen2_rome");
    let zen4 = find_cpu("zen4_genoa");
    let zen5 = find_cpu("zen5_turin");
    let wasm = find_cpu("wasm32_simd128");
    let apple = find_cpu("apple_m_neon");

    let goal = CodecGoal::default();
    let rust_corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());
    let flat_corpus = CorpusProfile::from_bytes(&splitmix64_bytes(65_536, 0xA11CE_B0B_5EED));

    assert!(flat_corpus.h0_bits_q8 > 1950, "uniform random H0 near 8 bits");
    assert!(rust_corpus.h0_bits_q8 < 1400, "Rust source H0 well below random");
    assert!(rust_corpus.prefix_run_p90 >= 12);
    assert_eq!(flat_corpus.prefix_run_p90, 0);
    assert_eq!(flat_corpus.active_contexts, 0);

    let bp_zen2 = prescribe_lz_blueprint(zen2, &goal, &rust_corpus).expect("zen2");
    let bp_zen4 = prescribe_lz_blueprint(zen4, &goal, &rust_corpus).expect("zen4");
    let bp_zen5 = prescribe_lz_blueprint(zen5, &goal, &rust_corpus).expect("zen5");
    let bp_wasm = prescribe_lz_blueprint(wasm, &goal, &rust_corpus).expect("wasm");
    let bp_apple = prescribe_lz_blueprint(apple, &goal, &rust_corpus).expect("apple");

    assert_ne!(bp_zen2, bp_zen4, "zen2 (512K L2) must differ from zen4 (1024K L2)");
    assert_ne!(bp_zen2, bp_wasm, "zen2 (AVX2 256b) must differ from wasm (SIMD128)");
    assert_ne!(bp_zen4, bp_wasm, "zen4 must differ from wasm");
    assert_ne!(bp_zen2.ways6, bp_wasm.ways6);
    assert_ne!(bp_zen5.ways6, bp_zen4.ways6);
    assert!(bp_zen4.arena_bytes() > bp_zen2.arena_bytes());
    assert!(bp_apple.dp_win > bp_zen2.dp_win);

    let bp_zen2_flat = prescribe_lz_blueprint(zen2, &goal, &flat_corpus).expect("zen2 flat");
    assert_ne!(
        bp_zen2, bp_zen2_flat,
        "structured indented Rust source must differ from flat SplitMix64 bytes"
    );
    assert!(
        bp_zen2.interior_skip_min > bp_zen2_flat.interior_skip_min,
        "indented source skip_min {} must exceed flat random skip_min {}",
        bp_zen2.interior_skip_min,
        bp_zen2_flat.interior_skip_min
    );
    assert!(bp_zen2.non_ws_skip_min < bp_zen2.interior_skip_min);
    assert!(bp_zen2.non_ws_skip_min <= 8);
    assert!(bp_zen2.o1_max_top > bp_zen2_flat.o1_max_top);
    assert!(bp_zen2.prev6_slots > bp_zen2_flat.prev6_slots);

    let large_corpus = CorpusProfile::from_bytes(&large_indented_rust_corpus());
    assert!(large_corpus.sample_bytes > 65_536);
    let bp_zen2_large = prescribe_lz_blueprint(zen2, &goal, &large_corpus).expect("zen2 large");
    let bp_zen4_large = prescribe_lz_blueprint(zen4, &goal, &large_corpus).expect("zen4 large");
    assert_eq!(bp_zen2_large.chain_kind, ChainKind::DirectTagChain);
    assert_eq!(bp_zen2_large.ways6, 1);
    assert_eq!(bp_zen2_large.hash6_buckets, 65_536);
    assert_eq!(bp_zen4_large.chain_kind, ChainKind::BallotIsoTagU16);
    assert_eq!(bp_zen4_large.ways6, 8);
}

#[test]
fn fail_closed_goal_and_parse_errors() {
    let cpus = all_supported_cpu_specs().expect("cpu specs");
    let zen2 = cpus.iter().find(|c| c.name == "zen2_rome").expect("zen2");
    let corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());

    let bad_mhz = CodecGoal::new(20 << 8, 200 << 8, 0);
    assert!(matches!(
        prescribe_lz_blueprint(zen2, &bad_mhz, &corpus),
        Err(GoalError::InvalidGoal(_))
    ));

    let impossible = CodecGoal::new(500 << 8, 2000 << 8, 3200);
    assert!(matches!(
        prescribe_lz_blueprint(zen2, &impossible, &corpus),
        Err(GoalError::Infeasible { .. })
    ));

    assert!(matches!(parse_lz_blueprint_rust(""), Err(GoalError::ParseError(_))));
    let bp = prescribe_lz_blueprint(zen2, &CodecGoal::default(), &corpus).expect("zen2");
    let emitted = emit_lz_blueprint_rust(&bp);
    let prev6_needle = format!("PREV6_SLOTS: usize = {}", bp.prev6_slots);
    let bad_pow2 = emitted.replace(&prev6_needle, "PREV6_SLOTS: usize = 60000");
    assert_ne!(bad_pow2, emitted);
    assert!(matches!(parse_lz_blueprint_rust(&bad_pow2), Err(GoalError::ParseError(_))));

    let skip_needle = format!("NON_WS_SKIP_MIN: u8 = {}", bp.non_ws_skip_min);
    let bad_skip = emitted.replace(&skip_needle, "NON_WS_SKIP_MIN: u8 = 32");
    assert_ne!(bad_skip, emitted);
    assert!(matches!(parse_lz_blueprint_rust(&bad_skip), Err(GoalError::ParseError(_))));
}

#[test]
fn emitted_blueprint_compiles_cleanly_with_rustc_deny_warnings() {
    let cpus = all_supported_cpu_specs().expect("cpu specs");
    let goal = CodecGoal::default();
    let corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());
    let tmp_dir = std::env::temp_dir().join(format!("zc_goal_prescribe_{}", std::process::id()));
    fs::create_dir_all(&tmp_dir).expect("create temp dir");

    for name in ["zen2_rome", "zen4_genoa", "zen5_turin", "wasm32_simd128"] {
        let cpu = cpus.iter().find(|c| c.name == name).expect("cpu");
        let bp = prescribe_lz_blueprint(cpu, &goal, &corpus).expect("bp");
        let code = emit_lz_blueprint_rust(&bp);
        let rs_path = tmp_dir.join(format!("bp_{name}.rs"));
        let rlib_path = tmp_dir.join(format!("libbp_{name}.rlib"));
        fs::write(&rs_path, &code).expect("write rs");
        let status = Command::new("rustc")
            .args(["--edition", "2021", "--crate-type", "lib", "-D", "warnings", "-o"])
            .arg(&rlib_path)
            .arg(&rs_path)
            .output()
            .expect("invoke rustc");
        assert!(
            status.status.success(),
            "rustc failed for {name}: {}",
            String::from_utf8_lossy(&status.stderr)
        );
    }
    let _ = fs::remove_dir_all(&tmp_dir);
}

#[test]
fn source_deviation_auditor_detects_all_five_goal_classes() {
    let cpus = all_supported_cpu_specs().expect("cpu specs");
    let zen2 = cpus.iter().find(|c| c.name == "zen2_rome").expect("zen2");
    let corpus = CorpusProfile::from_bytes(&synthetic_indented_rust_corpus());
    let bp = prescribe_lz_blueprint(zen2, &CodecGoal::default(), &corpus).expect("zen2");
    assert_eq!(bp.chain_kind, ChainKind::BallotIsoTagU16);
    assert_eq!(bp.offset_coding, OffsetCoding::PureLog2);

    let bad_src = "\
struct BadMatcher {
    prev6_ring: Box<[u32; 262144]>,
    prev4_chain: Box<[u16; 16384]>,
}
const INTERIOR_SKIP_MIN: u8 = 4;
const MODE: &str = \"HalfLog2\";
struct CostModelQ4 {
    off_code_cost: [[u16; NUM_OFF_CODES]; 4],
}
impl CostModelQ4 {
    fn from_streams_arena() -> Self {
        let mut oc_cnt = [[1u64; NUM_OFF_CODES]; 4];
        for s in 0..HALF_LOG2_SLOTS {
            let _ = (oc_cnt[0][s], s);
        }
        Self { pure_log2: true }
    }
}
";
    let devs = audit_source_against_blueprint(bad_src, &bp);
    assert!(devs.iter().any(|d| d.kind == GoalDeviationKind::L2ArenaOverflow));
    assert!(devs.iter().any(|d| d.kind == GoalDeviationKind::UntaggedChainLink));
    assert!(devs.iter().any(|d| d.kind == GoalDeviationKind::InteriorSkipCensorship));
    assert!(devs.iter().any(|d| d.kind == GoalDeviationKind::SuboptimalOffsetAlphabet));
    assert!(devs.iter().any(|d| d.kind == GoalDeviationKind::AlphabetCostSkew));
    for d in &devs {
        assert!(!d.replacement.is_empty());
        assert!(d.line >= 1);
    }

    let clean_cost = "\
struct CostModelQ4 {
    off_code_cost: [[u16; NUM_LOG2_OFF_CODES]; 4],
}
impl CostModelQ4 {
    fn from_streams_arena() -> Self {
        let mut oc_cnt = [[1u64; NUM_LOG2_OFF_CODES]; 4];
        let _ = oc_cnt[0][0];
        Self { pure_log2: true }
    }
}
";
    let clean_devs = audit_source_against_blueprint(clean_cost, &bp);
    assert!(!clean_devs.iter().any(|d| d.kind == GoalDeviationKind::AlphabetCostSkew));
}

#[test]
fn cli_prescribe_lz_all_and_json_mode() {
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_zero-check"));
    let target = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/goal_prescribe.rs");

    // Law 1: bespoke --prescribe-lz flag must fail closed.
    let rejected = Command::new(&bin)
        .args(["--prescribe-lz", "--cpu", "all"])
        .arg(&target)
        .output()
        .expect("run zero-check --prescribe-lz");
    assert!(!rejected.status.success(), "--prescribe-lz must fail closed");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("unknown flag"));

    // Plain zero-check <path> runs default Tri-Oracle pipeline.
    let plain = Command::new(&bin).arg(&target).output().expect("run plain zero-check");
    assert!(plain.status.success(), "stderr: {}", String::from_utf8_lossy(&plain.stderr));
    let txt = String::from_utf8_lossy(&plain.stdout);
    assert!(txt.contains("[TRI-ORACLE]"));
    assert!(txt.contains("[ZERO-CHECK-V2]"));

    // --format json emits tri_oracle_check_v1 schema.
    let out_json = Command::new(&bin)
        .args(["--cpu", "zen2_rome", "--format", "json"])
        .arg(&target)
        .output()
        .expect("run zero-check --format json");
    assert!(out_json.status.success());
    let j = String::from_utf8_lossy(&out_json.stdout);
    assert!(j.starts_with("{\"schema\":\"tri_oracle_check_v1\""));
    assert!(j.contains("\"cpu\":\"zen2_rome\""));
    assert!(j.contains("\"m_obs_permille\":"));
}
