#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use zero_check::{
    all_supported_cpu_specs, analyze_rust_source, catalyze_rust_source, parse_cpu_spec,
    resolve_cpu_profile, resolve_cpu_profiles, scan_rust_source, verify_kernel_rust_source,
    verify_ntf1_source, ArchProfile, CatalyzeBlocker, LintKind, PerfOptions, PerfRule,
    PerfSeverity, RefineConfig, DEFAULT_AMD_ZEN_EPYC_SPEC, DEFAULT_PORTABLE_SPEC,
};

const ZERO_CC_BIN: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../zero-cc/target/release/zero-cc"
);
const ZERO_CC_SPECS_DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../zero-cc/specs");

fn make_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("zc_selfgen_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir for self-gen kernels");
    dir
}

fn sorted_rs_files(dir: &Path) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .expect("read emitted kernel dir")
        .filter_map(|e| e.ok().map(|ent| ent.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("rs"))
        .collect();
    files.sort();
    files
}

fn emit_selfgen_kernels(cpu: &str, out_dir: &Path) -> Vec<(String, String)> {
    assert!(
        Path::new(ZERO_CC_BIN).is_file(),
        "missing zero-cc release binary at {ZERO_CC_BIN}"
    );
    let out = Command::new(ZERO_CC_BIN)
        .args(["--emit-spec", "all", "--cpu", cpu, "--emit-opt-rust"])
        .arg(out_dir)
        .output()
        .expect("spawn zero-cc --emit-spec all --emit-opt-rust");
    assert!(
        out.status.success(),
        "zero-cc failed for cpu={cpu}: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let files = sorted_rs_files(out_dir);
    assert_eq!(files.len(), 3, "expected 3 emitted kernels for {cpu}, got {}", files.len());
    files
        .into_iter()
        .map(|p| {
            let name = p
                .file_name()
                .and_then(|s| s.to_str())
                .expect("utf-8 filename")
                .to_string();
            let src = fs::read_to_string(&p).expect("read emitted kernel source");
            (name, src)
        })
        .collect()
}

fn find_hint_patch(
    hints: &[zero_check::CatalyzeHint],
    fn_name: &str,
    cpu: &str,
) -> String {
    let hint = hints
        .iter()
        .find(|h| {
            h.fn_name == fn_name && h.blockers.contains(&CatalyzeBlocker::HorizontalBallot)
        })
        .unwrap_or_else(|| {
            panic!("missing HorizontalBallot hint for fn={fn_name} cpu={cpu}: {hints:?}")
        });
    assert!(
        hint.ntf1_verified && verify_ntf1_source("spec.ntf1", &hint.ntf1_spec).is_ok(),
        "emitted ntf1 spec failed verification for fn={fn_name} cpu={cpu}"
    );
    hint.replacement_patch.clone()
}

#[test]
fn law1_13_cpu_spec_parity_between_zero_check_and_zero_cc() {
    let specs = all_supported_cpu_specs().expect("all_supported_cpu_specs must parse cleanly");
    assert_eq!(specs.len(), 13, "must expose all 13 CPU profiles (10 x86_64 + 3 ARM/Wasm)");

    let x86_base = parse_cpu_spec(DEFAULT_AMD_ZEN_EPYC_SPEC).expect("x86 spec parse");
    let portable = parse_cpu_spec(DEFAULT_PORTABLE_SPEC).expect("portable spec parse");
    assert_eq!(x86_base.len(), 10, "base x86 spec must retain 10 profiles");
    assert_eq!(portable.len(), 3, "portable spec must define 3 ARM/Wasm profiles");

    let zcc_portable = fs::read_to_string(Path::new(ZERO_CC_SPECS_DIR).join("arm_wasm_portable.spec"))
        .expect("read zero-cc arm_wasm_portable.spec");
    assert_eq!(
        DEFAULT_PORTABLE_SPEC, zcc_portable,
        "zero-check and zero-cc arm_wasm_portable.spec must match byte-for-byte"
    );

    let expected: [(&str, usize, usize, usize); 13] = [
        ("zen1_naples", 128, 4, 16),
        ("zen2_rome", 256, 8, 32),
        ("zen3_milan", 256, 8, 32),
        ("zen4_genoa", 256, 8, 32),
        ("zen4c_bergamo", 256, 8, 32),
        ("zen5_turin", 512, 16, 64),
        ("intel_skylake_sp", 256, 8, 32),
        ("intel_icelake_sp", 512, 16, 64),
        ("intel_sapphire_rapids", 512, 16, 64),
        ("intel_granite_rapids", 512, 16, 64),
        ("arm_neoverse_v2", 128, 4, 16),
        ("apple_m_neon", 128, 4, 16),
        ("wasm32_simd128", 128, 4, 16),
    ];

    for (spec, (name, pipe_bits, u32_lanes, u8_lanes)) in specs.iter().zip(expected) {
        assert_eq!(spec.name, name);
        assert_eq!(spec.native_pipe_bits, pipe_bits, "pipe_bits mismatch on {name}");
        assert_eq!(spec.optimal_lanes(4), u32_lanes, "u32 lanes mismatch on {name}");
        assert_eq!(spec.optimal_lanes(1), u8_lanes, "u8 lanes mismatch on {name}");
        let (resolved, all) = resolve_cpu_profile(name, None)
            .unwrap_or_else(|e| panic!("resolve_cpu_profile({name}) failed: {e}"));
        assert_eq!(resolved.name, name);
        assert_eq!(all.len(), 13);
    }

    let (all_selected, _) = resolve_cpu_profiles("all", None).expect("resolve_cpu_profiles(all)");
    assert_eq!(all_selected.len(), 13, "--cpu all must resolve all 13 profiles");

    let (zen1, _) = resolve_cpu_profile("zen1_naples", None).expect("zen1_naples");
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let (zen5, _) = resolve_cpu_profile("zen5_turin", None).expect("zen5_turin");
    let (arm, _) = resolve_cpu_profile("arm_neoverse_v2", None).expect("arm_neoverse_v2");
    let (wasm, _) = resolve_cpu_profile("wasm32_simd128", None).expect("wasm32_simd128");

    assert_ne!(zen1.optimal_lanes(4), zen2.optimal_lanes(4), "128b vs 256b ballot lanes");
    assert_ne!(zen2.optimal_lanes(4), zen5.optimal_lanes(4), "256b vs 512b ballot lanes");
    assert_ne!(zen1.optimal_lanes(1), zen2.optimal_lanes(1), "128b vs 256b LCE lanes");
    assert_ne!(zen2.optimal_lanes(1), zen5.optimal_lanes(1), "256b vs 512b LCE lanes");
    assert_ne!(arm.optimal_lanes(1), zen5.optimal_lanes(1), "ARM 128b vs Zen5 512b LCE");
    assert_ne!(wasm.optimal_lanes(4), zen2.optimal_lanes(4), "Wasm 128b vs Zen2 256b ballot");
}

#[test]
fn law2_compiler_linter_reflexive_proof_closure_across_128_256_512() {
    let cases: [(&str, usize, usize, ArchProfile); 5] = [
        ("zen1_naples", 4, 16, ArchProfile::X86_64Avx2),
        ("zen2_rome", 8, 32, ArchProfile::X86_64Avx2),
        ("zen5_turin", 16, 64, ArchProfile::X86_64Avx2),
        ("arm_neoverse_v2", 4, 16, ArchProfile::Aarch64Neon),
        ("wasm32_simd128", 4, 16, ArchProfile::X86_64Avx2),
    ];

    let opts = PerfOptions::default();
    let cfg = RefineConfig::default();
    let mut ballot_sources = Vec::new();
    let mut lce_sources = Vec::new();

    for (cpu, b_lanes, p_lanes, arch) in cases {
        let (profile, _) = resolve_cpu_profile(cpu, None).expect("resolve profile");
        let tmp_dir = make_tmp_dir(cpu);
        let emitted = emit_selfgen_kernels(cpu, &tmp_dir);
        let _ = fs::remove_dir_all(&tmp_dir);

        let expected_ballot = format!("{cpu}_slot_ballot_{b_lanes}.rs");
        let expected_lce = format!("{cpu}_prefix_lce_{p_lanes}.rs");
        let expected_affine = format!("{cpu}_affine_map_{b_lanes}.rs");

        let mut seen_ballot = false;
        let mut seen_lce = false;
        let mut seen_affine = false;

        for (fname, src) in emitted {
            if fname == expected_ballot {
                seen_ballot = true;
                assert!(src.contains(&format!("[u32; {b_lanes}]")), "{cpu} ballot width");
                ballot_sources.push((cpu, src.clone()));
            } else if fname == expected_lce {
                seen_lce = true;
                assert!(src.contains(&format!("[u8; {p_lanes}]")), "{cpu} LCE width");
                if p_lanes == 64 {
                    assert!(
                        src.contains(".trailing_zeros()") && !src.contains("<< 64"),
                        "{cpu} L=64 kernel must use non-sentinel trailing_zeros: {src}"
                    );
                }
                lce_sources.push((cpu, src.clone()));
            } else if fname == expected_affine {
                seen_affine = true;
            }

            let (lint, proofs) = verify_kernel_rust_source(&fname, &src, arch, cfg)
                .unwrap_or_else(|e| panic!("verify_kernel_rust_source failed on {cpu}/{fname}: {e}"));
            assert!(
                lint.is_clean(),
                "expected 0 lint errors on {cpu}/{fname}, got {}",
                lint.error_count()
            );
            assert!(
                proofs.failed.is_empty(),
                "expected 0 proof failures on {cpu}/{fname}, got {:?}",
                proofs.failed
            );
            assert!(
                !proofs.proven.is_empty(),
                "expected >= 1 proven kernel on {cpu}/{fname}"
            );

            let cat = catalyze_rust_source(&fname, &src, &profile, opts);
            assert_eq!(
                cat.censored_hot_loops, 0,
                "expected 0 censored hot loops on {cpu}/{fname}, hints={:?}",
                cat.hints
            );
            assert_eq!(
                cat.observed_coverage_pct, 100,
                "expected 100% Wald coverage on {cpu}/{fname}, got {}%",
                cat.observed_coverage_pct
            );
        }

        assert!(seen_ballot, "missing {expected_ballot} for {cpu}");
        assert!(seen_lce, "missing {expected_lce} for {cpu}");
        assert!(seen_affine, "missing {expected_affine} for {cpu}");
    }

    assert_ne!(ballot_sources[0].1, ballot_sources[1].1, "zen1 vs zen2 ballot src must differ");
    assert_ne!(ballot_sources[1].1, ballot_sources[2].1, "zen2 vs zen5 ballot src must differ");
    assert_ne!(lce_sources[0].1, lce_sources[1].1, "zen1 vs zen2 LCE src must differ");
    assert_ne!(lce_sources[1].1, lce_sources[2].1, "zen2 vs zen5 LCE src must differ");
}

#[test]
fn law3_multi_cpu_catalysis_hint_specialization_knockout() {
    let scalar_src = concat!(
        "const TAG_MASK: u32 = 0xFFFF_0000;\n",
        "pub fn probe_tags(slots: &[u32], n: usize, tag: u32) -> usize {\n",
        "    for i in 0..n {\n",
        "        let slot = slots[i];\n",
        "        if (slot & TAG_MASK) == tag { return i; }\n",
        "    }\n",
        "    n\n",
        "}\n",
        "pub fn match_prefix(a: &[u8], b: &[u8], max_len: usize) -> usize {\n",
        "    let mut len = 0usize;\n",
        "    while len < max_len && a[len] == b[len] {\n",
        "        len += 1;\n",
        "    }\n",
        "    len\n",
        "}\n",
    );

    let opts = PerfOptions::default();
    let targets: [(&str, &str, &str, &str); 5] = [
        ("zen1_naples", "probe_tag4_ballot", "match_eq16_len", "1u64 << 16"),
        ("zen2_rome", "probe_tag8_ballot", "match_eq32_len", "1u64 << 32"),
        ("zen5_turin", "probe_tag16_ballot", "match_eq64_len", "(!eq_mask).trailing_zeros()"),
        ("arm_neoverse_v2", "probe_tag4_ballot", "match_eq16_len", "1u64 << 16"),
        ("wasm32_simd128", "probe_tag4_ballot", "match_eq16_len", "1u64 << 16"),
    ];

    let mut ballot_patches = Vec::new();
    let mut lce_patches = Vec::new();

    for (cpu, ballot_fn, lce_fn, lce_tail) in targets {
        let (profile, _) = resolve_cpu_profile(cpu, None).expect("resolve profile");
        let rep = catalyze_rust_source("scalar_horiz.rs", scalar_src, &profile, opts);
        assert!(
            rep.censored_hot_loops >= 2,
            "{cpu}: expected >= 2 censored hot loops, got {}",
            rep.censored_hot_loops
        );
        assert!(
            rep.observed_coverage_pct < 100,
            "{cpu}: raw scalar loops must censor coverage, got {}%",
            rep.observed_coverage_pct
        );

        let b_patch = find_hint_patch(&rep.hints, "probe_tags", cpu);
        let l_patch = find_hint_patch(&rep.hints, "match_prefix", cpu);
        let cpu_flag = format!("--cpu {cpu}");

        assert!(
            b_patch.contains(ballot_fn) && b_patch.contains(&cpu_flag),
            "{cpu}: ballot patch missing {ballot_fn} or {cpu_flag}: {b_patch}"
        );
        assert!(
            l_patch.contains(lce_fn) && l_patch.contains(lce_tail) && l_patch.contains(&cpu_flag),
            "{cpu}: LCE patch missing {lce_fn}, {lce_tail}, or {cpu_flag}: {l_patch}"
        );
        ballot_patches.push(b_patch);
        lce_patches.push(l_patch);
    }

    assert_ne!(ballot_patches[0], ballot_patches[1], "zen1 vs zen2 ballot patch");
    assert_ne!(ballot_patches[1], ballot_patches[2], "zen2 vs zen5 ballot patch");
    assert_ne!(ballot_patches[0], ballot_patches[2], "zen1 vs zen5 ballot patch");
    assert_ne!(lce_patches[0], lce_patches[1], "zen1 vs zen2 LCE patch");
    assert_ne!(lce_patches[1], lce_patches[2], "zen2 vs zen5 LCE patch");
    assert_ne!(lce_patches[0], lce_patches[2], "zen1 vs zen5 LCE patch");
}

#[test]
fn law4_perf10_multi_pass_slice_fusion_counterfactual_knockout() {
    let (profile, all_profiles) = resolve_cpu_profile("zen2_rome", None).expect("resolve zen2_rome");
    let opts = PerfOptions::default();

    let two_pass_src = concat!(
        "fn pre_scan_chain(data: &[u8]) -> u64 {\n",
        "    let mut acc = 0u64;\n",
        "    for i in 0..data.len() {\n",
        "        acc = acc.wrapping_add(data[i] as u64);\n",
        "    }\n",
        "    acc\n",
        "}\n",
        "fn parse_dp(data: &[u8]) -> u64 {\n",
        "    let mut cost = 0u64;\n",
        "    for &b in data {\n",
        "        cost = cost.wrapping_add((b as u64) * 3);\n",
        "    }\n",
        "    cost\n",
        "}\n",
        "pub fn encode_two_pass(data: &[u8]) -> u64 {\n",
        "    let a = pre_scan_chain(data);\n",
        "    let b = parse_dp(data);\n",
        "    a.wrapping_add(b)\n",
        "}\n",
    );

    let fused_one_pass_src = concat!(
        "pub fn encode_fused_mealy(data: &[u8]) -> u64 {\n",
        "    let (mut acc, mut cost) = (0u64, 0u64);\n",
        "    let (n, mut i) = (data.len(), 0usize);\n",
        "    while i + 32 <= n {\n",
        "        acc = acc.wrapping_add(data[i] as u64);\n",
        "        cost = cost.wrapping_add((data[i] as u64) * 3);\n",
        "        i += 32;\n",
        "    }\n",
        "    while i < n {\n",
        "        acc = acc.wrapping_add(data[i] as u64);\n",
        "        cost = cost.wrapping_add((data[i] as u64) * 3);\n",
        "        i += 1;\n",
        "    }\n",
        "    acc.wrapping_add(cost)\n",
        "}\n",
    );

    let opt_out_src = concat!(
        "fn scan_a(data: &[u8]) -> u64 {\n",
        "    let mut s = 0u64; for &b in data { s += b as u64; } s\n",
        "}\n",
        "fn scan_b(data: &[u8]) -> u64 {\n",
        "    let mut s = 0u64; for i in 0..data.len() { s ^= data[i] as u64; } s\n",
        "}\n",
        "/// @multi_pass_ok intentional two-pass codec\n",
        "#[inline]\n",
        "pub fn encode_opt_out(data: &[u8]) -> u64 {\n",
        "    scan_a(data).wrapping_add(scan_b(data))\n",
        "}\n",
    );

    let three_direct_src = concat!(
        "pub fn scan_three_direct(data: &[u8]) -> u64 {\n",
        "    let mut s = 0u64;\n",
        "    for &b in data { s = s.wrapping_add(b as u64); }\n",
        "    for i in 0..data.len() { s ^= data[i] as u64; }\n",
        "    for &b in data.iter() { s = s.wrapping_add((b as u64) << 1); }\n",
        "    s\n",
        "}\n",
    );

    let header_plus_one_src = concat!(
        "fn check_hdr(hdr: &[u8]) -> u64 {\n",
        "    let mut s = 0u64; for &b in hdr { s += b as u64; } s\n",
        "}\n",
        "fn full_body(data: &[u8]) -> u64 {\n",
        "    let mut s = 0u64; for &b in data { s ^= b as u64; } s\n",
        "}\n",
        "pub fn encode_hdr_and_one(data: &[u8]) -> u64 {\n",
        "    if data.len() < 8 { return 0; }\n",
        "    let h = check_hdr(&data[..8]);\n",
        "    let b = full_body(data);\n",
        "    h.wrapping_add(b)\n",
        "}\n",
    );

    let r_two = analyze_rust_source("two_pass.rs", two_pass_src, &profile, &all_profiles, opts);
    let f_two: Vec<_> = r_two.findings.iter().filter(|f| f.rule == PerfRule::Perf10).collect();
    assert_eq!(f_two.len(), 1, "expected 1 PERF-10 finding on two-pass codec: {:?}", r_two.findings);
    assert_eq!(f_two[0].fn_name, "encode_two_pass");
    assert_eq!(f_two[0].severity, PerfSeverity::Medium);
    assert!(f_two[0].impact_score >= 15_000, "impact_score must be >= 15_000: {}", f_two[0].impact_score);
    assert!(
        f_two[0].fix.contains("Mealy") && f_two[0].fix.contains("P_scan = 1"),
        "PERF-10 fix must prescribe Mealy P_scan = 1: {}",
        f_two[0].fix
    );

    let r_fused = analyze_rust_source("fused.rs", fused_one_pass_src, &profile, &all_profiles, opts);
    let f_fused: Vec<_> = r_fused.findings.iter().filter(|f| f.rule == PerfRule::Perf10).collect();
    assert_ne!(f_two.len(), f_fused.len(), "counterfactual knockout: P_scan=2 vs P_scan=1 must differ");
    assert!(f_fused.is_empty(), "fused 1-pass SIMD+tail must have 0 PERF-10 findings: {f_fused:?}");

    let r_opt = analyze_rust_source("opt_out.rs", opt_out_src, &profile, &all_profiles, opts);
    let f_opt: Vec<_> = r_opt.findings.iter().filter(|f| f.rule == PerfRule::Perf10).collect();
    assert!(f_opt.is_empty(), "@multi_pass_ok must suppress PERF-10: {f_opt:?}");

    let r_three = analyze_rust_source("three_direct.rs", three_direct_src, &profile, &all_profiles, opts);
    let f_three: Vec<_> = r_three.findings.iter().filter(|f| f.rule == PerfRule::Perf10).collect();
    assert_eq!(f_three.len(), 1, "3 sequential direct loops must trigger PERF-10: {f_three:?}");
    assert_eq!(f_three[0].severity, PerfSeverity::High);
    assert!(f_three[0].impact_score >= 45_000);

    let r_hdr = analyze_rust_source("hdr_one.rs", header_plus_one_src, &profile, &all_profiles, opts);
    let f_hdr: Vec<_> = r_hdr.findings.iter().filter(|f| f.rule == PerfRule::Perf10).collect();
    assert!(f_hdr.is_empty(), "O(1) &data[..8] header check + 1 pass must have 0 PERF-10: {f_hdr:?}");
}

#[test]
fn law5_shift_overflow_ident_suffix_counterfactual_knockout() {
    let safe_ident_src = concat!(
        "pub fn pack_key(x: usize) -> u64 {\n",
        "    let su16: u64 = 1;\n",
        "    let cast_u16 = (x.min(65535)) as u64;\n",
        "    (su16 << 16) | (cast_u16 << 16)\n",
        "}\n",
    );
    let bad_lit_src = "pub fn bad_lit() -> u16 { 1u16 << 16 }\n";
    let bad_typed_ident_src = "pub fn bad_var() -> u16 { let su16: u16 = 1; su16 << 16 }\n";

    let count_shift = |name: &str, src: &str| {
        scan_rust_source(name, src)
            .findings
            .into_iter()
            .filter(|f| f.kind == LintKind::ShiftOverflow)
            .count()
    };

    let safe_n = count_shift("safe_su16_u64.rs", safe_ident_src);
    let bad_lit_n = count_shift("bad_1u16.rs", bad_lit_src);
    let bad_var_n = count_shift("bad_su16_u16.rs", bad_typed_ident_src);

    assert_eq!(safe_n, 0, "u64 identifier ending in u16 must have 0 ShiftOverflow errors");
    assert_eq!(bad_lit_n, 1, "1u16 << 16 literal must trigger 1 ShiftOverflow error");
    assert_eq!(bad_var_n, 1, "typed su16: u16 << 16 must trigger 1 ShiftOverflow error");
    assert_ne!(safe_n, bad_lit_n, "counterfactual knockout: su16: u64 vs 1u16 literal");
    assert_ne!(safe_n, bad_var_n, "counterfactual knockout: su16: u64 vs su16: u16");
}
