#![forbid(unsafe_code)]
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use zero_check::{
    analyze_rust_source, check_exit_code, detect_dead_kernels, parse_catalyze_json, permille_ratio,
    resolve_cpu_profile, run_zero_check, BlockerErrorKind, FindingSeverity, PerfOptions, PerfRule,
    PerfSeverity, CATALYZE_SCHEMA_V1, CHECK_SCHEMA_V1,
};

#[test]
fn tri_oracle_perf01_dp_unmasked_vs_ring_and_streaming_knockout() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let unmasked_dp = r#"
#[repr(C, align(32))]
pub struct DpNode { pub prev: u32, pub off: u32, pub pad: [u32; 6] }
pub struct DpState { pub cost: Vec<u32>, pub state: Vec<DpNode> }
impl DpState {
    pub fn relax_len(&mut self, dst: usize, c: u32, prev: u32) {
        if c < self.cost[dst] {
            self.cost[dst] = c;
            self.state[dst] = DpNode { prev, off: 0, pad: [0; 6] };
        }
    }
    pub fn relax_match(&mut self, pos: usize, n: usize) {
        for len in 3..n {
            self.relax_len(pos + len, len as u32, pos as u32);
        }
    }
}
"#;
    let masked_ring = r#"
#[repr(C, align(32))]
pub struct DpNode { pub prev: u32, pub off: u32, pub pad: [u32; 6] }
pub struct DpState { pub cost: Vec<u32>, pub state: Vec<DpNode> }
impl DpState {
    pub fn relax_len(&mut self, dst: usize, c: u32, prev: u32) {
        let slot = dst & 511;
        if c < self.cost[slot] {
            self.cost[slot] = c;
            self.state[slot] = DpNode { prev, off: 0, pad: [0; 6] };
        }
    }
    pub fn relax_match(&mut self, pos: usize, n: usize) {
        for len in 3..n {
            self.relax_len(pos + len, len as u32, pos as u32);
        }
    }
}
"#;
    let streaming_seq = r#"
pub fn copy_seq(src: &[u32], out: &mut Vec<u32>) {
    for &x in src {
        out.push(x.wrapping_add(1));
    }
}
pub fn hist_fixed(src: &[u8]) -> [u32; 256] {
    let mut h = [0u32; 256];
    for &b in src {
        h[b as usize] += 1;
    }
    h
}
"#;
    let r_bad = analyze_rust_source("dp_bad.rs", unmasked_dp, &zen2, &all, opts);
    let r_ring = analyze_rust_source("dp_ring.rs", masked_ring, &zen2, &all, opts);
    let r_seq = analyze_rust_source("seq.rs", streaming_seq, &zen2, &all, opts);

    let bad_p1 = r_bad
        .findings
        .iter()
        .filter(|f| f.rule == PerfRule::Perf01 && f.severity == PerfSeverity::High)
        .count();
    let ring_p1 = r_ring.findings.iter().filter(|f| f.rule == PerfRule::Perf01).count();
    let seq_p1 = r_seq.findings.iter().filter(|f| f.rule == PerfRule::Perf01).count();

    assert!(bad_p1 >= 1, "unmasked DP must trigger HIGH PERF-01: {:?}", r_bad.findings);
    assert_eq!(ring_p1, 0, "& 511 16KiB ring must have 0 PERF-01: {:?}", r_ring.findings);
    assert_eq!(seq_p1, 0, "streaming sequential code must have 0 PERF-01: {:?}", r_seq.findings);
    assert_ne!(bad_p1, ring_p1, "counterfactual knockout: unmasked vs masked ring");
    assert_ne!(bad_p1, seq_p1, "counterfactual knockout: unmasked vs streaming");
}

#[test]
fn tri_oracle_perf05_transitive_prev6_vs_acyclic_simd_knockout() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let chase = r#"
pub struct Scratch { pub prev6: Vec<u32> }
pub fn probe_chain(scratch: &Scratch, mut entry: u32, epoch_base: u32, max_hops: usize) -> u32 {
    let mut acc = 0u32;
    for _ in 0..max_hops {
        let Some(cpos_u32) = (entry & 0x00ff_ffff).checked_sub(epoch_base) else { break; };
        let cpos = cpos_u32 as usize;
        let next_e = scratch.prev6[cpos];
        acc ^= next_e;
        entry = next_e;
    }
    acc
}
"#;
    let simd_acyclic = r#"
pub fn sum_8(a: &[u32; 8], b: &[u32; 8], out: &mut [u32; 8]) {
    for k in 0..8 {
        let av = a[k];
        let bv = b[k];
        out[k] = av.wrapping_add(bv);
    }
}
"#;
    let r_chase = analyze_rust_source("chase.rs", chase, &zen2, &all, opts);
    let r_simd = analyze_rust_source("simd.rs", simd_acyclic, &zen2, &all, opts);
    let c_p5 = r_chase
        .findings
        .iter()
        .filter(|f| f.rule == PerfRule::Perf05 && f.severity == PerfSeverity::High)
        .count();
    let s_p5 = r_simd.findings.iter().filter(|f| f.rule == PerfRule::Perf05).count();
    assert!(c_p5 >= 1, "transitive prev6 chain must trigger PERF-05: {:?}", r_chase.findings);
    assert_eq!(s_p5, 0, "0..8 SIMD loop must have 0 PERF-05: {:?}", r_simd.findings);
    assert_ne!(c_p5, s_p5, "counterfactual knockout: transitive chase vs 0..8 SIMD");
}

#[test]
fn tri_oracle_dead_kernel_01_knockout_and_wire_contract() {
    let tmp = std::env::temp_dir().join("zc_tri_oracle_dead_k_test");
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir");
    fs::write(
        tmp.join("demo_kernels.rs"),
        concat!(
            "pub fn live_k(x: u32) -> u32 { x.wrapping_add(1) }\n",
            "pub fn dead_stub(x: u32) -> u32 { x.wrapping_add(2) }\n",
            "pub fn register_accel() -> bool { false }\n",
            "#[cfg(test)] mod tests { use super::*; fn t() { let _ = dead_stub(1); } }\n",
        ),
    )
    .expect("write kernels");
    fs::write(tmp.join("lib.rs"), "pub fn entry(x: u32) -> u32 { live_k(x) }\n").expect("write lib");

    let dead = detect_dead_kernels(&tmp, &[]);
    assert_eq!(dead.len(), 1, "expected exactly 1 dead kernel: {dead:?}");
    assert_eq!(dead[0].code, "DEAD-KERNEL-01");
    assert_eq!(dead[0].severity, FindingSeverity::High);
    assert_eq!(dead[0].fn_name, "dead_stub");

    // Wire dead_stub into lib.rs -> counterfactual knockout drops DEAD-KERNEL-01 to 0.
    fs::write(
        tmp.join("lib.rs"),
        "pub fn entry(x: u32) -> u32 { live_k(x).wrapping_add(run_dead_stub(x)) }\n",
    )
    .expect("write wired lib");
    let wired = detect_dead_kernels(&tmp, &[]);
    assert_eq!(wired.len(), 0, "wired kernel must clear DEAD-KERNEL-01: {wired:?}");
    assert_ne!(dead.len(), wired.len());

    // Validate CatalyzeCrateReport JSON parsing + --catalyze-json CLI ingestion.
    let cat_json = concat!(
        r#"{"schema":"tri_oracle_catalyze_v1","root":"demo","cpu":"zen2_rome","elapsed_ms":1.25,"#,
        r#""compiled":[{"fn_name":"live_k","file":"demo_kernels.rs","line":1,"et_exec_cycles":4,"#,
        r#""reg_pressure":{"peak_gprs":2,"max_gprs":16,"peak_vecs":0,"max_vecs":16},"spill_count":0}],"#,
        r#""blockers":[{"fn_name":"hot_mod","file":"lib.rs","line":9,"error_kind":"DivByZero","#,
        r#""detail":"stride mod"}],"summary":{"total_fns":3,"compiled_count":1,"blocker_count":1,"#,
        r#""skipped_count":1,"lowering_mass_permille":500}}"#,
    );
    let parsed = parse_catalyze_json(cat_json).expect("parse valid catalyze v1");
    assert_eq!(parsed.schema, CATALYZE_SCHEMA_V1);
    assert_eq!(parsed.summary.lowering_mass_permille, 500);
    assert_eq!(parsed.blockers[0].error_kind, BlockerErrorKind::DivByZero);
    assert!(parse_catalyze_json("{\"schema\":\"wrong_v0\"}").is_err());

    let cat_file = tmp.join("cat.json");
    fs::write(&cat_file, cat_json).expect("write cat.json");
    let (rep, rc) = run_zero_check(&tmp, Some(&cat_file), None);
    assert_eq!(rep.schema, CHECK_SCHEMA_V1);
    assert_eq!(rep.lowering_mass_permille, 500);
    assert_eq!(rep.hot_blockers.len(), 1);
    assert_eq!(rc, 0, "clean wired crate must exit 0: {rep:?}");
    assert_eq!(check_exit_code(&rep, Some(1000), 0), if rep.m_obs_permille < 1000 { 1 } else { 0 });
    assert_eq!(permille_ratio(3, 4), 750);
    assert_eq!(permille_ratio(0, 0), 0);

    // CLI --catalyze-json + --format json end-to-end check.
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_zero-check"));
    let out = Command::new(&bin)
        .arg(&tmp)
        .args(["--format", "json", "--catalyze-json"])
        .arg(&cat_file)
        .output()
        .expect("run zero-check --format json --catalyze-json");
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"lowering_mass_permille\":500"));
    assert!(stdout.contains("\"error_kind\":\"DivByZero\""));

    let _ = fs::remove_dir_all(&tmp);
}
