use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};
use zero_check::abstract_eval::ArchProfile;
use zero_check::catalyze::catalyze_rust_source;
use zero_check::perf_lint::{resolve_cpu_profile, PerfOptions};
use zero_check::rust_fe::verify_rust_functions;
use zero_check::simd_fuzz::RefineConfig;
use zero_check::tri_oracle::{run_zero_check, BlockerErrorKind};

fn temp_crate_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("zchk_sov_{tag}_{}_{nanos}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("create temp crate src");
    dir
}

#[test]
fn law1_strathern_split_invariance_and_anti_goodhart() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    // 40 2-line proven scalar helpers + 1 censored depth-2 &[u8] hot loop.
    // Unweighted counting would report 40/41 = 975 permille; loop-weighted M_obs MUST stay < 200.
    let mut src = String::new();
    for k in 0..40usize {
        src.push_str(&format!(
            "/// @domain x: 0..=1000\npub fn tiny_helper_{k:02}(x: u32) -> u32 {{ x.wrapping_add({k}) }}\n"
        ));
    }
    src.push_str(concat!(
        "pub fn censored_d2_kernel(buf: &[u8], rows: usize, cols: usize) -> u32 {\n",
        "    let mut acc = 0u32;\n",
        "    for r in 0..rows {\n",
        "        for c in 0..cols {\n",
        "            acc = acc.wrapping_add((buf[r] ^ buf[c]) as u32);\n",
        "        }\n",
        "    }\n",
        "    acc\n",
        "}\n",
    ));

    let rep = catalyze_rust_source("strathern.rs", &src, &zen2, opts);
    assert_eq!(rep.proven_fns, 40, "all 40 scalar helpers must prove");
    assert_eq!(rep.censored_hot_loops, 1, "depth-2 loop must remain censored");
    assert!(
        rep.m_obs_permille < 200,
        "Strathern anti-Goodhart failed: 40 tiny helpers inflated m_obs={} (pw={} cw={})",
        rep.m_obs_permille,
        rep.proven_core_weight,
        rep.censored_core_weight
    );

    // Pure wrapper splitting invariance: omega(f1) + omega(f2) + omega(pure_wrapper) == omega(combined).
    let combined = concat!(
        "pub fn fused(a: &[u8; 16], out: &mut [u8; 16]) {\n",
        "    for i in 0..16 { out[i] = a[i].wrapping_add(1); }\n",
        "    for i in 0..16 { out[i] = out[i] ^ 0x5A; }\n",
        "}\n",
    );
    let split = concat!(
        "pub fn part_a(a: &[u8; 16], out: &mut [u8; 16]) {\n",
        "    for i in 0..16 { out[i] = a[i].wrapping_add(1); }\n",
        "}\n",
        "pub fn part_b(out: &mut [u8; 16]) {\n",
        "    for i in 0..16 { out[i] = out[i] ^ 0x5A; }\n",
        "}\n",
        "pub fn pure_wrap(a: &[u8; 16], out: &mut [u8; 16]) {\n",
        "    part_a(a, out);\n",
        "    part_b(out);\n",
        "}\n",
    );
    let r_comb = catalyze_rust_source("comb.rs", combined, &zen2, opts);
    let r_split = catalyze_rust_source("split.rs", split, &zen2, opts);
    assert!(r_comb.proven_core_weight > 0, "fused kernel must have positive weight");
    assert_eq!(
        r_comb.proven_core_weight, r_split.proven_core_weight,
        "Strathern split-invariance violated: fused_w={} split_w={}",
        r_comb.proven_core_weight, r_split.proven_core_weight
    );
}

#[test]
fn law2_matzinger_damage_knockout_and_top_censored_ranking() {
    let dir_censored = temp_crate_dir("matz_censored");
    let dir_proven = temp_crate_dir("matz_proven");

    let common_helpers = concat!(
        "/// @domain x: 0..=100\npub fn h1(x: u32) -> u32 { x.wrapping_add(1) }\n",
        "/// @domain x: 0..=100\npub fn h2(x: u32) -> u32 { x.wrapping_add(2) }\n",
    );
    // Depth-1 censored loop appears FIRST both alphabetically (aaa_depth1) and by line number,
    // while depth-2 loop (zzz_depth2) has far higher omega(f) and MUST rank first in top_censored_loops[0].
    let src_censored = format!(
        "{common_helpers}\n\
         pub fn aaa_depth1_loop(buf: &[u8], n: usize) -> u32 {{\n\
             let mut s = 0u32;\n\
             for i in 0..n {{ s = s.wrapping_add(buf[i] as u32); }}\n\
             s\n\
         }}\n\
         pub fn zzz_depth2_loop(buf: &[u8], rows: usize, cols: usize) -> u32 {{\n\
             let mut s = 0u32;\n\
             for r in 0..rows {{\n\
                 for c in 0..cols {{\n\
                     s = s.wrapping_add((buf[r] ^ buf[c]) as u32);\n\
                 }}\n\
             }}\n\
             s\n\
         }}\n"
    );
    let src_proven = format!(
        "{common_helpers}\n\
         pub fn aaa_depth1_loop(buf: &[u8], n: usize) -> u32 {{\n\
             let mut s = 0u32;\n\
             for i in 0..n {{ s = s.wrapping_add(buf[i] as u32); }}\n\
             s\n\
         }}\n\
         pub fn zzz_depth2_loop(buf: &[u8; 16]) -> u32 {{\n\
             let mut s = 0u32;\n\
             for r in 0..16 {{\n\
                 for c in 0..16 {{\n\
                     s = s.wrapping_add((buf[r] ^ buf[c]) as u32);\n\
                 }}\n\
             }}\n\
             s\n\
         }}\n"
    );

    fs::write(dir_censored.join("src/lib.rs"), &src_censored).expect("write censored crate");
    fs::write(dir_proven.join("src/lib.rs"), &src_proven).expect("write proven crate");

    let (rep_c, _) = run_zero_check(&dir_censored.join("src"), None, None);
    let (rep_p, _) = run_zero_check(&dir_proven.join("src"), None, None);

    assert_ne!(
        rep_c.m_obs_permille, rep_p.m_obs_permille,
        "Matzinger knockout: proving depth-2 loop must change m_obs_permille"
    );
    assert!(
        rep_p.m_obs_permille.saturating_sub(rep_c.m_obs_permille) > 600,
        "Matzinger knockout must shift m_obs_permille by > 600 permille: censored={} proven={}",
        rep_c.m_obs_permille,
        rep_p.m_obs_permille
    );
    let top0 = rep_c
        .top_censored_loops
        .first()
        .expect("censored crate must report top_censored_loops[0]");
    assert_eq!(
        top0.fn_name, "zzz_depth2_loop",
        "top_censored_loops[0] must rank highest-omega d2 above earlier d1: {:?}",
        rep_c.top_censored_loops
    );

    let _ = fs::remove_dir_all(&dir_censored);
    let _ = fs::remove_dir_all(&dir_proven);
}

#[test]
fn law3_klein_safety_brake_host_shell_and_standalone_inner_loop_soundness() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    // 1. Matzinger Safety Brake: &[u8] fn with Vec::push inside loop MUST stay in censored Core,
    //    even if named `format_*` and placed inside `bin/`.
    let disguised_kernel = concat!(
        "pub fn format_packet(buf: &[u8], n: usize, out: &mut Vec<u8>) {\n",
        "    for i in 0..n {\n",
        "        out.push(buf[i] ^ 0xA5);\n",
        "    }\n",
        "}\n",
    );
    let r_brake = catalyze_rust_source("src/bin/tool.rs", disguised_kernel, &zen2, opts);
    assert_eq!(r_brake.host_shell_fns, 0, "Safety Brake must block HostShell exemption for &[u8] loops");
    assert!(r_brake.censored_hot_loops >= 1, "disguised &[u8] Vec::push loop must be censored");
    assert!(
        r_brake.m_obs_permille < 500,
        "censored disguised kernel must keep m_obs_permille < 500, got {}",
        r_brake.m_obs_permille
    );

    // 2. Positive HostShell cut: pure CLI / std::fs / format! glue with no numeric slices or bit-math loops.
    let pure_shell = concat!(
        "pub fn render_summary(path: &std::path::Path, names: &[String]) -> String {\n",
        "    let _ = std::fs::read_to_string(path);\n",
        "    let mut out = String::new();\n",
        "    for name in names {\n",
        "        out.push_str(&format!(\"{name}\\n\"));\n",
        "    }\n",
        "    out\n",
        "}\n",
    );
    let r_shell = catalyze_rust_source("src/bin/cli.rs", pure_shell, &zen2, opts);
    assert_eq!(r_shell.host_shell_fns, 1, "pure CLI/fs/format! shell must classify as HostShell");
    assert_eq!(r_shell.censored_hot_loops, 0, "pure HostShell must add 0 censored hot loops");
    assert_eq!(r_shell.censored_core_weight, 0, "pure HostShell must add 0 censored Core weight");

    // 3. Standalone pure inner numeric loop inside shell orchestrator vs mutated pre-loop OOB orchestrator.
    let valid_orch = concat!(
        "pub fn orchestrate_clean(buf: &[u8; 64], out: &mut [u8; 64], log_path: &std::path::Path) -> u32 {\n",
        "    let _ = std::fs::read_to_string(log_path);\n",
        "    let mut acc = 0u32;\n",
        "    for i in 0..64 {\n",
        "        let v = buf[i].wrapping_add(1);\n",
        "        out[i] = v;\n",
        "        acc = acc.wrapping_add(v as u32);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let r_valid = catalyze_rust_source("orch_ok.rs", valid_orch, &zen2, opts);
    assert_eq!(r_valid.censored_hot_loops, 0, "standalone pure inner loop must prove without censorship");
    assert!(r_valid.proven_fns >= 1, "standalone pure inner loop must credit proven_fns");
    assert_eq!(r_valid.m_obs_permille, 1000, "fully proven standalone inner loop must yield 1000 permille");

    // Watchpoint #1 adversarial knockout: skipped pre-loop mutation of `n` MUST abort extraction!
    let mutated_orch = concat!(
        "/// @domain n: 0..=32\n",
        "pub fn orchestrate_mutated_oob(buf: &[u8; 64], mut n: usize, log_path: &std::path::Path) -> u32 {\n",
        "    let _ = std::fs::read_to_string(log_path);\n",
        "    n = 128;\n",
        "    let mut acc = 0u32;\n",
        "    for i in 0..n {\n",
        "        acc = acc.wrapping_add(buf[i] as u32);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let r_mut = catalyze_rust_source("orch_mut.rs", mutated_orch, &zen2, opts);
    assert_eq!(
        r_mut.censored_hot_loops, 1,
        "mutated pre-loop precondition MUST abort standalone extraction and keep loop censored"
    );
    assert_eq!(r_mut.m_obs_permille, 0, "mutated pre-loop OOB orchestrator must score 0 permille");
    assert_ne!(
        r_valid.m_obs_permille, r_mut.m_obs_permille,
        "soundness knockout: clean vs mutated pre-loop orchestrator must diverge"
    );
}

#[test]
fn law4_dead_kernel_weight_subtraction_knockout() {
    let dir_dead = temp_crate_dir("dead_w_stub");
    let dir_live = temp_crate_dir("dead_w_live");
    let kernel_src = concat!(
        "pub fn heavy_kernel(buf: &[u8; 16]) -> u32 {\n",
        "    let mut acc = 0u32;\n",
        "    for r in 0..16 {\n",
        "        for c in 0..16 {\n",
        "            acc = acc.wrapping_add((buf[r] ^ buf[c]) as u32);\n",
        "        }\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let lib_dead = concat!(
        "pub mod my_kernels;\n",
        "pub fn live_censored(buf: &[u8], n: usize) -> u32 {\n",
        "    let mut s = 0u32;\n",
        "    for i in 0..n { s = s.wrapping_add(buf[i] as u32); }\n",
        "    s\n",
        "}\n",
    );
    let lib_live = format!(
        "{lib_dead}\npub fn call_heavy(buf: &[u8; 16]) -> u32 {{ my_kernels::heavy_kernel(buf) }}\n"
    );
    fs::write(dir_dead.join("src/my_kernels.rs"), kernel_src).expect("write dead kernels");
    fs::write(dir_dead.join("src/lib.rs"), lib_dead).expect("write dead lib");
    fs::write(dir_live.join("src/my_kernels.rs"), kernel_src).expect("write live kernels");
    fs::write(dir_live.join("src/lib.rs"), &lib_live).expect("write live lib");

    let (rep_dead, code_dead) = run_zero_check(&dir_dead.join("src"), None, None);
    let (rep_live, _) = run_zero_check(&dir_live.join("src"), None, None);

    assert_eq!(code_dead, 1, "DEAD-KERNEL-01 must fail exit code");
    assert!(
        rep_dead.findings.iter().any(|f| f.code == "DEAD-KERNEL-01"),
        "unreferenced kernel must emit DEAD-KERNEL-01"
    );
    assert_eq!(
        rep_dead.m_obs_permille, 0,
        "dead kernel weight must be subtracted from proven_core_weight so m_obs_permille == 0, got {}",
        rep_dead.m_obs_permille
    );
    assert!(
        rep_live.m_obs_permille > 700,
        "wiring heavy_kernel live must lift m_obs_permille > 700, got {}",
        rep_live.m_obs_permille
    );
    assert_ne!(rep_dead.m_obs_permille, rep_live.m_obs_permille);

    let _ = fs::remove_dir_all(&dir_dead);
    let _ = fs::remove_dir_all(&dir_live);
}

#[test]
fn law5_nested_inner_credit_and_zero_loop_anti_goodhart() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let unfactored = concat!(
        "pub fn outer_raw(buf: &[i64], rows: usize, cols: usize) -> i64 {\n",
        "    let mut acc = 0i64;\n",
        "    for r in 0..rows {\n",
        "        for c in 0..cols {\n",
        "            acc = acc.wrapping_add(buf[r] ^ buf[c]);\n",
        "        }\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let factored = concat!(
        "/// @domain seed: 0..=1000\n",
        "pub fn lane_mix_x8(a: &[i64; 8], b: &[i64; 8], seed: i64, out: &mut [i64; 8]) {\n",
        "    for l in 0..8 {\n",
        "        let d = b[l].wrapping_sub(a[l]);\n",
        "        out[l] = (a[l] ^ d).wrapping_add(seed);\n",
        "    }\n",
        "}\n",
        "pub fn outer_factored(a: &[i64; 8], b: &[i64; 8], rows: usize, cols: usize) -> i64 {\n",
        "    let mut out = [0i64; 8];\n",
        "    for r in 0..rows {\n",
        "        for c in 0..cols {\n",
        "            let seed = ((r ^ c) & 1023) as i64;\n",
        "            lane_mix_x8(a, b, seed, &mut out);\n",
        "        }\n",
        "    }\n",
        "    out[0]\n",
        "}\n",
    );
    let fake_zero_loop = concat!(
        "/// @domain x: 0..=1000\n",
        "pub fn tiny_scalar(x: u32) -> u32 { x.wrapping_add(1) }\n",
        "pub fn outer_fake(buf: &[u8], rows: usize, cols: usize) -> u32 {\n",
        "    let mut acc = 0u32;\n",
        "    for r in 0..rows {\n",
        "        for c in 0..cols {\n",
        "            let v = tiny_scalar((buf[r] ^ buf[c]) as u32);\n",
        "            acc = acc.wrapping_add(v);\n",
        "        }\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let with_unproven_dyn = format!(
        "{factored}\n\
         pub fn extra_dyn_bad(buf: &[u8], rows: usize, cols: usize) -> u32 {{\n\
             let mut acc = 0u32;\n\
             for r in 0..rows {{\n\
                 for c in 0..cols {{\n\
                     acc = acc.wrapping_add((buf[r] ^ buf[c]) as u32);\n\
                 }}\n\
             }}\n\
             acc\n\
         }}\n"
    );

    let r_raw = catalyze_rust_source("raw.rs", unfactored, &zen2, opts);
    let r_fac = catalyze_rust_source("fac.rs", factored, &zen2, opts);
    let r_fake = catalyze_rust_source("fake.rs", fake_zero_loop, &zen2, opts);
    let r_inj = catalyze_rust_source("inj.rs", &with_unproven_dyn, &zen2, opts);

    assert_eq!(r_raw.m_obs_permille, 0, "unfactored outer loop must score 0");
    assert!(
        r_fac.proven_core_weight > r_raw.proven_core_weight && r_fac.m_obs_permille >= 900,
        "factored nested proven kernel must get 16^depth credit: m_obs={} pw={} cw={}",
        r_fac.m_obs_permille, r_fac.proven_core_weight, r_fac.censored_core_weight
    );
    assert_ne!(r_raw.m_obs_permille, r_fac.m_obs_permille);
    assert!(
        r_fake.censored_hot_loops >= 1 && r_fake.m_obs_permille < 50,
        "0-loop scalar helper must get 0 * 16^depth credit: m_obs={} pw={} cw={}",
        r_fake.m_obs_permille, r_fake.proven_core_weight, r_fake.censored_core_weight
    );
    assert_ne!(r_fac.m_obs_permille, r_fake.m_obs_permille);
    assert!(
        r_inj.m_obs_permille < r_fac.m_obs_permille,
        "injecting unproven dynamic-index loop must drop m_obs_permille: fac={} inj={}",
        r_fac.m_obs_permille, r_inj.m_obs_permille
    );
    assert_ne!(r_fac.m_obs_permille, r_inj.m_obs_permille);
}

#[test]
fn law6_transitive_proven_dispatch_and_register_spill_prescription_knockout() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let proven_core = concat!(
        "/// @domain seed: 0..=1000\n",
        "pub fn proven_core(a: &[i64; 8], b: &[i64; 8], seed: i64, out: &mut [i64; 8]) {\n",
        "    for l in 0..8 {\n",
        "        let d = b[l].wrapping_sub(a[l]);\n",
        "        out[l] = (a[l] ^ d).wrapping_add(seed);\n",
        "    }\n",
        "}\n",
    );
    let chain_3 = format!(
        "{proven_core}\
         pub fn row_helper(a: &[i64; 8], b: &[i64; 8], cols: usize, out: &mut [i64; 8]) {{\n\
             for c in 0..cols {{ proven_core(a, b, (c & 1023) as i64, out); }}\n\
         }}\n\
         pub fn outer_loop(a: &[i64; 8], b: &[i64; 8], rows: usize, cols: usize) -> i64 {{\n\
             let mut out = [0i64; 8];\n\
             for _r in 0..rows {{ row_helper(a, b, cols, &mut out); }}\n\
             out[0]\n\
         }}\n"
    );
    let chain_4 = format!(
        "{proven_core}\
         pub fn row_helper(a: &[i64; 8], b: &[i64; 8], cols: usize, out: &mut [i64; 8]) {{\n\
             for c in 0..cols {{ proven_core(a, b, (c & 1023) as i64, out); }}\n\
         }}\n\
         pub fn thin_wrap(a: &[i64; 8], b: &[i64; 8], cols: usize, out: &mut [i64; 8]) {{\n\
             row_helper(a, b, cols, out);\n\
         }}\n\
         pub fn outer_loop(a: &[i64; 8], b: &[i64; 8], rows: usize, cols: usize) -> i64 {{\n\
             let mut out = [0i64; 8];\n\
             for _r in 0..rows {{ thin_wrap(a, b, cols, &mut out); }}\n\
             out[0]\n\
         }}\n"
    );
    let unverified_chain = concat!(
        "pub fn proven_core(buf: &[u8], n: usize) -> i64 {\n",
        "    let mut acc = 0i64;\n",
        "    for l in 0..n { acc = acc.wrapping_add(buf[l] as i64); }\n",
        "    acc\n",
        "}\n",
        "pub fn row_helper(buf: &[u8], cols: usize) -> i64 {\n",
        "    let mut acc = 0i64;\n",
        "    for c in 0..cols { acc = acc.wrapping_add(proven_core(buf, c)); }\n",
        "    acc\n",
        "}\n",
        "pub fn thin_wrap(buf: &[u8], cols: usize) -> i64 { row_helper(buf, cols) }\n",
        "pub fn outer_loop(buf: &[u8], rows: usize, cols: usize) -> i64 {\n",
        "    let mut acc = 0i64;\n",
        "    for _r in 0..rows { acc = acc.wrapping_add(thin_wrap(buf, cols)); }\n",
        "    acc\n",
        "}\n",
    );
    let self_rec = concat!(
        "pub fn rec_helper(buf: &[u8], n: usize) -> i64 {\n",
        "    let mut acc = 0i64;\n",
        "    for i in 0..n {\n",
        "        acc = acc.wrapping_add(buf[i] as i64);\n",
        "        if i > 0 { acc = acc.wrapping_add(rec_helper(buf, i - 1)); }\n",
        "    }\n",
        "    acc\n",
        "}\n",
        "pub fn outer_rec(buf: &[u8], rows: usize, cols: usize) -> i64 {\n",
        "    let mut acc = 0i64;\n",
        "    for _r in 0..rows { acc = acc.wrapping_add(rec_helper(buf, cols)); }\n",
        "    acc\n",
        "}\n",
    );

    let r3 = catalyze_rust_source("c3.rs", &chain_3, &zen2, opts);
    let r4 = catalyze_rust_source("c4.rs", &chain_4, &zen2, opts);
    let ru = catalyze_rust_source("unv.rs", unverified_chain, &zen2, opts);
    let rr = catalyze_rust_source("rec.rs", self_rec, &zen2, opts);

    assert!(
        r3.m_obs_permille >= 900 && r3.censored_hot_loops == 0,
        "3-hop proven dispatch must clear >=900 with 0 censored loops: m_obs={} cens={}",
        r3.m_obs_permille, r3.censored_hot_loops
    );
    assert!(
        r4.m_obs_permille >= 900 && r4.censored_hot_loops == 0,
        "4-hop proven dispatch must clear >=900 with 0 censored loops: m_obs={} cens={}",
        r4.m_obs_permille, r4.censored_hot_loops
    );
    assert_eq!(ru.m_obs_permille, 0, "unverified chain must score 0, got {}", ru.m_obs_permille);
    assert_eq!(rr.m_obs_permille, 0, "self-recursive helper must get 0 credit, got {}", rr.m_obs_permille);
    assert_ne!(r3.m_obs_permille, ru.m_obs_permille);
    assert_ne!(r4.m_obs_permille, ru.m_obs_permille);
    assert_ne!(r4.m_obs_permille, rr.m_obs_permille);

    let mut spill_src = String::new();
    for i in 0..20usize {
        spill_src.push_str(&format!("/// @domain a{i}: 0..=100\n"));
    }
    spill_src.push_str("pub fn spill_20_params(");
    for i in 0..20usize {
        if i > 0 { spill_src.push_str(", "); }
        spill_src.push_str(&format!("a{i}: i64"));
    }
    spill_src.push_str(") -> (");
    for i in 0..20usize {
        if i > 0 { spill_src.push_str(", "); }
        spill_src.push_str("i64");
    }
    spill_src.push_str(") {\n    (");
    for i in 0..20usize {
        if i > 0 { spill_src.push_str(", "); }
        spill_src.push_str(&format!("a{i}"));
    }
    spill_src.push_str(")\n}\n");

    let clean_src = concat!(
        "/// @domain a0: 0..=100\n",
        "/// @domain a1: 0..=100\n",
        "/// @domain a2: 0..=100\n",
        "/// @domain a3: 0..=100\n",
        "pub fn clean_4_params(a0: i64, a1: i64, a2: i64, a3: i64) -> i64 {\n",
        "    a0.wrapping_add(a1).wrapping_add(a2).wrapping_add(a3)\n",
        "}\n",
    );

    let fe_spill = verify_rust_functions(
        "spill.rs", &spill_src, ArchProfile::X86_64Avx2, RefineConfig::default(),
    );
    let fe_clean = verify_rust_functions(
        "clean.rs", clean_src, ArchProfile::X86_64Avx2, RefineConfig::default(),
    );
    assert!(fe_clean.failed.is_empty(), "4-param clean fn must verify without spill");
    assert_ne!(fe_spill.failed.len(), fe_clean.failed.len());
    let fail = fe_spill.failed.iter().find(|f| f.fn_name == "spill_20_params")
        .expect("20-param fn must fail with RegisterSpill");
    let presc = fail.spill_prescription().expect("spill_prescription must be Some");
    assert!(presc.contains("optimal_lanes_for_elem_bytes"), "missing lane hint: {presc}");
    assert!(presc.contains("<= 14 GPRs"), "missing GPR bound: {presc}");
    assert!(presc.contains("<= 16 YMMs"), "missing YMM bound: {presc}");
    let poc = fail.poc_test.as_deref().expect("RegisterSpill poc_test must be Some");
    assert!(poc.contains("optimal_lanes_for_elem_bytes"), "poc missing prescription: {poc}");

    let dir_spill = temp_crate_dir("law6_spill");
    let dir_clean = temp_crate_dir("law6_clean");
    fs::write(dir_spill.join("src/lib.rs"), &spill_src).expect("write spill lib");
    fs::write(dir_clean.join("src/lib.rs"), clean_src).expect("write clean lib");

    let (zc_spill, _) = run_zero_check(&dir_spill.join("src"), None, None);
    let (zc_clean, _) = run_zero_check(&dir_clean.join("src"), None, None);
    let blk = zc_spill.hot_blockers.iter()
        .find(|b| b.error_kind == BlockerErrorKind::RegisterSpill && b.fn_name == "spill_20_params")
        .expect("run_zero_check must surface RegisterSpill hot_blocker");
    assert!(blk.detail.contains("optimal_lanes_for_elem_bytes"), "blocker detail: {}", blk.detail);
    assert!(blk.detail.contains("<= 14 GPRs"), "blocker GPR bound: {}", blk.detail);
    assert!(blk.detail.contains("<= 16 YMMs"), "blocker YMM bound: {}", blk.detail);
    let summary = zc_spill.format_summary(0, 1, 25);
    assert!(summary.contains("[HOT-BLOCKER][RegisterSpill]"), "summary missing HOT-BLOCKER:\n{summary}");
    assert!(summary.contains("optimal_lanes_for_elem_bytes"), "summary missing hint:\n{summary}");
    assert!(
        zc_clean.hot_blockers.iter().all(|b| b.error_kind != BlockerErrorKind::RegisterSpill),
        "4-param clean crate must have 0 RegisterSpill blockers"
    );
    assert_ne!(zc_spill.hot_blockers.len(), zc_clean.hot_blockers.len());

    let _ = fs::remove_dir_all(&dir_spill);
    let _ = fs::remove_dir_all(&dir_clean);
}
