use std::path::Path;
use std::process::Command;
use zero_check::{
    admit_linter_rewrite, catalyze_crate_dir, catalyze_rust_source, classify_protocol_wrapper_ty,
    monomorphize_rust_source, morphism_rule_name, resolve_const_generic_default, rule_code_to_id,
    synthesize_linter_morphisms, verify_poll_mealy_source, verify_rust_functions_mono, ArchProfile,
    BlockerEntry, BlockerErrorKind, CensoredLoopEntry, CheckFinding, FindingSeverity,
    LinterMorphism, PerfOptions, PollMealyFrame, PollStep, ProtocolWrapperKind, ProvenCertEntry,
    RefineConfig, RustFeOptions, ZeroCheckReport, CHECK_SCHEMA_V1, MAX_POLL_MEALY_REGS,
    MORPH_RULE_REG_SPILL, POLL_MEALY_CACHE_LINE_BYTES,
};

#[test]
fn law1_poll_mealy_cache_line_abi_and_cousot_cross_yield_knockout() {
    assert_eq!(core::mem::size_of::<PollMealyFrame<MAX_POLL_MEALY_REGS>>(), POLL_MEALY_CACHE_LINE_BYTES);
    assert_eq!(core::mem::align_of::<PollMealyFrame<MAX_POLL_MEALY_REGS>>(), POLL_MEALY_CACHE_LINE_BYTES);
    assert!(PollMealyFrame::<7>::fits_single_cache_line());
    assert!(!PollMealyFrame::<8>::fits_single_cache_line());
    assert_ne!(
        PollMealyFrame::<7>::fits_single_cache_line(),
        PollMealyFrame::<8>::fits_single_cache_line()
    );

    let f0 = PollMealyFrame::<7>::new(16);
    assert_eq!(f0.state_tag, 0);
    assert_eq!(f0.io_credit, 16);
    let y = PollStep::YieldIo { next_tag: 1, op_kind: 2, buf_len: 64 };
    let ok = PollStep::ReadyOk { ret_bits: 42 };
    let er = PollStep::ReadyErr { err_code: 7 };
    assert_ne!(y, ok);
    assert_ne!(ok, er);

    let opts = RustFeOptions {
        skip_cfg_test: false,
        enforce_reg_budget: true,
        interprocedural_reachability: false,
    };
    let safe_async = concat!(
        "pub async fn ws_read_immutable(sock: &mut Stream, buf: &[u8], frame_len: usize) -> u8 {\n",
        "    if frame_len == 0 || frame_len > buf.len() { return 0; }\n",
        "    sock.flush().await;\n",
        "    buf[frame_len - 1]\n",
        "}\n",
    );
    let bad_mut_await = concat!(
        "pub async fn ws_read_mut_havoc(sock: &mut Stream, mut buf: Vec<u8>, frame_len: usize) -> u8 {\n",
        "    if frame_len == 0 || frame_len > buf.len() { return 0; }\n",
        "    sock.read_buf(&mut buf).await;\n",
        "    buf[frame_len - 1]\n",
        "}\n",
    );

    let rep_safe = verify_poll_mealy_source(
        "safe_async.rs", safe_async, ArchProfile::X86_64Avx2, RefineConfig::default(), opts,
    );
    let rep_bad = verify_poll_mealy_source(
        "bad_async.rs", bad_mut_await, ArchProfile::X86_64Avx2, RefineConfig::default(), opts,
    );

    assert_eq!(rep_safe.summaries.len(), 1);
    assert_eq!(rep_safe.summaries[0].await_points, 1);
    assert!(rep_safe.summaries[0].fits_cache_line);
    assert!(rep_safe.proof_report.failed.is_empty(), "immutable slice across .await must verify");
    assert!(!rep_safe.proof_report.proven.is_empty());

    assert_eq!(rep_bad.summaries.len(), 1);
    assert!(rep_bad.summaries[0].invalidated_across_yield.contains(&String::from("buf")));
    assert!(!rep_bad.proof_report.failed.is_empty(), "&mut buf across .await must fail OOB");
    assert_ne!(rep_safe.proof_report.failed.len(), rep_bad.proof_report.failed.len());
}

#[test]
fn law2_mir_mono_protocol_wrappers_and_soundness_knockout() {
    assert_eq!(classify_protocol_wrapper_ty("Lease"), Some(ProtocolWrapperKind::ImmutableSlice));
    assert_eq!(classify_protocol_wrapper_ty("LeaseMut"), Some(ProtocolWrapperKind::MutableSlice));
    assert_eq!(classify_protocol_wrapper_ty("Vector"), Some(ProtocolWrapperKind::ResizableBuffer));
    assert_eq!(resolve_const_generic_default("bool", None), Some(1));
    assert_eq!(resolve_const_generic_default("usize", None), Some(16));

    let mono_src = concat!(
        "pub fn decode_http2_hdr<const IS_CLIENT: bool>(payload: impl Lease<[u8]>) -> u32 {\n",
        "    let sl = payload.lease();\n",
        "    if sl.len() < 4 { return 0; }\n",
        "    let raw = u32::from_be_bytes([sl[0], sl[1], sl[2], sl[3]]);\n",
        "    if IS_CLIENT { raw & 0x7FFF_FFFF } else { raw }\n",
        "}\n",
        "pub fn decode_http2_hdr_oob<const IS_CLIENT: bool>(payload: impl Lease<[u8]>) -> u32 {\n",
        "    let sl = payload.lease();\n",
        "    if sl.len() < 3 { return 0; }\n",
        "    let raw = u32::from_be_bytes([sl[0], sl[1], sl[2], sl[3]]);\n",
        "    if IS_CLIENT { raw } else { 0 }\n",
        "}\n",
    );
    let specs = monomorphize_rust_source(mono_src);
    assert_eq!(specs.len(), 2);
    assert_eq!(specs[0].const_generics[0].0, "IS_CLIENT");
    assert_eq!(specs[0].trait_projections[0].concrete_ty, "&[u8]");

    let opts = RustFeOptions::default();
    let rep = verify_rust_functions_mono(
        "http2_hdr.rs", mono_src, ArchProfile::X86_64Avx2, RefineConfig::default(), opts,
    );
    assert!(rep.proven.iter().any(|(n, _)| n == "decode_http2_hdr"));
    assert!(rep.failed.iter().any(|f| f.fn_name == "decode_http2_hdr_oob"));
    assert_ne!(rep.proven.len(), 0);
    assert_ne!(rep.failed.len(), 0);
}

#[test]
fn law3_matzinger_linter_morphism_autoimmune_brake_knockout() {
    assert_eq!(core::mem::size_of::<LinterMorphism>(), 32);
    assert_eq!(rule_code_to_id("PERF-03"), Some(103));
    assert_eq!(rule_code_to_id("TREE-01"), Some(201));
    assert_eq!(morphism_rule_name(MORPH_RULE_REG_SPILL), "RegisterSpill");

    let good = LinterMorphism {
        rule_id: MORPH_RULE_REG_SPILL,
        delta_verified_mass: 64,
        delta_spills: -1,
        delta_wire_bytes: 0,
        delta_p50_us: -2,
    };
    let wire_bloat = LinterMorphism { delta_wire_bytes: 4, ..good };
    let latency_reg = LinterMorphism { delta_p50_us: 1, ..good };
    let zero_gain = LinterMorphism {
        rule_id: 102,
        delta_verified_mass: 0,
        delta_spills: 0,
        delta_wire_bytes: 0,
        delta_p50_us: 0,
    };

    assert!(admit_linter_rewrite(&good, 9, 10));
    assert!(!admit_linter_rewrite(&wire_bloat, 9, 10));
    assert!(!admit_linter_rewrite(&latency_reg, 9, 10));
    assert!(!admit_linter_rewrite(&zero_gain, 10, 10));
    assert_ne!(admit_linter_rewrite(&good, 9, 10), admit_linter_rewrite(&wire_bloat, 9, 10));
    assert_ne!(admit_linter_rewrite(&good, 9, 10), admit_linter_rewrite(&latency_reg, 9, 10));
}

#[test]
fn law4_proven_certs_json_and_token_native_markdown_cli() {
    let mut findings = Vec::new();
    for i in 0..8usize {
        findings.push(CheckFinding {
            code: String::from("PERF-03"),
            severity: FindingSeverity::High,
            file: format!("src/mod_{i}.rs"),
            line: 10 + i,
            fn_name: format!("hot_fn_{i}"),
            detail: String::from("heap allocation (vec![..]) | pipe escaped\nin hot loop"),
            fix_hint: String::from("Reuse &mut scratch Vec + .clear()"),
        });
    }
    let rep = ZeroCheckReport {
        schema: CHECK_SCHEMA_V1,
        root: String::from("src"),
        cpu: String::from("zen2_rome"),
        elapsed_ms: 42.5,
        findings,
        proven_loops: 32,
        censored_hot_loops: 1,
        m_obs_permille: 992,
        lowering_mass_permille: 997,
        top_censored_loops: vec![CensoredLoopEntry {
            file: String::from("src/a.rs"),
            line: 20,
            broken_line: 24,
            fn_name: String::from("loop_a"),
            weight: 48,
            blockers: vec![String::from("MixedSerialScc")],
            fix_hint: String::from("hoist `&obj.field[..n]` before L20 or extract inner step helper at L24"),
        }],
        hot_blockers: vec![BlockerEntry {
            fn_name: String::from("spill_fn"),
            file: String::from("src/b.rs"),
            line: 30,
            error_kind: BlockerErrorKind::RegisterSpill,
            detail: String::from("peak_gprs=16 > 14"),
            fix_hint: String::from("narrow loop lanes by 2x via optimal_lanes_for_elem_bytes"),
        }],
        proven_certs: vec![ProvenCertEntry {
            file: String::from("src/c.rs"),
            fn_name: String::from("fast_kernel"),
            line: 40,
            weight: 64,
        }],
    };

    let morphs = synthesize_linter_morphisms(&rep);
    assert!(!morphs.is_empty());
    assert!(morphs.iter().all(|m| admit_linter_rewrite(m, 1, 2)));

    let js = rep.to_json();
    let md = rep.to_markdown();
    assert!(js.is_ascii() && md.is_ascii());
    assert!(js.contains("\"proven_certs\":[{\"file\":\"src/c.rs\",\"fn_name\":\"fast_kernel\",\"line\":40,\"weight\":64}]"));
    assert!(md.contains("# zero-check Tri-Oracle Report"));
    assert!(md.contains("| Root | CPU | Elapsed_ms | M_obs_Permille | Lowering_Permille |"));
    assert!(md.contains("## Top Censored Loops"));
    assert!(md.contains("## Hot Blockers"));
    assert!(md.contains("## Findings"));
    assert!(md.contains("## Proven Certificates"));
    assert!(md.contains("| src/c.rs | fast_kernel | 40 | 64 |"));
    assert!(md.contains("\\| pipe escaped in hot loop"));
    assert!(md.len() < js.len(), "markdown={} must be smaller than json={}", md.len(), js.len());
    assert_ne!(md, js);

    let sample_cat_md = concat!(
        "# zero-cc Catalyze Report\n\n",
        "| Root | CPU | Elapsed_ms | Core_Permille | Count_Permille | Compiled | Blockers | HostShell | Spills |\n",
        "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n",
        "| /tmp/demo | zen2_rome | 12.5 | 997 | 980 | 40 | 1 | 10 | 0 |\n\n",
        "## Blockers\n\n",
        "| Location | Fn | Kind | Detail |\n",
        "| :--- | :--- | :--- | :--- |\n",
        "| src/k.rs:19 | slow_fn | DivByZero | unproven divisor |\n",
    );
    let parsed_md = zero_check::parse_catalyze_json(sample_cat_md).expect("parse catalyze md");
    assert_eq!(parsed_md.summary.lowering_mass_permille, 997);
    assert_eq!(parsed_md.blockers.len(), 1);
    assert_eq!(parsed_md.blockers[0].fn_name, "slow_fn");

    let bin = env!("CARGO_BIN_EXE_zero-check");
    let src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/common.rs");
    let out_md = Command::new(bin)
        .args(["--no-ledger", "--format", "md"])
        .env("ZERO_ORACLE_DEPTH", "1")
        .arg(&src_dir)
        .output()
        .expect("run zero-check --format md");
    let stdout_md = String::from_utf8_lossy(&out_md.stdout);
    assert!(stdout_md.is_ascii() && stdout_md.contains("# zero-check Tri-Oracle Report"));

    let out_bad = Command::new(bin)
        .args(["--no-ledger", "--format", "xml"])
        .arg(&src_dir)
        .output()
        .expect("run zero-check --format xml");
    assert_eq!(out_bad.status.code(), Some(2), "unknown --format xml must fail closed");
}

#[test]
fn law5_mutual_990_closure_and_cousot_anti_exemption_guards() {
    let (zen2, _) = zero_check::perf_lint::resolve_cpu_profile("zen2_rome", None).expect("zen2");
    let popts = PerfOptions { exclude_cfg_test: true };

    let bad_loops = concat!(
        "pub fn bad_oob(sl: &[u8], n: usize) -> u64 {\n",
        "    let mut s = 0u64;\n",
        "    for i in 0..n { s = s.wrapping_add(sl[i] as u64); }\n",
        "    s\n",
        "}\n",
        "pub fn bad_div(sl: &[u64], d: u64) -> u64 {\n",
        "    let mut s = 0u64;\n",
        "    for &x in sl { s = s.wrapping_add(x / d); }\n",
        "    s\n",
        "}\n",
        "pub fn bad_shift(sl: &[u64], sh: u32) -> u64 {\n",
        "    let mut s = 0u64;\n",
        "    for &x in sl { s = s.wrapping_add(x << sh); }\n",
        "    s\n",
        "}\n",
    );
    let good_loop = concat!(
        "pub fn good_sum(sl: &[u64], sh: u32) -> u64 {\n",
        "    let mut s = 0u64;\n",
        "    let m = sh & 31;\n",
        "    for &x in sl { s = s.wrapping_add((x << m) / 3); }\n",
        "    s\n",
        "}\n",
    );
    let r_bad = catalyze_rust_source("bad.rs", bad_loops, &zen2, popts);
    let r_good = catalyze_rust_source("good.rs", good_loop, &zen2, popts);
    assert_eq!(r_bad.m_obs_permille, 0, "OOB/DivByZero/ShiftOverflow loops must score 0");
    assert_eq!(r_good.m_obs_permille, 1000);
    assert_ne!(r_bad.m_obs_permille, r_good.m_obs_permille);

    let zck_src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let zck_rep = catalyze_crate_dir(&zck_src, &[], &zen2, popts).expect("catalyze zero-check/src");
    assert!(
        zck_rep.host_shell_fns <= 480,
        "Strathern anti-exemption violated on zero-check/src: host_shell={} > 480",
        zck_rep.host_shell_fns
    );
    assert!(
        zck_rep.m_obs_permille >= 990,
        "zero-check/src m_obs={} < 990 (pw={} cw={} cens={})",
        zck_rep.m_obs_permille, zck_rep.proven_core_weight, zck_rep.censored_core_weight, zck_rep.censored_hot_loops
    );

    let zcc_src = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../zero-cc/src"));
    if zcc_src.is_dir() {
        let zcc_rep = catalyze_crate_dir(zcc_src, &[], &zen2, popts).expect("catalyze zero-cc/src");
        assert!(
            zcc_rep.host_shell_fns <= 475,
            "Strathern anti-exemption violated on zero-cc/src: host_shell={} > 475",
            zcc_rep.host_shell_fns
        );
        assert!(
            zcc_rep.m_obs_permille >= 990,
            "zero-cc/src m_obs={} < 990 (pw={} cw={} cens={})",
            zcc_rep.m_obs_permille, zcc_rep.proven_core_weight, zcc_rep.censored_core_weight, zcc_rep.censored_hot_loops
        );
    }
}

fn split_md_row_unescaped(line: &str) -> Vec<String> {
    let tr = line.trim();
    let inner = &tr[1..tr.len() - 1];
    let (mut cells, mut cur, mut chars) = (Vec::new(), String::new(), inner.chars());
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            if let Some(nxt) = chars.next() {
                cur.push(nxt);
            }
        } else if ch == '|' {
            cells.push(cur.trim().to_string());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    cells.push(cur.trim().to_string());
    cells
}

fn assert_markdown_zero_blank_cells(md: &str, label: &str) -> usize {
    let mut section = "";
    let mut censored_rows = 0usize;
    for raw in md.lines() {
        let tr = raw.trim();
        if tr.starts_with("## ") {
            section = tr;
            continue;
        }
        if !tr.starts_with('|') || !tr.ends_with('|') || tr.len() < 2 {
            continue;
        }
        let cells = split_md_row_unescaped(tr);
        if cells.iter().all(|c| !c.is_empty() && c.bytes().all(|b| matches!(b, b'-' | b':' | b' '))) {
            continue;
        }
        if section == "## Top Censored Loops" {
            assert_eq!(cells.len(), 6, "{label}: expected 6 cols in Top Censored Loops row: {tr}");
            for (ci, cell) in cells.iter().enumerate() {
                assert!(!cell.is_empty(), "{label}: blank cell[{ci}] in Top Censored Loops row: {tr}");
            }
            if cells[0] == "Location" {
                assert_eq!(cells, ["Location", "Fn", "Broken_Line", "Weight", "Blockers", "Fix"]);
                continue;
            }
            let (_, ln_s) = cells[0].rsplit_once(':').expect("Location must end with :line");
            let loop_line: usize = ln_s.parse().expect("valid loop_line");
            let broken_line: usize = cells[2].parse().expect("valid Broken_Line");
            let weight: u64 = cells[3].parse().expect("valid Weight");
            assert!(
                broken_line >= loop_line && loop_line >= 1,
                "{label}: broken_line={broken_line} < loop_line={loop_line} in row: {tr}"
            );
            assert!(weight >= 1, "{label}: weight must be >= 1 in row: {tr}");
            censored_rows += 1;
        } else if section == "## Hot Blockers" {
            assert_eq!(cells.len(), 5, "{label}: expected 5 cols in Hot Blockers row: {tr}");
            for (ci, cell) in cells.iter().enumerate() {
                assert!(!cell.is_empty(), "{label}: blank cell[{ci}] in Hot Blockers row: {tr}");
            }
            if cells[0] == "Location" {
                assert_eq!(cells, ["Location", "Fn", "Kind", "Detail", "Fix"]);
            }
        }
    }
    censored_rows
}

#[test]
fn law6_zero_blank_cells_exact_broken_line_and_5col_blocker_fix_knockout() {
    use std::io::Read as _;
    use std::process::Stdio;

    // 1. Synthetic multi-line censored loop where fn_line + 6 has unguarded arr[unbounded_idx]
    //    vs counterfactual .get(unbounded_idx) fix.
    let tmp_bad = std::env::temp_dir().join(format!("zc_law6_bad_{}", std::process::id()));
    let tmp_good = std::env::temp_dir().join(format!("zc_law6_good_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_bad);
    let _ = std::fs::remove_dir_all(&tmp_good);
    std::fs::create_dir_all(&tmp_bad).expect("mkdir tmp_bad");
    std::fs::create_dir_all(&tmp_good).expect("mkdir tmp_good");

    let fn_line = 1usize;
    let bad_src = concat!(
        "pub fn synth_multiline_oob(arr: &[u32], steps: usize, unbounded_idx: usize) -> u32 {\n",
        "    let mut acc = 0u32;\n",
        "    for step in 0..steps {\n",
        "        let tag = (step as u32).wrapping_mul(3);\n",
        "        let mix = tag ^ 0x5A5A;\n",
        "        acc = acc.wrapping_add(mix);\n",
        "        let v = arr[unbounded_idx];\n",
        "        acc = acc.wrapping_add(v);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let good_src = concat!(
        "pub fn synth_multiline_oob(arr: &[u32], steps: usize, unbounded_idx: usize) -> u32 {\n",
        "    let mut acc = 0u32;\n",
        "    for step in 0..steps {\n",
        "        let tag = (step as u32).wrapping_mul(3);\n",
        "        let mix = tag ^ 0x5A5A;\n",
        "        acc = acc.wrapping_add(mix);\n",
        "        let v = arr.get(unbounded_idx).copied().unwrap_or(0);\n",
        "        acc = acc.wrapping_add(v);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    std::fs::write(tmp_bad.join("lib.rs"), bad_src).expect("write bad lib.rs");
    std::fs::write(tmp_good.join("lib.rs"), good_src).expect("write good lib.rs");

    // Verify 5-column zero-cc ## Blockers Fix preservation end-to-end as well.
    let cat5_md = concat!(
        "# zero-cc Catalyze Report\n\n",
        "| Root | CPU | Elapsed_ms | Core_Permille | Count_Permille | Compiled | Blockers | HostShell | Spills |\n",
        "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n",
        "| /tmp/demo | zen2_rome | 5.0 | 995 | 990 | 10 | 1 | 0 | 0 |\n\n",
        "## Blockers\n\n",
        "| Location | Fn | Kind | Detail | Fix |\n",
        "| :--- | :--- | :--- | :--- | :--- |\n",
        "| lib.rs:7 | synth_multiline_oob | OutOfBounds | unguarded slice load | custom 5col zcc fix: use arr.get(unbounded_idx) |\n",
    );
    let cat4_md = concat!(
        "# zero-cc Catalyze Report\n\n",
        "| Root | CPU | Elapsed_ms | Core_Permille | Count_Permille | Compiled | Blockers | HostShell | Spills |\n",
        "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n",
        "| /tmp/demo | zen2_rome | 5.0 | 995 | 990 | 10 | 1 | 0 | 0 |\n\n",
        "## Blockers\n\n",
        "| Location | Fn | Kind | Detail |\n",
        "| :--- | :--- | :--- | :--- |\n",
        "| lib.rs:7 | synth_multiline_oob | OutOfBounds | unguarded slice load |\n",
    );
    let parsed5 = zero_check::parse_catalyze_markdown(cat5_md).expect("parse 5-col catalyze md");
    let parsed4 = zero_check::parse_catalyze_markdown(cat4_md).expect("parse 4-col catalyze md");
    assert_eq!(parsed5.blockers[0].fix_hint, "custom 5col zcc fix: use arr.get(unbounded_idx)");
    assert!(!parsed4.blockers[0].fix_hint.is_empty());
    assert_ne!(parsed5.blockers[0].fix_hint, parsed4.blockers[0].fix_hint);

    let cat5_file = tmp_bad.join("cat5.md");
    std::fs::write(&cat5_file, cat5_md).expect("write cat5.md");

    let (rep_bad, _) = zero_check::run_zero_check(&tmp_bad, Some(&cat5_file), None);
    let (rep_good, _) = zero_check::run_zero_check(&tmp_good, None, None);

    assert_eq!(rep_bad.censored_hot_loops, 1);
    assert_eq!(rep_good.censored_hot_loops, 0);
    assert_eq!(rep_good.m_obs_permille, 1000);
    assert_ne!(rep_bad.censored_hot_loops, rep_good.censored_hot_loops);
    assert_ne!(rep_bad.m_obs_permille, rep_good.m_obs_permille);

    let c0 = &rep_bad.top_censored_loops[0];
    assert_eq!(c0.line, fn_line + 2, "loop header must be at fn_line + 2");
    assert_eq!(
        c0.broken_line,
        fn_line + 6,
        "broken_line must pinpoint exact body hazard at fn_line + 6: {c0:?}"
    );
    let joined_blk = c0.blockers.join(", ");
    assert!(
        joined_blk.contains("0x01") && joined_blk.contains("OOB"),
        "Blockers must name 0x01 and OOB: {joined_blk}"
    );
    assert!(c0.fix_hint.contains(".get("), "Fix must prescribe .get(: {}", c0.fix_hint);

    let md_bad = rep_bad.to_markdown();
    assert_eq!(assert_markdown_zero_blank_cells(&md_bad, "synth_bad"), 1);
    assert!(
        md_bad.contains("custom 5col zcc fix: use arr.get(unbounded_idx)"),
        "Hot Blockers must preserve zero-cc 5-col Fix end-to-end:\n{md_bad}"
    );

    let _ = std::fs::remove_dir_all(&tmp_bad);
    let _ = std::fs::remove_dir_all(&tmp_good);

    // 2. Real-crate zero-blank-cell + M_obs >= 993 verification on zero-check/src and zero-cc/src.
    let zck_src = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let (rep_zck, _) = zero_check::run_zero_check(&zck_src, None, None);
    assert!(rep_zck.m_obs_permille >= 993, "zero-check/src M_obs={} < 993", rep_zck.m_obs_permille);
    assert_eq!(rep_zck.top_censored_loops.len(), rep_zck.censored_hot_loops.min(45));
    for c in &rep_zck.top_censored_loops {
        assert!(!c.blockers.is_empty() && !c.fix_hint.trim().is_empty(), "blank diagnostic in {c:?}");
        assert!(c.broken_line >= c.line && c.line >= 1, "broken_line < line in {c:?}");
    }
    let md_zck = rep_zck.to_markdown();
    let zck_rows = assert_markdown_zero_blank_cells(&md_zck, "zero-check/src");
    assert_eq!(zck_rows, rep_zck.top_censored_loops.len());

    let zcc_src = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../zero-cc/src"));
    if zcc_src.is_dir() {
        let (rep_zcc, _) = zero_check::run_zero_check(zcc_src, None, None);
        assert!(rep_zcc.m_obs_permille >= 993, "zero-cc/src M_obs={} < 993", rep_zcc.m_obs_permille);
        assert_eq!(rep_zcc.top_censored_loops.len(), rep_zcc.censored_hot_loops.min(45));
        for c in &rep_zcc.top_censored_loops {
            assert!(!c.blockers.is_empty() && !c.fix_hint.trim().is_empty(), "blank diagnostic in {c:?}");
            assert!(c.broken_line >= c.line && c.line >= 1, "broken_line < line in {c:?}");
        }
        let md_zcc = rep_zcc.to_markdown();
        let zcc_rows = assert_markdown_zero_blank_cells(&md_zcc, "zero-cc/src");
        assert_eq!(zcc_rows, rep_zcc.top_censored_loops.len());
    }

    let wtx_src = Path::new("/tmp/wtx_repo/wtx/src");
    if wtx_src.is_dir() {
        let (rep_wtx, _) = zero_check::run_zero_check(wtx_src, None, None);
        assert!(rep_wtx.m_obs_permille >= 985, "wtx/src M_obs={} < 985", rep_wtx.m_obs_permille);
        let md_wtx = rep_wtx.to_markdown();
        let wtx_rows = assert_markdown_zero_blank_cells(&md_wtx, "wtx/src");
        assert_eq!(wtx_rows, rep_wtx.top_censored_loops.len());
    }

    // 3. BrokenPipe guard: closing stdout pipe early must never panic on Broken pipe (os error 32).
    let bin = env!("CARGO_BIN_EXE_zero-check");
    let mut child = Command::new(bin)
        .args(["--no-ledger", "--format", "md"])
        .env("ZERO_ORACLE_DEPTH", "1")
        .arg(&zck_src)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn zero-check --format md");
    {
        let mut out_pipe = child.stdout.take().expect("child stdout");
        let mut head_buf = [0u8; 256];
        let n = out_pipe.read(&mut head_buf).expect("read first 256 bytes");
        assert!(n > 0);
    }
    let mut err_s = String::new();
    if let Some(mut err_pipe) = child.stderr.take() {
        let _ = err_pipe.read_to_string(&mut err_s);
    }
    let st = child.wait().expect("wait zero-check after pipe close");
    assert!(
        !err_s.contains("panicked") && !err_s.contains("Broken pipe"),
        "BrokenPipe panicked stderr={err_s}"
    );
    assert!(st.code().is_some(), "child must exit cleanly without signal abort: {st:?}");
}
