#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use zero_check::{
    audit_dep_graph, cert_belongs_to_crate, dep_graph_exit_code, filter_certs_for_crate,
    kahn_topo_sort, parse_dep_graph_markdown, resolve_dep_graph, scan_rust_source_with_opts,
    sha256_hex, DepAuditOptions, DepCrateNode, DepGraphReport, DepOrigin, DepStatus, LintKind,
    LintOptions, LockSha256Status, ProvenCertEntry,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!(
        "zc_dep_laws_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&p);
    fs::create_dir_all(&p).expect("create temp dir");
    p
}

fn write_text(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, body).expect("write file");
}

fn assert_zero_blank_md_cells(md: &str, label: &str) {
    assert!(md.is_ascii(), "{label}: Markdown must be pure 7-bit ASCII");
    let mut table_rows = 0usize;
    for (idx, line) in md.lines().enumerate() {
        let tr = line.trim();
        if !tr.starts_with('|') {
            continue;
        }
        assert!(
            tr.ends_with('|'),
            "{label}: malformed table row at line {}: {tr}",
            idx + 1
        );
        table_rows += 1;
        let inner = &tr[1..tr.len() - 1];
        for (col, cell) in inner.split('|').enumerate() {
            assert!(
                !cell.trim().is_empty(),
                "{label}: blank Markdown cell at line {} col {}: {tr}",
                idx + 1,
                col + 1
            );
        }
    }
    assert!(table_rows >= 3, "{label}: expected at least 3 table rows, got {table_rows}");
}

#[test]
fn law_1_kahn_topo_order_and_cycle_rejection() {
    let mk = |name: &str, deps: &[&str]| DepCrateNode {
        id: format!("{name}@0.1.0"),
        name: name.to_string(),
        version: String::from("0.1.0"),
        origin: DepOrigin::WorkspacePath,
        src_dir: None,
        crate_file: None,
        lock_checksum: None,
        deps: deps.iter().map(|d| format!("{d}@0.1.0")).collect(),
    };
    let dag = vec![
        mk("app", &["mid_a", "mid_b"]),
        mk("mid_a", &["leaf"]),
        mk("mid_b", &["leaf"]),
        mk("leaf", &[]),
    ];
    let order = kahn_topo_sort(&dag).expect("DAG must sort topologically");
    assert_eq!(order.len(), 4);
    let pos: BTreeMap<&str, usize> = order
        .iter()
        .enumerate()
        .map(|(i, id)| (id.as_str(), i))
        .collect();
    for node in &dag {
        let vp = pos[node.id.as_str()];
        for dep in &node.deps {
            let up = pos[dep.as_str()];
            assert!(
                up < vp,
                "topo violation: dep {dep} (pos {up}) must precede dependent {} (pos {vp})",
                node.id
            );
        }
    }
    assert_eq!(order[0], "leaf@0.1.0");
    assert_eq!(order[3], "app@0.1.0");

    // Counterfactual knockout: inject a cycle (leaf -> app) and verify fail-closed Err.
    let mut cyclic = dag;
    cyclic[3].deps.push(String::from("app@0.1.0"));
    let cyc_res = kahn_topo_sort(&cyclic);
    assert_ne!(
        true,
        cyc_res.is_ok(),
        "cyclic dependency graph must be rejected by kahn_topo_sort"
    );
    let err = cyc_res.unwrap_err();
    assert!(
        err.to_lowercase().contains("cycle"),
        "expected cycle diagnostic, got: {err}"
    );
}

#[test]
fn law_2_rfc6234_sha256_and_1bit_tamper_and_fail_closed_lockfile() {
    // 1. RFC 6234 / FIPS 180-4 SHA-256 test vectors.
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let million_a = vec![b'a'; 1_000_000];
    assert_eq!(
        sha256_hex(&million_a),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );

    // 2. Synthetic $CARGO_HOME registry fixture with verified .crate tarball.
    let root = fresh_tmp_dir("sha256_tamper");
    let cargo_home = root.join("cargo_home");
    let reg_idx = "index.crates.io-test000000000000";
    let crate_tar = cargo_home
        .join("registry/cache")
        .join(reg_idx)
        .join("tinymath-1.2.3.crate");
    let crate_src = cargo_home
        .join("registry/src")
        .join(reg_idx)
        .join("tinymath-1.2.3/src/lib.rs");
    let tar_bytes = b"synthetic-crate-tarball-payload-for-sha256-proof-0123456789";
    let valid_sha = sha256_hex(tar_bytes);
    fs::create_dir_all(crate_tar.parent().expect("cache dir")).expect("mkdir cache");
    fs::write(&crate_tar, tar_bytes).expect("write .crate");
    write_text(
        &crate_src,
        "pub fn safe_add(a: u64, b: u64) -> u64 { a.wrapping_add(b) }\n",
    );

    let ws = root.join("ws");
    write_text(
        &ws.join("Cargo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
         [dependencies]\ntinymath = \"1.2.3\"\n",
    );
    write_text(
        &ws.join("src/lib.rs"),
        "pub fn root_fn(x: u64) -> u64 { x.wrapping_mul(3) }\n",
    );
    let lock_body = format!(
        "version = 3\n\n\
         [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\n \"tinymath\",\n]\n\n\
         [[package]]\nname = \"tinymath\"\nversion = \"1.2.3\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
         checksum = \"{valid_sha}\"\n"
    );
    write_text(&ws.join("Cargo.lock"), &lock_body);

    let opts = DepAuditOptions {
        features: Vec::new(),
        cargo_home: Some(cargo_home.clone()),
        cpu: String::from("zen2_rome"),
        cpu_spec: None,
    };
    let clean_rep = audit_dep_graph(&ws, &opts).expect("clean dep graph audit must succeed");
    let clean_row = clean_rep
        .rows
        .iter()
        .find(|r| r.name == "tinymath")
        .expect("tinymath row");
    assert_eq!(clean_row.lock_sha256, LockSha256Status::Verified);
    assert_eq!(clean_row.status, DepStatus::Clean);
    assert_eq!(dep_graph_exit_code(&clean_rep), 0);

    // Knockout A: flip 1 bit in .crate tarball -> Mismatch + Tampered + exit code 1.
    let mut tampered_tar = tar_bytes.to_vec();
    tampered_tar[0] ^= 0x01;
    fs::write(&crate_tar, &tampered_tar).expect("write 1-bit tampered .crate");
    let tar_tamper_rep = audit_dep_graph(&ws, &opts).expect("tampered audit must report");
    let tar_row = tar_tamper_rep
        .rows
        .iter()
        .find(|r| r.name == "tinymath")
        .expect("tinymath row");
    assert_ne!(tar_row.lock_sha256, clean_row.lock_sha256);
    assert_eq!(tar_row.lock_sha256, LockSha256Status::Mismatch);
    assert_eq!(tar_row.status, DepStatus::Tampered);
    assert_ne!(dep_graph_exit_code(&tar_tamper_rep), dep_graph_exit_code(&clean_rep));
    assert_eq!(dep_graph_exit_code(&tar_tamper_rep), 1);

    // Knockout B: restore .crate, flip 1 hex nibble in Cargo.lock checksum -> Mismatch + Tampered.
    fs::write(&crate_tar, tar_bytes).expect("restore .crate");
    let mut flipped_sha = valid_sha.clone().into_bytes();
    flipped_sha[0] = if flipped_sha[0] == b'a' { b'b' } else { b'a' };
    let bad_sha = String::from_utf8(flipped_sha).expect("ascii hex");
    let bad_lock = lock_body.replace(&valid_sha, &bad_sha);
    write_text(&ws.join("Cargo.lock"), &bad_lock);
    let lock_tamper_rep = audit_dep_graph(&ws, &opts).expect("lock tamper audit must report");
    let lock_row = lock_tamper_rep
        .rows
        .iter()
        .find(|r| r.name == "tinymath")
        .expect("tinymath row");
    assert_ne!(lock_row.lock_sha256, clean_row.lock_sha256);
    assert_eq!(lock_row.lock_sha256, LockSha256Status::Mismatch);
    assert_eq!(lock_row.status, DepStatus::Tampered);
    assert_eq!(dep_graph_exit_code(&lock_tamper_rep), 1);

    // Knockout C: fail-closed Cargo.lock checks (missing, corrupt, stale).
    fs::remove_file(ws.join("Cargo.lock")).expect("remove Cargo.lock");
    let missing_err = resolve_dep_graph(&ws, &opts).unwrap_err();
    assert!(
        missing_err.contains("missing Cargo.lock"),
        "expected missing Cargo.lock error, got: {missing_err}"
    );

    write_text(&ws.join("Cargo.lock"), "not a valid lockfile at all\n");
    let corrupt_empty = resolve_dep_graph(&ws, &opts).unwrap_err();
    assert!(
        corrupt_empty.contains("corrupt Cargo.lock"),
        "expected corrupt Cargo.lock error, got: {corrupt_empty}"
    );

    write_text(
        &ws.join("Cargo.lock"),
        "version = 3\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n\
         [[package]]\nname = \"tinymath\"\nversion = \"1.2.3\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
         checksum = \"not-64-hex\"\n",
    );
    let corrupt_hex = resolve_dep_graph(&ws, &opts).unwrap_err();
    assert!(
        corrupt_hex.contains("corrupt Cargo.lock"),
        "expected corrupt hex checksum error, got: {corrupt_hex}"
    );

    write_text(
        &ws.join("Cargo.lock"),
        "version = 3\n[[package]]\nname = \"app\"\nversion = \"9.9.9\"\n",
    );
    let stale_ver = resolve_dep_graph(&ws, &opts).unwrap_err();
    assert!(
        stale_ver.contains("stale Cargo.lock"),
        "expected stale Cargo.lock version mismatch error, got: {stale_ver}"
    );

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn law_3_cross_crate_cert_disambiguation_no_lib_rs_collision() {
    let root = fresh_tmp_dir("cert_scope");
    let src_a = root.join("crate_a/src");
    let src_b = root.join("crate_b/src");
    write_text(
        &root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"crate_a\", \"crate_b\"]\n",
    );
    write_text(
        &root.join("crate_a/Cargo.toml"),
        "[package]\nname = \"crate_a\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_text(
        &root.join("crate_b/Cargo.toml"),
        "[package]\nname = \"crate_b\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_text(
        &src_a.join("lib.rs"),
        "pub fn same_kernel(x: u64, d: u64) -> u64 {\n    if d > 0 { x / d } else { 0 }\n}\n",
    );
    write_text(
        &src_b.join("lib.rs"),
        "pub fn same_kernel(x: u64, d: u64) -> u64 {\n    x / d\n}\n",
    );
    write_text(
        &root.join("Cargo.lock"),
        "version = 3\n\n\
         [[package]]\nname = \"crate_a\"\nversion = \"0.1.0\"\n\n\
         [[package]]\nname = \"crate_b\"\nversion = \"0.1.0\"\n",
    );

    let canon_a = fs::canonicalize(&src_a).expect("canon crate_a/src");
    let cert_a = ProvenCertEntry {
        file: canon_a.join("lib.rs").display().to_string(),
        fn_name: String::from("same_kernel"),
        line: 1,
        weight: 10,
    };
    let bare_cert = ProvenCertEntry {
        file: String::from("lib.rs"),
        fn_name: String::from("same_kernel"),
        line: 1,
        weight: 10,
    };

    assert!(cert_belongs_to_crate(&cert_a.file, "crate_a", &src_a));
    assert!(!cert_belongs_to_crate(&cert_a.file, "crate_b", &src_b));
    assert!(!cert_belongs_to_crate(&bare_cert.file, "crate_a", &src_a));
    assert!(!cert_belongs_to_crate(&bare_cert.file, "crate_b", &src_b));

    let all = vec![cert_a, bare_cert];
    let filtered_a = filter_certs_for_crate(&all, "crate_a", &src_a);
    let filtered_b = filter_certs_for_crate(&all, "crate_b", &src_b);
    assert_ne!(filtered_a.len(), filtered_b.len());
    assert_eq!(filtered_a.len(), 1);
    assert_eq!(filtered_b.len(), 0);

    // End-to-end audit on crate_a emits strictly crate-scoped paths (never bare "lib.rs").
    let rep_a = audit_dep_graph(&root.join("crate_a"), &DepAuditOptions::default())
        .expect("audit crate_a");
    assert!(
        !rep_a.proven_certs.is_empty(),
        "expected crate_a to produce at least one proven cert"
    );
    for pc in &rep_a.proven_certs {
        assert!(
            pc.file.contains('/') || pc.file.contains('\\'),
            "emitted cert file must be crate-scoped, got bare '{}'",
            pc.file
        );
        assert!(cert_belongs_to_crate(&pc.file, "crate_a", &src_a));
        assert!(!cert_belongs_to_crate(&pc.file, "crate_b", &src_b));
    }

    let _ = fs::remove_dir_all(&root);
}

#[test]
fn law_4_shift_carrier_and_set_len_counterfactuals() {
    // 1. Shift carrier law: judge shift width ONLY by pre-shift LHS operand type,
    // NEVER by a post-shift narrowing cast or another function's local variable name.
    let clean_shifts = r#"
pub struct State { pub sponge: u128 }
pub fn other_narrow(c: u32, bits: u32, b: u8) -> u32 { c ^ bits ^ (b as u32) }
pub fn post_shift_casts(v: u64, raw: f64) -> (u32, i32, u64) {
    let c = v;
    let hi = (c >> 32) as u32;
    let bits = raw.to_bits();
    let exp = ((bits >> 52) as i32) - 1023;
    let mut b = v;
    b >>= 8;
    let m = ((b >> 63) as u64) >> 1;
    (hi, exp, m)
}
pub fn u128_shapes(s: &State, word_pos: u128) -> (u64, u128) {
    let h = (s.sponge >> 64) as u64;
    let masked = word_pos & ((1 << 68) - 1);
    (h, masked)
}
"#;
    let rep_clean =
        scan_rust_source_with_opts("clean_shifts.rs", clean_shifts, LintOptions::external_audit());
    assert_eq!(
        rep_clean.error_count(),
        0,
        "valid post-shift narrow casts and u128 shifts must have 0 errors: {:?}",
        rep_clean.findings
    );

    // Counterfactual knockouts: genuine shift UB on u8, u16, pre-shift u32 cast, u64 must flag!
    for (name, src) in [
        ("bad_u8_shr_eq.rs", "pub fn f(mut b: u8) -> u8 { b >>= 8; b }\n"),
        ("bad_u64_shr.rs", "pub fn f(x: u64) -> u64 { x >> 64 }\n"),
        ("bad_1u64_shl.rs", "pub fn f() -> u64 { 1u64 << 64 }\n"),
        ("bad_u16_shl.rs", "pub fn f(x: u16) -> u16 { x << 16 }\n"),
        ("bad_precast_u32.rs", "pub fn f(x: u64) -> u32 { (x as u32) << 32 }\n"),
    ] {
        let rep_bad = scan_rust_source_with_opts(name, src, LintOptions::external_audit());
        assert_ne!(
            rep_bad.error_count(),
            rep_clean.error_count(),
            "counterfactual {name} must fail closed"
        );
        assert!(
            rep_bad.findings.iter().any(|f| f.kind == LintKind::ShiftOverflow),
            "counterfactual {name} must report ShiftOverflow, got {:?}",
            rep_bad.findings
        );
    }

    // 2. set_len law: reserve + write + set_len clean vs bare set_len & reserve-without-write flagged.
    let ok_set_len = r#"
pub fn init_vec(buf: &mut Vec<u8>) {
    buf.reserve(4);
    unsafe {
        buf.as_mut_ptr().write(42);
        buf.set_len(1);
    }
}
"#;
    let bare_set_len = r#"
pub fn bad_bare(buf: &mut Vec<u8>) {
    unsafe {
        buf.set_len(1);
    }
}
"#;
    let no_write_set_len = r#"
pub fn bad_no_write(buf: &mut Vec<u8>) {
    buf.reserve(4);
    unsafe {
        buf.set_len(1);
    }
}
"#;
    let count_uninit = |name: &str, src: &str| -> usize {
        scan_rust_source_with_opts(name, src, LintOptions::default())
            .findings
            .iter()
            .filter(|f| f.kind == LintKind::UninitAccess)
            .count()
    };
    let ok_cnt = count_uninit("ok_set_len.rs", ok_set_len);
    let bare_cnt = count_uninit("bare_set_len.rs", bare_set_len);
    let nowrite_cnt = count_uninit("no_write_set_len.rs", no_write_set_len);
    assert_eq!(ok_cnt, 0, "reserve + write + set_len must have 0 UninitAccess");
    assert_ne!(bare_cnt, ok_cnt, "bare set_len must flag UninitAccess");
    assert_ne!(nowrite_cnt, ok_cnt, "reserve without write before set_len must flag UninitAccess");
}

#[test]
fn law_5_zero_blank_cell_markdown_roundtrip_fixture_and_live_wtx() {
    // 1. Multi-crate fixture roundtrip.
    let root = fresh_tmp_dir("md_roundtrip");
    write_text(
        &root.join("Cargo.toml"),
        "[package]\nname = \"top\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
         [dependencies]\nleaf = { path = \"leaf\" }\n",
    );
    write_text(
        &root.join("src/lib.rs"),
        "pub fn top_mix(x: u64, y: u64) -> u64 { x.wrapping_add(y) ^ (x >> 3) }\n",
    );
    write_text(
        &root.join("leaf/Cargo.toml"),
        "[package]\nname = \"leaf\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    );
    write_text(
        &root.join("leaf/src/lib.rs"),
        "pub fn leaf_mix(a: u64) -> u64 { a.wrapping_mul(0x9E37_79B9_7F4A_7C15) }\n",
    );
    write_text(
        &root.join("Cargo.lock"),
        "version = 3\n\n\
         [[package]]\nname = \"leaf\"\nversion = \"0.1.0\"\n\n\
         [[package]]\nname = \"top\"\nversion = \"0.1.0\"\ndependencies = [\n \"leaf\",\n]\n",
    );

    let rep = audit_dep_graph(&root, &DepAuditOptions::default()).expect("audit fixture");
    assert_eq!(rep.rows.len(), 2);
    assert_eq!(rep.rows[0].name, "leaf");
    assert_eq!(rep.rows[1].name, "top");
    let md = rep.to_markdown();
    assert_zero_blank_md_cells(&md, "fixture_dep_graph");
    let parsed = parse_dep_graph_markdown(&md).expect("roundtrip parse_dep_graph_markdown");
    assert_eq!(parsed.rows.len(), rep.rows.len());
    assert_eq!(parsed.rows[0].name, "leaf");
    assert_eq!(parsed.rows[1].name, "top");

    // Byte-identical determinism across two consecutive runs on the synthetic fixture.
    let rep_b = audit_dep_graph(&root, &DepAuditOptions::default()).expect("second synthetic audit");
    assert_byte_identical_reports(&rep, &rep_b, "synthetic_fixture");

    // 2. Live /tmp/wtx_repo/wtx --deps --format md + --features foldhash,serde_json check.
    let wtx = Path::new("/tmp/wtx_repo/wtx");
    if wtx.join("Cargo.toml").is_file() {
        let wtx_rep = audit_dep_graph(wtx, &DepAuditOptions::default())
            .expect("live wtx dep graph audit");
        assert!(
            wtx_rep.rows.len() >= 2,
            "expected multi-crate graph on wtx, got {}",
            wtx_rep.rows.len()
        );
        let wtx_md = wtx_rep.to_markdown();
        assert_zero_blank_md_cells(&wtx_md, "live_wtx_default");
        let wtx_parsed =
            parse_dep_graph_markdown(&wtx_md).expect("roundtrip live wtx dep markdown");
        assert_eq!(wtx_parsed.rows.len(), wtx_rep.rows.len());

        let feat_opts = DepAuditOptions {
            features: vec![String::from("foldhash"), String::from("serde_json")],
            ..DepAuditOptions::default()
        };
        let wtx_feat = audit_dep_graph(wtx, &feat_opts).expect("live wtx with features");
        assert!(
            wtx_feat.rows.len() >= 3,
            "expected at least 3 crates for foldhash,serde_json subset, got {}",
            wtx_feat.rows.len()
        );
        assert_ne!(
            wtx_feat.rows.len(),
            wtx_rep.rows.len(),
            "explicit --features subset must strictly narrow the full locked graph"
        );
        assert!(
            wtx_feat.rows.len() < wtx_rep.rows.len(),
            "explicit --features subset ({}) must be strictly smaller than full graph ({})",
            wtx_feat.rows.len(),
            wtx_rep.rows.len()
        );
        assert!(
            wtx_feat.rows.iter().any(|r| r.name == "foldhash"),
            "expected foldhash in feature-enabled wtx dep graph"
        );
        assert!(
            wtx_feat.rows.iter().any(|r| r.name == "serde_json"),
            "expected serde_json in feature-enabled wtx dep graph"
        );
        let wtx_feat_md = wtx_feat.to_markdown();
        assert_zero_blank_md_cells(&wtx_feat_md, "live_wtx_features");
        let wtx_feat_b = audit_dep_graph(wtx, &feat_opts).expect("second wtx feature audit");
        assert_byte_identical_reports(&wtx_feat, &wtx_feat_b, "live_wtx_features");
    }

    let _ = fs::remove_dir_all(&root);
}

fn assert_byte_identical_reports(a: &DepGraphReport, b: &DepGraphReport, label: &str) {
    let mut na = a.clone();
    let mut nb = b.clone();
    na.elapsed_ms = 0.0;
    nb.elapsed_ms = 0.0;
    assert_eq!(na.to_markdown(), nb.to_markdown(), "{label}: markdown must be byte-identical");
    assert_eq!(na.to_json(), nb.to_json(), "{label}: json must be byte-identical");
}

#[test]
fn law_6_ambiguous_bare_lock_dep_fails_closed_and_suffixed_resolves_exact() {
    let root = fresh_tmp_dir("ambiguous_lock");
    let cargo_home = root.join("cargo_home");
    let reg_idx = "index.crates.io-6f17d22bba15001f";
    let reg_src = cargo_home.join("registry").join("src").join(reg_idx);
    let reg_cache = cargo_home.join("registry").join("cache").join(reg_idx);

    write_text(
        &reg_src.join("bitflags-1.3.2/src/lib.rs"),
        "pub fn bf1(x: i64) -> i64 { x.saturating_add(1) }\n",
    );
    write_text(
        &reg_src.join("bitflags-2.13.2/src/lib.rs"),
        "pub fn bf2(x: i64) -> i64 { x.saturating_add(2) }\n",
    );
    write_text(
        &reg_src.join("mid-0.1.0/src/lib.rs"),
        "pub fn mid(x: i64) -> i64 { x }\n",
    );
    fs::create_dir_all(&reg_cache).expect("create reg cache");
    let tar_bf1 = b"bitflags-1.3.2-tarball-bytes";
    let tar_bf2 = b"bitflags-2.13.2-tarball-bytes";
    let tar_mid = b"mid-0.1.0-tarball-bytes";
    fs::write(reg_cache.join("bitflags-1.3.2.crate"), tar_bf1).expect("write bf1 crate");
    fs::write(reg_cache.join("bitflags-2.13.2.crate"), tar_bf2).expect("write bf2 crate");
    fs::write(reg_cache.join("mid-0.1.0.crate"), tar_mid).expect("write mid crate");
    let sha_bf1 = sha256_hex(tar_bf1);
    let sha_bf2 = sha256_hex(tar_bf2);
    let sha_mid = sha256_hex(tar_mid);

    let ws = root.join("app");
    write_text(
        &ws.join("Cargo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
         [dependencies]\nbf = { package = \"bitflags\", version = \"1.3.2\" }\n",
    );
    write_text(&ws.join("src/lib.rs"), "pub fn entry(x: i64) -> i64 { x }\n");

    let opts = DepAuditOptions {
        features: Vec::new(),
        cargo_home: Some(cargo_home),
        cpu: String::from("zen2_rome"),
        cpu_spec: None,
    };

    let pkgs_tail = format!(
        "[[package]]\nname = \"bitflags\"\nversion = \"1.3.2\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
         checksum = \"{sha_bf1}\"\n\n\
         [[package]]\nname = \"bitflags\"\nversion = \"2.13.2\"\n\
         source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
         checksum = \"{sha_bf2}\"\n"
    );

    // Case A: Bare dependency name "bitflags" with 2 locked versions -> fail closed with Err.
    write_text(
        &ws.join("Cargo.lock"),
        &format!(
            "version = 3\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n\
             dependencies = [\n \"bitflags\",\n]\n\n{pkgs_tail}"
        ),
    );
    let bare_err = resolve_dep_graph(&ws, &opts).unwrap_err();
    assert!(
        bare_err.contains("ambiguous") && bare_err.contains("bitflags"),
        "expected ambiguous bare-name error naming bitflags, got: {bare_err}"
    );

    // Case B: Version-suffixed "bitflags 1.3.2" resolves exact version via renamed dep `bf`.
    write_text(
        &ws.join("Cargo.lock"),
        &format!(
            "version = 3\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n\
             dependencies = [\n \"bitflags 1.3.2\",\n]\n\n{pkgs_tail}"
        ),
    );
    let (nodes_v1, _) = resolve_dep_graph(&ws, &opts).expect("version-suffixed dep must resolve");
    let bf_v1 = nodes_v1
        .iter()
        .find(|n| n.name == "bitflags")
        .expect("bitflags node");
    assert_eq!(bf_v1.version, "1.3.2");
    assert!(
        !nodes_v1.iter().any(|n| n.name == "bitflags" && n.version == "2.13.2"),
        "unexpected bitflags@2.13.2 in v1 graph"
    );

    // Byte-identical determinism across two runs on the disambiguated graph.
    let rep1 = audit_dep_graph(&ws, &opts).expect("first disambiguated audit");
    let rep2 = audit_dep_graph(&ws, &opts).expect("second disambiguated audit");
    assert_byte_identical_reports(&rep1, &rep2, "disambiguated_bitflags");

    // Case C: Version + source suffix selects 2.13.2 (and differs from Case B).
    write_text(
        &ws.join("Cargo.lock"),
        &format!(
            "version = 3\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n\
             dependencies = [\n \"bitflags 2.13.2 (registry+https://github.com/rust-lang/crates.io-index)\",\n]\n\n{pkgs_tail}"
        ),
    );
    let (nodes_v2, _) =
        resolve_dep_graph(&ws, &opts).expect("version+source suffixed dep must resolve");
    let bf_v2 = nodes_v2
        .iter()
        .find(|n| n.name == "bitflags")
        .expect("bitflags node");
    assert_eq!(bf_v2.version, "2.13.2");
    assert_ne!(bf_v2.version, bf_v1.version);

    // Case D: Transitive bare "bitflags" under `mid` also fails closed with Err.
    write_text(
        &ws.join("Cargo.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n\
         [dependencies]\nmid = \"0.1.0\"\n",
    );
    write_text(
        &ws.join("Cargo.lock"),
        &format!(
            "version = 3\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n\
             dependencies = [\n \"mid\",\n]\n\n\
             [[package]]\nname = \"mid\"\nversion = \"0.1.0\"\n\
             source = \"registry+https://github.com/rust-lang/crates.io-index\"\n\
             checksum = \"{sha_mid}\"\n\
             dependencies = [\n \"bitflags\",\n]\n\n{pkgs_tail}"
        ),
    );
    let trans_err = resolve_dep_graph(&ws, &opts).unwrap_err();
    assert!(
        trans_err.contains("ambiguous") && trans_err.contains("bitflags"),
        "expected transitive ambiguous error naming bitflags, got: {trans_err}"
    );

    let _ = fs::remove_dir_all(&root);
}
