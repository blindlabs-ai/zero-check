#![forbid(unsafe_code)]

use std::path::Path;
use std::process::Command;
use zero_check::{
    analyze_rust_source, catalyze_rust_source, detect_host_cpu_profile, parse_cpu_spec,
    resolve_cpu_profile, sethi_ullman_k_unroll, verify_ntf1_source, CatalyzeBlocker, PerfOptions,
    PerfRule, PerfSeverity, DEFAULT_AMD_ZEN_EPYC_SPEC,
};

#[test]
fn law_parse_all_six_zen_epyc_profiles_and_host_autodetect() {
    let profiles = parse_cpu_spec(DEFAULT_AMD_ZEN_EPYC_SPEC).expect("spec must parse cleanly");
    assert_eq!(profiles.len(), 10, "must parse all 6 AMD Zen/EPYC + 4 Intel Xeon profiles");
    let expected = [
        ("zen1_naples", "AuthenticAMD", 23u32, 32usize, 8usize, 512usize, 8usize, 64usize, "avx2_128x2", 64usize),
        ("zen2_rome", "AuthenticAMD", 23, 32, 8, 512, 16, 64, "avx2", 64),
        ("zen3_milan", "AuthenticAMD", 25, 32, 8, 512, 32, 64, "avx2", 64),
        ("zen4_genoa", "AuthenticAMD", 25, 32, 8, 1024, 32, 64, "avx512_256x2", 64),
        ("zen4c_bergamo", "AuthenticAMD", 25, 32, 8, 1024, 16, 64, "avx512_256x2", 64),
        ("zen5_turin", "AuthenticAMD", 26, 48, 12, 1024, 32, 64, "avx512_512", 64),
        ("intel_skylake_sp", "GenuineIntel", 6, 32, 8, 1024, 32, 64, "avx2", 140),
        ("intel_icelake_sp", "GenuineIntel", 6, 48, 12, 1280, 48, 64, "avx512_512", 140),
        ("intel_sapphire_rapids", "GenuineIntel", 6, 48, 12, 2048, 60, 64, "avx512_512", 140),
        ("intel_granite_rapids", "GenuineIntel", 6, 48, 12, 2048, 64, 64, "avx512_512", 140),
    ];
    for (p, (name, vendor, fam, l1, ways, l2, l3, line, simd, pause)) in profiles.iter().zip(expected) {
        assert_eq!(p.name, name);
        assert_eq!(p.vendor, vendor);
        assert_eq!(p.family, fam);
        assert_eq!(p.l1d_kib, l1);
        assert_eq!(p.l1d_ways, ways);
        assert_eq!(p.l2_kib, l2);
        assert_eq!(p.l3_ccx_mib, l3);
        assert_eq!(p.line_bytes, line);
        assert_eq!(p.simd, simd);
        assert_eq!(p.pause_cycles, pause);
    }
    let (spr, _) = resolve_cpu_profile("intel_sapphire_rapids", None).expect("intel_sapphire_rapids");
    assert_eq!(spr.vendor, "GenuineIntel");
    assert_eq!(spr.l2_kib, 2048);
    assert_eq!(spr.pause_cycles, 140);
    let host = detect_host_cpu_profile(&profiles);
    assert!(host.l1d_kib >= 16 && host.l2_kib >= 128 && host.line_bytes == 64);
    if let Ok(cpuinfo) = std::fs::read_to_string("/proc/cpuinfo") {
        if cpuinfo.contains("Ryzen 9 3900X") {
            assert_eq!(host.name, "zen2_rome", "Ryzen 9 3900X must auto-detect as zen2_rome");
            assert_eq!(host.l1d_kib, 32);
            assert_eq!(host.l2_kib, 512);
        }
    }
    assert!(resolve_cpu_profile("nonexistent_cpu", None).is_err());
}

#[test]
fn knockout_perf01_l1d_l2_residency_and_zen2_vs_zen5_shift() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let (zen5, _) = resolve_cpu_profile("zen5_turin", None).expect("zen5_turin");
    let opts = PerfOptions::default();

    let bad_u64 = r#"
        pub fn build_recip_bad() -> [u64; 4096] {
            let tbl: [u64; 4096] = [0u64; 4096];
            tbl
        }
    "#;
    let good_u32 = r#"
        pub fn build_recip_good() -> [u32; 4096] {
            let tbl: [u32; 4096] = [0u32; 4096];
            tbl
        }
    "#;
    let rep_bad_z2 = analyze_rust_source("recip.rs", bad_u64, &zen2, &all, opts);
    let rep_good_z2 = analyze_rust_source("recip.rs", good_u32, &zen2, &all, opts);
    let rep_bad_z5 = analyze_rust_source("recip.rs", bad_u64, &zen5, &all, opts);

    let bad_z2_p1: Vec<_> = rep_bad_z2.findings.iter().filter(|f| f.rule == PerfRule::Perf01).collect();
    let good_z2_p1: Vec<_> = rep_good_z2.findings.iter().filter(|f| f.rule == PerfRule::Perf01).collect();
    let bad_z5_p1: Vec<_> = rep_bad_z5.findings.iter().filter(|f| f.rule == PerfRule::Perf01).collect();

    assert_ne!(
        bad_z2_p1.len(), good_z2_p1.len(),
        "counterfactual knockout: [u64;4096] must trigger PERF-01 while [u32;4096] clears"
    );
    assert_eq!(bad_z2_p1.len(), 1);
    assert_eq!(bad_z2_p1[0].severity, PerfSeverity::High);
    assert_eq!(bad_z2_p1[0].cache_bytes, 32_768);
    assert!(good_z2_p1.is_empty(), "[u32; 4096] = 16 KiB (50% L1D) must clear PERF-01");
    assert_ne!(bad_z2_p1.len(), bad_z5_p1.len(), "32 KiB is 100% Zen2 L1D cliff but 68% (<75%) on Zen5 48 KiB L1D");

    // Verify L2 overflow shift between Zen 2 (512 KiB L2) and Zen 5 (1024 KiB L2)
    let big_l2 = r#"
        const HASH_SIZE: usize = 1 << 17;
        pub fn alloc_hash() -> Vec<u64> {
            vec![0u64; HASH_SIZE]
        }
    "#;
    let rep_l2_z2 = analyze_rust_source("hash.rs", big_l2, &zen2, &all, opts);
    let rep_l2_z5 = analyze_rust_source("hash.rs", big_l2, &zen5, &all, opts);
    let z2_row = rep_l2_z2.profile_comparison.iter().find(|r| r.profile_name == "zen2_rome").expect("zen2 row");
    let z5_row = rep_l2_z5.profile_comparison.iter().find(|r| r.profile_name == "zen5_turin").expect("zen5 row");
    assert_eq!(z2_row.l2_overflows, 1, "1 MiB exceeds Zen2 512 KiB L2");
    assert_eq!(z5_row.l2_overflows, 0, "1 MiB fits within Zen5 1024 KiB L2");
    assert_ne!(z2_row.l2_overflows, z5_row.l2_overflows);

    // Verify tuple element table sizing: vec![(1u64, 0u8); 4096] = 64 KiB (200% Zen2 L1D)
    let tup_tbl = "pub fn recip_tuple() -> Vec<(u64, u8)> { vec![(1u64, 0u8); 4096] }\n";
    let rep_tup = analyze_rust_source("tup.rs", tup_tbl, &zen2, &all, opts);
    assert!(rep_tup.findings.iter().any(|f| f.rule == PerfRule::Perf01 && f.cache_bytes == 65_536));
}

#[test]
fn knockout_perf02_cache_line_straddle_struct() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let bad_structs = r#"
        pub struct BadSlot34 {
            pub tag: u32,
            pub cdf: [u16; 15],
        }
        pub struct BadSlot112 {
            pub tag: u32,
            pub hi: [u16; 15],
            pub lo0: [u16; 15],
            pub lo1: [u16; 15],
            pub meta: [u8; 18],
        }
    "#;
    let good_structs = r#"
        #[repr(C, align(32))]
        pub struct GoodSlot32 {
            pub tag: u16,
            pub cdf: [u16; 15],
        }
        #[repr(C, align(64))]
        pub struct GoodSlot128 {
            pub tag: u32,
            pub pad: [u8; 30],
            pub hi: [u16; 15],
            pub lo0: [u16; 15],
            pub lo1: [u16; 15],
            pub pad2: [u8; 4],
        }
    "#;
    let rep_bad = analyze_rust_source("slots.rs", bad_structs, &zen2, &all, opts);
    let rep_good = analyze_rust_source("slots.rs", good_structs, &zen2, &all, opts);
    let bad_p2: Vec<_> = rep_bad.findings.iter().filter(|f| f.rule == PerfRule::Perf02).collect();
    let good_p2: Vec<_> = rep_good.findings.iter().filter(|f| f.rule == PerfRule::Perf02).collect();

    assert_ne!(
        bad_p2.len(), good_p2.len(),
        "counterfactual knockout: unaligned 34B/112B structs fail, aligned 32B/128B clear"
    );
    assert_eq!(bad_p2.len(), 2);
    assert!(bad_p2.iter().any(|f| f.cache_bytes >= 34 && f.cache_bytes <= 36));
    assert!(bad_p2.iter().any(|f| f.cache_bytes >= 112 && f.cache_bytes <= 116));
    assert!(good_p2.is_empty(), "aligned 32B / 128B structs must clear PERF-02");
}

#[test]
fn knockout_perf03_perf06_compounding_callgraph_alloc_chain() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let bad_chain = r#"
        fn inner_alloc_helper(n: usize) -> Vec<u8> {
            let mut tmp = Vec::with_capacity(n);
            tmp.push(1);
            tmp
        }
        pub fn outer_loop(blocks: &[usize]) -> usize {
            let mut acc = 0usize;
            for &n in blocks {
                let buf = inner_alloc_helper(n);
                acc += buf.len();
            }
            acc
        }
    "#;
    let clean_chain = r#"
        fn inner_reuse_helper(scratch: &mut Vec<u8>, n: usize) -> usize {
            scratch.clear();
            scratch.push(n as u8);
            scratch.len()
        }
        pub fn outer_loop(blocks: &[usize]) -> usize {
            let mut scratch = Vec::with_capacity(256);
            let mut acc = 0usize;
            for &n in blocks {
                acc += inner_reuse_helper(&mut scratch, n);
            }
            acc
        }
    "#;
    let rep_bad = analyze_rust_source("chain.rs", bad_chain, &zen2, &all, opts);
    let rep_clean = analyze_rust_source("chain.rs", clean_chain, &zen2, &all, opts);
    let bad_p3: Vec<_> = rep_bad.findings.iter().filter(|f| f.rule == PerfRule::Perf03).collect();
    let clean_p3: Vec<_> = rep_clean.findings.iter().filter(|f| f.rule == PerfRule::Perf03).collect();

    assert_ne!(
        bad_p3.len(), clean_p3.len(),
        "counterfactual knockout: caller-loop -> callee-alloc must trigger PERF-03"
    );
    assert_eq!(bad_p3.len(), 1);
    assert!(
        bad_p3[0].compounding_path.contains("outer_loop -> inner_alloc_helper"),
        "expected exact compounding path 'outer_loop -> inner_alloc_helper', got: {}",
        bad_p3[0].compounding_path
    );
    assert!(clean_p3.is_empty(), "hoisted scratch arena reuse must clear PERF-03");
    let formatted = rep_bad.format_report(5);
    assert!(formatted.contains("[PERF-06] Top Compounding Hotspots"));
    assert!(formatted.contains("outer_loop -> inner_alloc_helper"));
}

#[test]
fn knockout_perf04_and_perf05_bitloop_div_and_chain_walk() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let bad_hot = r#"
        pub fn slow_kernel(src: &[u8], prev: &[usize], freq: u32) -> u32 {
            let mut acc = 0u32;
            for &byte in src {
                for bit in 0..8 {
                    acc ^= ((byte >> bit) as u32) % freq;
                }
                let mut cur = byte as usize;
                while cur != 0 {
                    cur = prev[cur & 1023];
                    acc = acc.wrapping_add(cur as u32);
                }
            }
            acc
        }
    "#;
    let fast_hot = r#"
        pub fn fast_kernel(src: &[u8], enc_tbl: &[u32], idx: &[usize], recip: u32) -> u32 {
            let mut acc = 0u32;
            let mut b0 = [0u8; 8];
            for &byte in src {
                for k in 0..8 {
                    b0[k] = src[k];
                    acc = acc.wrapping_add(enc_tbl[idx[k]]);
                }
                let hi = (byte >> 4) as u32;
                let lo = (byte & 15) as u32;
                acc = acc.wrapping_add((hi.wrapping_mul(recip)) >> 12);
                acc = acc.wrapping_add(lo / 16);
                acc = acc.wrapping_add(b0[0] as u32);
            }
            acc
        }
    "#;
    let rep_bad = analyze_rust_source("hot.rs", bad_hot, &zen2, &all, opts);
    let rep_fast = analyze_rust_source("hot.rs", fast_hot, &zen2, &all, opts);

    let bad_p4 = rep_bad.findings.iter().filter(|f| f.rule == PerfRule::Perf04).count();
    let bad_p5 = rep_bad.findings.iter().filter(|f| f.rule == PerfRule::Perf05).count();
    let fast_p4 = rep_fast.findings.iter().filter(|f| f.rule == PerfRule::Perf04).count();
    let fast_p5 = rep_fast.findings.iter().filter(|f| f.rule == PerfRule::Perf05).count();

    assert!(bad_p4 >= 2, "must catch both 0..8 serial bit-loop and runtime % freq, got {bad_p4}");
    assert!(bad_p5 >= 1, "must catch nested prev[...] chain walk at depth >= 2, got {bad_p5}");
    assert_ne!(bad_p4, fast_p4);
    assert_ne!(bad_p5, fast_p5);
    assert_eq!(fast_p4, 0);
    assert_eq!(fast_p5, 0);
}

#[test]
fn cli_perf_advisory_vs_strict_and_default_unchanged() {
    let bin = env!("CARGO_BIN_EXE_zero-check");
    let tmp = std::env::temp_dir().join("zero_check_perf_cli_test.rs");
    std::fs::write(
        &tmp,
        concat!(
            "pub fn hot(xs: &[u32], d: u32) -> u32 { let mut s = 0u32; ",
            "for &x in xs { let v = Vec::<u8>::with_capacity(64); ",
            "s = s.wrapping_add(x % d).wrapping_add(v.len() as u32); } s }\n"
        ),
    )
    .expect("write temp rs");

    // 1. Default mode (no --perf): must NOT emit PERF lines and exit 0.
    let def = Command::new(bin)
        .args(["--no-ledger", tmp.to_str().expect("utf8")])
        .output()
        .expect("run default zero-check");
    let def_out = String::from_utf8_lossy(&def.stdout);
    assert!(def.status.success(), "default mode must exit 0: {def_out}");
    assert!(!def_out.contains("[PERF-CPU]"), "default mode must not alter output");

    // 2. Advisory --perf mode: prints PERF report and exits 0.
    let adv = Command::new(bin)
        .args(["--no-ledger", "--perf", "--cpu", "zen5_turin", tmp.to_str().expect("utf8")])
        .output()
        .expect("run --perf zero-check");
    let adv_out = String::from_utf8_lossy(&adv.stdout);
    assert!(adv.status.success(), "--perf without --perf-strict must exit 0: {adv_out}");
    assert!(adv_out.contains("[PERF-CPU] profile=zen5_turin"));
    assert!(adv_out.contains("[PERF-06] Top Compounding Hotspots"));

    // 3. Strict --perf-strict mode: exits non-zero on HIGH findings.
    let strict = Command::new(bin)
        .args(["--no-ledger", "--perf", "--perf-strict", "--cpu", "zen2_rome", tmp.to_str().expect("utf8")])
        .output()
        .expect("run --perf-strict zero-check");
    assert!(!strict.status.success(), "--perf-strict must exit non-zero on HIGH perf findings");
    let _ = std::fs::remove_file(&tmp);
    assert!(Path::new(env!("CARGO_MANIFEST_DIR")).join("specs/amd_zen_epyc.spec").is_file());
}

#[test]
fn knockout_perf01_box_return_resize_and_persistent_state_residency() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let flawed = r#"
        const WINDOW_RING: usize = 1 << 20;
        const NO_POS: u32 = u32::MAX;
        fn alloc_heap_table<T: Copy, const N: usize>(v: T) -> Box<[T; N]> {
            Box::new([v; N])
        }
        pub struct LegacyState {
            prev4: Vec<u32>,
            prev6: Vec<u32>,
        }
        impl LegacyState {
            pub fn prepare(&mut self, n: usize) {
                let ring_len = n.next_power_of_two().min(WINDOW_RING).max(256);
                self.prev4.resize(ring_len, NO_POS);
                self.prev6.resize(ring_len, NO_POS);
            }
        }
        pub struct PerCallState {
            lut: Box<[u64; 16384]>,
        }
        impl PerCallState {
            pub fn new() -> Self {
                Self { lut: alloc_heap_table(0u64) }
            }
        }
    "#;
    let fixed = r#"
        #[repr(C, align(64))]
        pub struct BucketLine64 {
            tags: [u8; 16],
            pos: [u32; 12],
        }
        fn alloc_heap_table<T: Copy, const N: usize>(v: T) -> Box<[T; N]> {
            Box::new([v; N])
        }
        pub struct InnerCache {
            rows: Box<[BucketLine64; 4096]>,
        }
        impl InnerCache {
            pub(crate) fn new() -> Self {
                Self { rows: alloc_heap_table(BucketLine64 { tags: [0; 16], pos: [0; 12] }) }
            }
        }
        pub struct ReusablePool {
            inner: InnerCache,
        }
        pub(crate) fn step_pool(pool: &mut ReusablePool) -> usize {
            pool.inner.rows.len()
        }
        pub fn use_rodata() -> u64 {
            static LUT: [u64; 4096] = [0u64; 4096];
            LUT[0]
        }
    "#;
    let rep_bad = analyze_rust_source("ws.rs", flawed, &zen2, &all, opts);
    let rep_ok = analyze_rust_source("ws.rs", fixed, &zen2, &all, opts);
    let bad_p1: Vec<_> = rep_bad.findings.iter().filter(|f| f.rule == PerfRule::Perf01).collect();
    let ok_p1: Vec<_> = rep_ok.findings.iter().filter(|f| f.rule == PerfRule::Perf01).collect();

    assert_ne!(bad_p1.len(), ok_p1.len(), "flawed WINDOW_RING + Box<[u64;16384]> must fire PERF-01");
    assert!(bad_p1.iter().any(|f| f.cache_bytes == 4_194_304), "prev4/prev6 resize must report 4 MiB");
    assert!(bad_p1.iter().any(|f| f.cache_bytes == 131_072), "Box<[u64;16384]> helper must report 128 KiB");
    let z2_row = rep_bad.profile_comparison.iter().find(|r| r.profile_name == "zen2_rome").expect("z2");
    assert!(z2_row.l2_overflows >= 2, "prev4+prev6 must report l2_spill >= 2");
    assert!(
        ok_p1.is_empty(),
        "transitively owned <= L2/2 persistent state + static .rodata must clear PERF-01: {:?}", ok_p1
    );
}

#[test]
fn knockout_perf02_sampling_classifier_and_unaligned_stack_arrays() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let flawed = r#"
        pub fn classify_entropy(data: &[u8]) -> bool {
            let n = data.len();
            if n < 256 { return false; }
            let (mut seen, mut hi_hist, mut adj_eq) = ([0u64; 4], [0u8; 16], 0u32);
            for i in 0..64 {
                let b = data[i];
                seen[(b >> 6) as usize] |= 1u64 << (b & 63);
                hi_hist[(b >> 4) as usize] += 1;
                if b == data[i + 1] { adj_eq += 1; }
            }
            if adj_eq > 1 { return false; }
            hi_hist[0] < 16
        }
    "#;
    let fixed = r#"
        #[repr(C, align(64))]
        struct ClassifierLine { seen: [u64; 4], hi_hist: [u16; 16] }
        pub fn classify_entropy(data: &[u8]) -> bool {
            let n = data.len();
            if n < 256 { return false; }
            let mut gate = ClassifierLine { seen: [0u64; 4], hi_hist: [0u16; 16] };
            let mut adj_eq = 0u32;
            for i in 0..64 {
                let b = data[i];
                gate.seen[(b >> 6) as usize] |= 1u64 << (b & 63);
                gate.hi_hist[(b >> 4) as usize] += 1;
                adj_eq += u32::from(b == data[i + 1]);
            }
            let uniq = gate.seen[0].count_ones();
            (uniq >= 52) & (adj_eq <= 1)
        }
    "#;
    let rep_bad = analyze_rust_source("sample.rs", flawed, &zen2, &all, opts);
    let rep_ok = analyze_rust_source("sample.rs", fixed, &zen2, &all, opts);
    let bad_p2: Vec<_> = rep_bad.findings.iter().filter(|f| f.rule == PerfRule::Perf02).collect();
    let ok_p2: Vec<_> = rep_ok.findings.iter().filter(|f| f.rule == PerfRule::Perf02).collect();

    assert_ne!(bad_p2.len(), ok_p2.len(), "flawed multi-array sampling classifier must fire PERF-02");
    assert!(bad_p2.len() >= 3, "must catch unpacked arrays, byte-eq branch, and post-loop early return: {:?}", bad_p2);
    assert!(ok_p2.is_empty(), "64 B aligned struct + branchless predicate must clear PERF-02: {:?}", ok_p2);
}

#[test]
fn knockout_perf03_warshall_fn_item_zero_alloc_and_stateful_isolation() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let flawed_alloc = r#"
        struct State { buf: Box<[u8; 64]> }
        impl State {
            fn new() -> Self { Self { buf: Box::new([0u8; 64]) } }
            fn reset(&mut self) {}
        }
        fn with_pool<T, R>(init: fn() -> T, reset: fn(&mut T), f: impl FnOnce(&mut T) -> R) -> R {
            let mut st = init();
            reset(&mut st);
            f(&mut st)
        }
        fn hop1() -> usize { hop2() }
        fn hop2() -> usize { hop3() }
        fn hop3() -> usize { hop4() }
        fn hop4() -> usize { hop5() }
        fn hop5() -> usize { hop6() }
        fn hop6() -> usize { with_pool(State::new, State::reset, |s| s.buf.len()) }
        pub fn process_into_buf(data: &[u8], pool: &mut State, out: &mut Vec<u8>) -> usize {
            out.clear();
            hop1() + pool.buf.len() + data.len()
        }
    "#;
    let fixed_alloc = r#"
        pub struct WorkPool { buf: Vec<u8> }
        fn ensure_cap(buf: &mut Vec<u8>, need: usize) {
            if buf.capacity() < need {
                *buf = Vec::with_capacity(need);
            }
            buf.clear();
        }
        pub fn process_into_buf(data: &[u8], pool: &mut WorkPool, out: &mut Vec<u8>) {
            ensure_cap(&mut pool.buf, data.len());
            out.clear();
            out.extend_from_slice(&pool.buf);
        }
    "#;
    let r_bad_a = analyze_rust_source("alloc.rs", flawed_alloc, &zen2, &all, opts);
    let r_ok_a = analyze_rust_source("alloc.rs", fixed_alloc, &zen2, &all, opts);
    let bad_a: Vec<_> = r_bad_a.findings.iter().filter(|f| f.rule == PerfRule::Perf03).collect();
    let ok_a: Vec<_> = r_ok_a.findings.iter().filter(|f| f.rule == PerfRule::Perf03).collect();
    assert_ne!(bad_a.len(), ok_a.len(), "7-hop fn-item alloc from &mut Vec entrypoint must fire PERF-03");
    assert!(bad_a.iter().any(|f| f.severity == PerfSeverity::High && f.impact_score == 1_000_000));
    assert!(ok_a.is_empty(), "explicit if *.capacity() < cold-reserve + clear must clear PERF-03: {:?}", ok_a);

    // Stateful pool isolation across pub and pub(crate) &mut S entrypoints
    let flawed_iso = r#"
        pub struct SharedPool { hist: Vec<u32>, epoch_base: u32 }
        pub(crate) fn run_with_pool(data: &[u8], pool: &mut SharedPool) -> u32 {
            pool.hist[usize::from(data[0])]
        }
    "#;
    let fixed_iso = r#"
        pub struct SharedPool { hist: Vec<u32>, epoch_base: u32 }
        pub(crate) fn run_with_pool(data: &[u8], pool: &mut SharedPool) -> u32 {
            pool.hist.get(usize::from(data[0])).and_then(|v| v.checked_sub(pool.epoch_base)).unwrap_or(0)
        }
    "#;
    let r_bad_i = analyze_rust_source("iso.rs", flawed_iso, &zen2, &all, opts);
    let r_ok_i = analyze_rust_source("iso.rs", fixed_iso, &zen2, &all, opts);
    let bad_i = r_bad_i.findings.iter().filter(|f| f.rule == PerfRule::Perf03).count();
    let ok_i = r_ok_i.findings.iter().filter(|f| f.rule == PerfRule::Perf03).count();
    assert_ne!(bad_i, ok_i, "unguarded persistent pool read must fire PERF-03 while checked_sub(epoch_base) clears");
    assert!(bad_i >= 1 && ok_i == 0);
}

#[test]
fn knockout_perf05_perf07_perf08_perf09_structural_laws() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    // PERF-05: arbitrary variable name + prefetch outside inner loop vs 64 B aligned bucket
    let bad_p5 = r#"
        pub fn walk_arbitrary(links: &[usize], start: usize) -> usize {
            let _ = prefetch_outer(links);
            let mut node = start;
            let mut acc = 0usize;
            while node != 0 {
                node = links[node & 4095];
                acc = acc.wrapping_add(node);
            }
            acc
        }
    "#;
    let ok_p5 = r#"
        #[repr(C, align(64))]
        pub struct Bucket64 { tags: [u8; 16], pos: [u32; 12] }
        pub fn probe_bucket(rows: &[Bucket64], h: usize) -> u32 {
            let mut acc = 0u32;
            let row = &rows[h & 4095];
            for k in 0..12 {
                acc = acc.wrapping_add(row.pos[k]);
            }
            acc
        }
    "#;
    let n_bad_p5 = analyze_rust_source("p5.rs", bad_p5, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf05).count();
    let n_ok_p5 = analyze_rust_source("p5.rs", ok_p5, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf05).count();
    assert_ne!(n_bad_p5, n_ok_p5);
    assert!(n_bad_p5 >= 1 && n_ok_p5 == 0);

    // PERF-07: K=1 scalar serial static-LUT decode vs adaptive CDF and 4-way lanes
    let bad_p7 = r#"
        pub fn decode_scalar_1lane(lut: &[u32], stream: &[u16], n: usize) -> Vec<u8> {
            let mut state = 1u32 << 16;
            let mut pos = 0usize;
            let mut out = Vec::new();
            for _ in 0..n {
                let slot = state & 0x0FFF;
                let e = lut[slot as usize];
                state = (e & 0xFFF) * (state >> 12) + (slot - (e >> 12));
                if state < (1 << 16) {
                    state = (state << 16) | u32::from(stream[pos]);
                    pos += 1;
                }
                out.push((e >> 24) as u8);
            }
            out
        }
    "#;
    let ok_p7 = r#"
        pub fn decode_adaptive_cdf(cdf: &mut [u16], stream: &[u16], n: usize) -> Vec<u8> {
            let mut state = 1u32 << 16;
            let mut pos = 0usize;
            let mut out = Vec::new();
            for _ in 0..n {
                let slot = state & 0x0FFF;
                let f = u32::from(cdf[slot as usize]);
                state = f * (state >> 12) + slot;
                cdf[slot as usize] += 1;
                if state < (1 << 16) {
                    state = (state << 16) | u32::from(stream[pos]);
                    pos += 1;
                }
                out.push(0);
            }
            out
        }
        pub fn decode_4way_lanes(lut: &[u32], stream: &[u16], n: usize) -> Vec<u8> {
            let mut states = [1u32 << 16; 4];
            let mut out = Vec::new();
            for _ in 0..n {
                for lane in 0..4 {
                    let s = states[lane];
                    let e = lut[(s & 0x0FFF) as usize];
                    states[lane] = (e & 0xFFF) * (s >> 12) + (s & 0x0FFF);
                    out.push(stream[lane] as u8);
                }
            }
            out
        }
    "#;
    let n_bad_p7 = analyze_rust_source("p7.rs", bad_p7, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf07).count();
    let n_ok_p7 = analyze_rust_source("p7.rs", ok_p7, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf07).count();
    assert_ne!(n_bad_p7, n_ok_p7);
    assert!(n_bad_p7 >= 1 && n_ok_p7 == 0);

    // PERF-08: >2 Vec<u8>-returning calls feeding a structural .len()< helper/sink on default path
    let bad_p8 = r#"
        fn cand_a(data: &[u8]) -> Vec<u8> { Vec::from(data) }
        fn cand_b(data: &[u8]) -> Result<Vec<u8>, ()> { Ok(Vec::from(data)) }
        fn cand_c(data: &[u8]) -> Vec<u8> { Vec::from(data) }
        fn cand_d(data: &[u8]) -> Vec<u8> { Vec::from(data) }
        fn pick_min(best: &mut Vec<u8>, cand: Vec<u8>) { if cand.len() < best.len() { *best = cand; } }
        pub fn route_bakeoff(data: &[u8]) -> Vec<u8> {
            let mut best = cand_a(data);
            if let Ok(b) = cand_b(data) { pick_min(&mut best, b); }
            pick_min(&mut best, cand_c(data));
            let c4 = cand_d(data);
            if c4.len() < best.len() { best = c4; }
            best
        }
    "#;
    let ok_p8 = r#"
        fn cand_a(data: &[u8]) -> Vec<u8> { Vec::from(data) }
        fn cand_b(data: &[u8]) -> Vec<u8> { Vec::from(data) }
        fn cand_c(data: &[u8]) -> Vec<u8> { Vec::from(data) }
        fn pick_min(best: &mut Vec<u8>, cand: Vec<u8>) { if cand.len() < best.len() { *best = cand; } }
        pub fn route_pruned(data: &[u8], passes: usize, close: bool) -> Vec<u8> {
            let mut best = cand_a(data);
            if close { pick_min(&mut best, cand_b(data)); }
            if passes >= 2 {
                pick_min(&mut best, cand_c(data));
            }
            best
        }
    "#;
    let n_bad_p8 = analyze_rust_source("p8.rs", bad_p8, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf08).count();
    let n_ok_p8 = analyze_rust_source("p8.rs", ok_p8, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf08).count();
    assert_ne!(n_bad_p8, n_ok_p8);
    assert!(n_bad_p8 >= 1 && n_ok_p8 == 0);

    // PERF-09a: dead >= 4096 B field built in constructor with 0 readers in pub fn consumer cone
    let bad_p9a = r#"
        enum HeavyTable { Small(Box<[u32; 4096]>), Large(Box<[u64; 16384]>) }
        pub struct CodecModel { enc: [u32; 256], lut: HeavyTable }
        impl CodecModel {
            pub fn build() -> Self {
                let lut = make_table();
                Self { enc: [0u32; 256], lut }
            }
            pub fn enc_table(&self) -> &[u32; 256] { &self.enc }
        }
        pub fn run_consumer(data: &[u8]) -> usize {
            let m = CodecModel::build();
            m.enc_table()[0] as usize + data.len()
        }
    "#;
    let ok_p9a = r#"
        enum HeavyTable { Small(Box<[u32; 4096]>), Large(Box<[u64; 16384]>) }
        pub struct CodecModel { enc: [u32; 256], lut: Option<HeavyTable> }
        impl CodecModel {
            pub fn build() -> Self { Self { enc: [0u32; 256], lut: None } }
            pub fn enc_table(&self) -> &[u32; 256] { &self.enc }
        }
        pub fn run_consumer(data: &[u8]) -> usize {
            let m = CodecModel::build();
            m.enc_table()[0] as usize + data.len()
        }
    "#;
    let n_bad_p9a = analyze_rust_source("p9a.rs", bad_p9a, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf09).count();
    let n_ok_p9a = analyze_rust_source("p9a.rs", ok_p9a, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf09).count();
    assert_ne!(n_bad_p9a, n_ok_p9a);
    assert!(n_bad_p9a >= 1 && n_ok_p9a == 0);

    // PERF-09b: raw-slice .to_vec() / 14 + len() bypass copy inside reusable-buffer API
    let bad_p9b = r#"
        pub struct FramePool { scratch: Vec<u8> }
        pub fn process_frame(data: &[u8], pool: &mut FramePool, out: &mut Vec<u8>) -> Vec<u8> {
            pool.scratch.clear();
            if data.len() < 16 { return data.to_vec(); }
            out.clear();
            let mut raw = Vec::with_capacity(14 + data.len());
            raw.extend_from_slice(data);
            raw
        }
    "#;
    let ok_p9b = r#"
        pub struct FramePool { scratch: Vec<u8> }
        pub enum FrameResult { Skipped, Written(usize) }
        pub fn process_frame(data: &[u8], pool: &mut FramePool, out: &mut Vec<u8>) -> FrameResult {
            pool.scratch.clear();
            if data.len() < 16 { return FrameResult::Skipped; }
            out.clear();
            FrameResult::Written(out.len())
        }
    "#;
    let n_bad_p9b = analyze_rust_source("p9b.rs", bad_p9b, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf09).count();
    let n_ok_p9b = analyze_rust_source("p9b.rs", ok_p9b, &zen2, &all, opts)
        .findings.iter().filter(|f| f.rule == PerfRule::Perf09).count();
    assert_ne!(n_bad_p9b, n_ok_p9b);
    assert!(n_bad_p9b >= 1 && n_ok_p9b == 0);
}

#[test]
fn law_perf05_danger_model_bounded_l2_recurrence_knockout() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();
    let p5_high = |src: &str| -> usize {
        analyze_rust_source("p5_danger.rs", src, &zen2, &all, opts)
            .findings
            .iter()
            .filter(|f| f.rule == PerfRule::Perf05 && f.severity == PerfSeverity::High)
            .count()
    };

    let unbounded_while_chain = r#"
        pub fn unbounded_while_chain(prev: &[u16; 65536], start: usize) -> usize {
            let mut cur = start;
            let mut acc = 0usize;
            while cur != 0 {
                cur = prev[cur & 0xFFFF] as usize;
                acc = acc.wrapping_add(cur);
            }
            acc
        }
    "#;
    let k32_or_oversized_chain = r#"
        pub fn k32_chain(prev: &[u16; 65536], start: usize) -> usize {
            let mut cur = start;
            for _ in 0..32 {
                cur = prev[cur & 0xFFFF] as usize;
            }
            cur
        }
        pub fn oversized_l2_chain(prev: &[u32; 131072], start: usize) -> usize {
            let mut cur = start;
            for _ in 0..8 {
                cur = prev[cur & 0x1FFFF] as usize;
            }
            cur
        }
    "#;
    let k17_inclusive_chain = r#"
        pub fn k17_inclusive(prev: &[u16; 65536], start: usize) -> usize {
            let mut cur = start;
            for _ in 0..=16 {
                cur = prev[cur & 0xFFFF] as usize;
            }
            cur
        }
    "#;
    let runtime_n_or_slice_chain = r#"
        pub fn runtime_n(prev: &[u16; 65536], start: usize, n: usize) -> usize {
            let mut cur = start;
            for _ in 0..n {
                cur = prev[cur & 0xFFFF] as usize;
            }
            cur
        }
        pub fn unknown_slice(prev: &[u16], start: usize) -> usize {
            let mut cur = start;
            for _ in 0..8 {
                cur = prev[cur & 0xFFFF] as usize;
            }
            cur
        }
    "#;
    let danger_model_bounded_k8_l2_chain = r#"
        pub struct L2Table { prev: Box<[u16; 65536]> }
        pub fn danger_model_bounded_k8_l2_chain(prev: [u16; 65536], start: usize) -> usize {
            let mut cur = start;
            for _ in 0..8 {
                cur = prev[cur & 0xFFFF] as usize;
            }
            cur
        }
        pub fn nested_l2_k16_struct(tbl: &L2Table, src: &[u8]) -> usize {
            let mut acc = 0usize;
            for &b in src {
                let mut cur = b as usize;
                for _ in 0..=15 {
                    cur = tbl.prev[cur & 0xFFFF] as usize;
                }
                acc = acc.wrapping_add(cur);
            }
            acc
        }
    "#;

    let n_while = p5_high(unbounded_while_chain);
    let n_k32_big = p5_high(k32_or_oversized_chain);
    let n_k17 = p5_high(k17_inclusive_chain);
    let n_dyn = p5_high(runtime_n_or_slice_chain);
    let n_safe = p5_high(danger_model_bounded_k8_l2_chain);

    assert_ne!(n_while, n_safe, "while chain must fire HIGH PERF-05 while K<=16 L2 passes");
    assert_ne!(n_k32_big, n_safe, "K=32 and >L2/2 chains must fire HIGH PERF-05");
    assert_ne!(n_k17, n_safe, "0..=16 (17 trips) must fire HIGH PERF-05");
    assert_ne!(n_dyn, n_safe, "runtime 0..n and unsized slice must fire HIGH PERF-05");
    assert_eq!(n_while, 1);
    assert_eq!(n_k32_big, 2);
    assert_eq!(n_k17, 1);
    assert_eq!(n_dyn, 2);
    assert_eq!(n_safe, 0);
}

#[test]
fn law_perf_lint_emits_exact_line_span_and_identifier_replacement_hints() {
    let (zen2, all) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    // 1. PERF-02 split [u8; 256] arrays: exact L{start}..L{end} + identifier interpolation.
    let p2_alpha = concat!(
        "pub fn classify_a(data: &[u8]) -> u8 {\n",
        "    let mut alpha_lut = [0u8; 256];\n",
        "    let mut beta_lut = [0u8; 256];\n",
        "    for i in 0..data.len() {\n",
        "        let b = data[i];\n",
        "        alpha_lut[b as usize] = alpha_lut[b as usize].wrapping_add(1);\n",
        "        beta_lut[b as usize] = beta_lut[b as usize].wrapping_add(1);\n",
        "    }\n",
        "    alpha_lut[0].wrapping_add(beta_lut[0])\n",
        "}\n",
    );
    let p2_gamma = concat!(
        "pub fn classify_g(data: &[u8]) -> u8 {\n",
        "    let mut gamma_lut = [0u8; 256];\n",
        "    let mut delta_lut = [0u8; 256];\n",
        "    for i in 0..data.len() {\n",
        "        let b = data[i];\n",
        "        gamma_lut[b as usize] = gamma_lut[b as usize].wrapping_add(1);\n",
        "        delta_lut[b as usize] = delta_lut[b as usize].wrapping_add(1);\n",
        "    }\n",
        "    gamma_lut[0].wrapping_add(delta_lut[0])\n",
        "}\n",
    );
    let rep_a = analyze_rust_source("p2a.rs", p2_alpha, &zen2, &all, opts);
    let rep_g = analyze_rust_source("p2g.rs", p2_gamma, &zen2, &all, opts);
    let f_a = rep_a.findings.iter().find(|f| f.rule == PerfRule::Perf02).expect("p2 alpha");
    let f_g = rep_g.findings.iter().find(|f| f.rule == PerfRule::Perf02).expect("p2 gamma");
    assert_eq!((f_a.line, f_a.end_line), (2, 3));
    assert_eq!((f_g.line, f_g.end_line), (2, 3));
    assert_ne!(f_a.replace_hint, f_g.replace_hint, "PERF-02 hints must interpolate distinct LUT names");
    assert!(f_a.replace_hint.contains("replace L2..L3:"));
    assert!(f_a.replace_hint.contains("alpha_lut: [u8; 256], beta_lut: [u8; 256]"));
    assert!(f_g.replace_hint.contains("gamma_lut: [u8; 256], delta_lut: [u8; 256]"));
    let cli_a = rep_a.format_report(5);
    assert!(cli_a.contains("replace L2..L3:"), "CLI report must render replace_hint: {cli_a}");
    assert!(cli_a.contains("[PERF-06] Top Compounding Hotspots"));

    // 2. PERF-09 raw-slice .to_vec() bypass + dead field L{field_line}.
    let p9_raw = concat!(
        "pub struct PoolA { scratch: Vec<u8> }\n",
        "pub fn bypass_a(raw_ext: &[u8], pool: &mut PoolA, out: &mut Vec<u8>) -> Vec<u8> {\n",
        "    pool.scratch.clear();\n",
        "    if raw_ext.len() < 16 { return raw_ext.to_vec(); }\n",
        "    out.clear();\n",
        "    Vec::new()\n",
        "}\n",
    );
    let p9_pkt = concat!(
        "pub struct PoolB { scratch: Vec<u8> }\n",
        "pub fn bypass_b(pkt_tail: &[u8], pool: &mut PoolB, out: &mut Vec<u8>) -> Vec<u8> {\n",
        "    pool.scratch.clear();\n",
        "    if pkt_tail.len() < 16 { return pkt_tail.to_vec(); }\n",
        "    out.clear();\n",
        "    Vec::new()\n",
        "}\n",
    );
    let f_raw = analyze_rust_source("p9a.rs", p9_raw, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf09).expect("p9 raw_ext");
    let f_pkt = analyze_rust_source("p9b.rs", p9_pkt, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf09).expect("p9 pkt_tail");
    assert_eq!((f_raw.line, f_raw.end_line), (4, 4));
    assert_ne!(f_raw.replace_hint, f_pkt.replace_hint, "PERF-09 hints must interpolate distinct recv names");
    assert!(f_raw.replace_hint.contains("replace L4..L4:") && f_raw.replace_hint.contains("raw_ext"));
    assert!(f_pkt.replace_hint.contains("replace L4..L4:") && f_pkt.replace_hint.contains("pkt_tail"));

    // 3. PERF-05 in-place deref remap *m = remap[*m as usize] vs *x = perm[*x as usize].
    let p5_remap = concat!(
        "pub fn apply_remap(map: &mut [u8], remap: &[u8; 256]) {\n",
        "    for m in map.iter_mut() {\n",
        "        *m = remap[*m as usize];\n",
        "    }\n",
        "}\n",
    );
    let p5_perm = concat!(
        "pub fn apply_perm(lut: &mut [u8], perm: &[u8; 256]) {\n",
        "    for x in lut.iter_mut() {\n",
        "        *x = perm[*x as usize];\n",
        "    }\n",
        "}\n",
    );
    let f_rm = analyze_rust_source("p5a.rs", p5_remap, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf05).expect("p5 remap");
    let f_pm = analyze_rust_source("p5b.rs", p5_perm, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf05).expect("p5 perm");
    assert_eq!((f_rm.line, f_rm.end_line), (2, 4));
    assert_ne!(f_rm.replace_hint, f_pm.replace_hint, "PERF-05 hints must interpolate distinct remap tables");
    assert!(f_rm.replace_hint.contains("replace L2..L4:") && f_rm.replace_hint.contains("remap[old]"));
    assert!(f_pm.replace_hint.contains("replace L2..L4:") && f_pm.replace_hint.contains("perm[old]"));

    // 4. PERF-04 runtime modulo idx % stride vs pos % bucket_cnt.
    let p4_a = concat!(
        "pub fn mod_a(n: usize, stride: usize) -> usize {\n",
        "    let mut acc = 0usize;\n",
        "    for idx in 0..n {\n",
        "        acc = acc.wrapping_add(idx % stride);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let p4_b = concat!(
        "pub fn mod_b(n: usize, bucket_cnt: usize) -> usize {\n",
        "    let mut acc = 0usize;\n",
        "    for pos in 0..n {\n",
        "        acc = acc.wrapping_add(pos % bucket_cnt);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let f_m1 = analyze_rust_source("p4a.rs", p4_a, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf04).expect("p4 idx%stride");
    let f_m2 = analyze_rust_source("p4b.rs", p4_b, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf04).expect("p4 pos%bucket_cnt");
    assert_eq!((f_m1.line, f_m1.end_line), (4, 4));
    assert_ne!(f_m1.replace_hint, f_m2.replace_hint, "PERF-04 hints must interpolate lhs/rhs identifiers");
    assert!(f_m1.replace_hint.contains("if idx + 1 >= stride"));
    assert!(f_m2.replace_hint.contains("if pos + 1 >= bucket_cnt"));

    // 5. PERF-01 oversized array + PERF-03 callee cone + PERF-07 rANS + PERF-08 contenders.
    let p1_a = "pub fn big_a() -> usize { let huge_hist = [0u32; 262144]; huge_hist[0] as usize }\n";
    let p1_b = "pub fn big_b() -> usize { let giant_cdf = [0u32; 262144]; giant_cdf[0] as usize }\n";
    let f_1a = analyze_rust_source("p1a.rs", p1_a, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf01).expect("p1 huge_hist");
    let f_1b = analyze_rust_source("p1b.rs", p1_b, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf01).expect("p1 giant_cdf");
    assert_ne!(f_1a.replace_hint, f_1b.replace_hint, "PERF-01 hints must interpolate buffer names");
    assert!(f_1a.replace_hint.contains("huge_hist") && f_1a.replace_hint.contains("L2/2"));
    assert!(f_1b.replace_hint.contains("giant_cdf") && f_1b.replace_hint.contains("L2/2"));

    let p3_a = concat!(
        "fn helper_alloc(n: usize) -> Vec<u8> { Vec::with_capacity(n) }\n",
        "pub fn hot_a(n: usize) -> usize { let mut s = 0; for i in 0..n { s += helper_alloc(i).len(); } s }\n",
    );
    let p3_b = concat!(
        "fn spill_worker(n: usize) -> Vec<u8> { Vec::with_capacity(n) }\n",
        "pub fn hot_b(n: usize) -> usize { let mut s = 0; for i in 0..n { s += spill_worker(i).len(); } s }\n",
    );
    let f_3a = analyze_rust_source("p3a.rs", p3_a, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf03).expect("p3 helper_alloc");
    let f_3b = analyze_rust_source("p3b.rs", p3_b, &zen2, &all, opts)
        .findings.into_iter().find(|f| f.rule == PerfRule::Perf03).expect("p3 spill_worker");
    assert_ne!(f_3a.replace_hint, f_3b.replace_hint, "PERF-03 hints must interpolate callee name");
    assert!(f_3a.replace_hint.contains("helper_alloc_arena"));
    assert!(f_3b.replace_hint.contains("spill_worker_arena"));
}

#[test]
fn knockout_catalyze_stage2_sound_domain_and_ntf1_vs_unguarded_pub() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let internal_src = concat!(
        "fn mix_step(s: &mut State, idx: usize, div: usize, n: usize) -> u64 {\n",
        "    let mut acc = 0u64;\n",
        "    for i in 0..n {\n",
        "        let v = s.buf[i] / (div as u64);\n",
        "        acc = acc.wrapping_add(v ^ s.lut[idx]);\n",
        "    }\n",
        "    acc\n",
        "}\n",
        "pub fn driver(s: &mut State, b: u8, raw: usize, n: usize) -> u64 {\n",
        "    mix_step(s, b as usize, (raw & 0xFF) | 1, n)\n",
        "}\n",
    );
    let unguarded_pub_src = internal_src.replacen("fn mix_step", "pub fn mix_step", 1);
    let guarded_pub_src = concat!(
        "pub fn mix_step(s: &mut State, idx: usize, div: usize, n: usize) -> u64 {\n",
        "    let idx = idx.min(255);\n",
        "    let div = (div & 0xFF) | 1;\n",
        "    let mut acc = 0u64;\n",
        "    for i in 0..n {\n",
        "        let v = s.buf[i] / (div as u64);\n",
        "        acc = acc.wrapping_add(v ^ s.lut[idx]);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );

    let r_int = catalyze_rust_source("int.rs", internal_src, &zen2, opts);
    let r_pub = catalyze_rust_source("pub.rs", &unguarded_pub_src, &zen2, opts);
    let r_grd = catalyze_rust_source("grd.rs", guarded_pub_src, &zen2, opts);

    let h_int = r_int.hints.iter().find(|h| h.fn_name == "mix_step").expect("int hint");
    let h_pub = r_pub.hints.iter().find(|h| h.fn_name == "mix_step").expect("pub hint");
    let h_grd = r_grd.hints.iter().find(|h| h.fn_name == "mix_step").expect("grd hint");

    assert!(
        h_int.domain_patches.iter().any(|d| d.param == "idx" && d.lo == 0 && d.hi == 255),
        "internal helper must synthesize idx: 0..=255, got {:?}",
        h_int.domain_patches
    );
    assert!(
        h_int.domain_patches.iter().any(|d| d.param == "div" && d.lo == 1 && d.hi == 255),
        "internal helper must synthesize div: 1..=255, got {:?}",
        h_int.domain_patches
    );
    assert!(h_int.ntf1_verified && verify_ntf1_source("int.ntf1", &h_int.ntf1_spec).is_ok());

    assert!(
        h_pub.domain_patches.is_empty(),
        "unguarded pub fn must fail closed with 0 domain patches, got {:?}",
        h_pub.domain_patches
    );
    assert_ne!(
        h_int.domain_patches.len(),
        h_pub.domain_patches.len(),
        "internal masked helper vs unguarded pub fn must differ"
    );

    assert!(
        h_grd.domain_patches.iter().any(|d| d.param == "idx" && d.lo == 0 && d.hi == 255),
        "guarded pub fn must synthesize idx: 0..=255, got {:?}",
        h_grd.domain_patches
    );
    assert_ne!(
        h_grd.domain_patches.len(),
        h_pub.domain_patches.len(),
        "guarded pub fn vs unguarded pub fn must differ"
    );
    assert!(h_grd.ntf1_verified && verify_ntf1_source("grd.ntf1", &h_grd.ntf1_spec).is_ok());
}

#[test]
fn knockout_catalyze_stage3_sethi_ullman_k_unroll_zen2_vs_zen4() {
    assert_eq!(sethi_ullman_k_unroll(10, 0, 16), 1);
    assert_eq!(sethi_ullman_k_unroll(10, 0, 32), 2);
    assert_ne!(sethi_ullman_k_unroll(10, 0, 16), sethi_ullman_k_unroll(10, 0, 32));

    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let (zen4, _) = resolve_cpu_profile("zen4_genoa", None).expect("zen4_genoa");
    let opts = PerfOptions::default();

    let src = concat!(
        "pub fn wide_vec_loop(s: &mut State, n: usize) -> u64 {\n",
        "    let mut acc = 0u64;\n",
        "    for i in 0..n {\n",
        "        let v0 = s.a[i].wrapping_add(1);\n",
        "        let v1 = s.b[i].wrapping_add(2);\n",
        "        let v2 = s.c[i].wrapping_add(3);\n",
        "        let v3 = s.d[i].wrapping_add(4);\n",
        "        let v4 = s.e[i].wrapping_add(5);\n",
        "        let v5 = s.f[i].wrapping_add(6);\n",
        "        let v6 = s.g[i].wrapping_add(7);\n",
        "        let v7 = s.h[i].wrapping_add(8);\n",
        "        let v8 = s.j[i].wrapping_add(9);\n",
        "        let v9 = s.k[i].wrapping_add(10);\n",
        "        acc = acc ^ v0 ^ v1 ^ v2 ^ v3 ^ v4 ^ v5 ^ v6 ^ v7 ^ v8 ^ v9;\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );

    let r_z2 = catalyze_rust_source("wide.rs", src, &zen2, opts);
    let r_z4 = catalyze_rust_source("wide.rs", src, &zen4, opts);
    let h_z2 = r_z2.hints.first().expect("zen2 hint");
    let h_z4 = r_z4.hints.first().expect("zen4 hint");

    assert!(h_z2.live_vecs >= 10, "expected >= 10 live vecs, got {}", h_z2.live_vecs);
    assert_eq!(h_z2.k_unroll, 1, "16-YMM zen2_rome must select K*=1");
    assert_eq!(h_z4.k_unroll, 2, "32-ZMM zen4_genoa must select K*=2");
    assert_ne!(h_z2.k_unroll, h_z4.k_unroll, "K* must adapt to target vector register file");
    assert!(h_z2.k_unroll < h_z4.k_unroll);
    assert!(h_z2.ntf1_verified && verify_ntf1_source("z2.ntf1", &h_z2.ntf1_spec).is_ok());
    assert!(h_z4.ntf1_verified && verify_ntf1_source("z4.ntf1", &h_z4.ntf1_spec).is_ok());
}

#[test]
fn knockout_catalyze_stage1_blockers_and_engler_abi_brake_and_cli() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let hot_src = concat!(
        "pub fn entangled_hot(s: &mut State, n: usize, cap: u64, d: u64) -> u64 {\n",
        "    let mut acc = 0u64;\n",
        "    for i in 0..n {\n",
        "        let x = s.buf[i] / d;\n",
        "        if x > cap { break; }\n",
        "        s.mtf = s.mtf.wrapping_mul(31).wrapping_add(x);\n",
        "        acc = acc.wrapping_add(s.mtf);\n",
        "    }\n",
        "    acc\n",
        "}\n",
    );
    let tiny_src = hot_src.replacen("for i in 0..n {", "for i in 0..4 {", 1);

    let r_hot = catalyze_rust_source("hot.rs", hot_src, &zen2, opts);
    let r_tiny = catalyze_rust_source("tiny.rs", &tiny_src, &zen2, opts);

    let h = r_hot.hints.first().expect("hot entangled loop must emit ZC-ELIG-01");
    assert_eq!(h.rule, "ZC-ELIG-01");
    for req in [
        CatalyzeBlocker::StructFieldIndex,
        CatalyzeBlocker::EarlyBranch,
        CatalyzeBlocker::RuntimeDivMod,
        CatalyzeBlocker::MixedSerialScc,
    ] {
        assert!(h.blockers.contains(&req), "missing blocker {req:?} in {:?}", h.blockers);
    }
    assert!(h.tile_bytes > 0 && h.tile_bytes <= 2048, "tile_bytes={}", h.tile_bytes);
    assert!(h.net_cycles_saved > 0, "net_cycles_saved={}", h.net_cycles_saved);
    assert!(
        h.replacement_patch.contains("replace L3..L8:"),
        "patch must target L3..L8, got {}",
        h.replacement_patch
    );
    assert!(h.ntf1_verified && verify_ntf1_source("hot.ntf1", &h.ntf1_spec).is_ok());

    assert!(r_tiny.hints.is_empty(), "4-trip loop must be suppressed by Engler ABI brake");
    assert!(r_tiny.suppressed_cold_or_tiny > 0, "must record suppressed tiny loop");
    assert_ne!(
        r_hot.hints.len(),
        r_tiny.hints.len(),
        "hot loop vs 4-trip loop must differ under Engler ABI brake"
    );

    let tmp_path = std::env::temp_dir().join(format!(
        "zc_catalyze_cli_{}.rs",
        std::process::id()
    ));
    std::fs::write(&tmp_path, hot_src).expect("write temp rs");
    let out = Command::new(env!("CARGO_BIN_EXE_zero-check"))
        .args(["--no-ledger", "--catalyze", "--cpu", "zen2_rome"])
        .arg(&tmp_path)
        .output()
        .expect("run zero-check --catalyze");
    let _ = std::fs::remove_file(&tmp_path);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "CLI failed: stdout={stdout} stderr={stderr}");
    assert!(stdout.contains("[PERF-CATALYZE]"), "missing [PERF-CATALYZE] in {stdout}");
    assert!(stdout.contains("ZC-ELIG-01"), "missing ZC-ELIG-01 in {stdout}");
    assert!(stdout.contains("replace L3..L8:"), "missing replace L3..L8: in {stdout}");
}

#[test]
fn knockout_catalyze_wald_censorship_and_horizontal_ballot_guard() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let pure_src = concat!(
        "/// @domain a: 0..=1000\n",
        "/// @domain b: 0..=1000\n",
        "pub fn pure_mix(a: u64, b: u64) -> u64 {\n",
        "    a.wrapping_add(b ^ 0x5A)\n",
        "}\n",
    );
    let tag_hot_fn = concat!(
        "const TAG_MASK: u32 = 0xFFFF_0000;\n",
        "pub fn probe_tags(slots: &[u32], n: usize, tag: u32) -> usize {\n",
        "    for i in 0..n {\n",
        "        let slot = slots[i];\n",
        "        if (slot & TAG_MASK) == tag { return i; }\n",
        "    }\n",
        "    n\n",
        "}\n",
    );
    let combined_src = format!("{pure_src}{tag_hot_fn}");
    let tiny_tag_src = tag_hot_fn.replacen("for i in 0..n {", "for i in 0..8 {", 1);

    let r_pure = catalyze_rust_source("pure.rs", pure_src, &zen2, opts);
    let r_comb = catalyze_rust_source("comb.rs", &combined_src, &zen2, opts);
    let r_hot = catalyze_rust_source("tag_hot.rs", tag_hot_fn, &zen2, opts);
    let r_tiny = catalyze_rust_source("tag_tiny.rs", &tiny_tag_src, &zen2, opts);

    assert!(r_pure.proven_fns >= 1, "pure_mix must be proven, got {}", r_pure.proven_fns);
    assert_eq!(r_pure.censored_hot_loops, 0, "pure file must have 0 censored hot loops");
    assert_eq!(r_pure.observed_coverage_pct, 100, "pure file must report 100% observed coverage");

    assert_eq!(r_comb.censored_hot_loops, 1, "unlowered hot loop must raise censored_hot_loops");
    assert_ne!(
        r_pure.censored_hot_loops, r_comb.censored_hot_loops,
        "adding an unlowered hot loop must raise censored_hot_loops"
    );
    assert!(
        r_comb.observed_coverage_pct < r_pure.observed_coverage_pct,
        "coverage must drop: comb={} pure={}",
        r_comb.observed_coverage_pct,
        r_pure.observed_coverage_pct
    );
    assert_ne!(
        r_pure.observed_coverage_pct, r_comb.observed_coverage_pct,
        "Wald censorship accounting must drop observed_coverage_pct when hot loops are unlowered"
    );
    let fmt_comb = r_comb.format_report(8);
    assert!(
        fmt_comb.contains("[PERF-WALD-CENSORSHIP]")
            && fmt_comb.contains("horiz_catalyzable=1")
            && fmt_comb.contains("censored_hot_loops=1")
            && fmt_comb.contains("observed_pct=50%"),
        "missing [PERF-WALD-CENSORSHIP] summary in:\n{fmt_comb}"
    );

    let h = r_hot.hints.first().expect("hot tag-probe loop must emit HorizontalBallot hint");
    assert!(
        h.blockers.contains(&CatalyzeBlocker::HorizontalBallot),
        "missing HorizontalBallot in {:?}",
        h.blockers
    );
    assert!(
        h.replacement_patch.contains("probe_tag8_ballot")
            && h.replacement_patch.contains("[u32; 8]")
            && h.replacement_patch.contains("if out_mask[0] != 0")
            && h.replacement_patch.contains("trailing_zeros"),
        "HorizontalBallot patch missing canonical probe_tag8_ballot + Leroy guard: {}",
        h.replacement_patch
    );
    assert!(h.ntf1_verified && verify_ntf1_source("ballot.ntf1", &h.ntf1_spec).is_ok());

    assert!(r_tiny.hints.is_empty(), "<16-trip tag check must be suppressed by Fog/Engler brake");
    assert!(r_tiny.suppressed_cold_or_tiny > 0, "must count suppressed <16-trip tag loop");
    assert_ne!(
        r_hot.hints.len(), r_tiny.hints.len(),
        "hot tag-probe vs 8-trip tag check must differ under Fog/Engler bypass brake"
    );

    let tmp_path = std::env::temp_dir().join(format!(
        "zc_wald_ballot_{}.rs",
        std::process::id()
    ));
    std::fs::write(&tmp_path, &combined_src).expect("write temp wald rs");
    let out = Command::new(env!("CARGO_BIN_EXE_zero-check"))
        .args(["--no-ledger", "--catalyze", "--cpu", "zen2_rome"])
        .arg(&tmp_path)
        .output()
        .expect("run zero-check --catalyze wald");
    let _ = std::fs::remove_file(&tmp_path);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "CLI failed: stdout={stdout} stderr={stderr}");
    assert!(stdout.contains("[PERF-WALD-CENSORSHIP]"), "CLI missing [PERF-WALD-CENSORSHIP]: {stdout}");
    assert!(stdout.contains("HorizontalBallot"), "CLI missing HorizontalBallot: {stdout}");
}

#[test]
fn knockout_catalyze_horizontal_kernel_lifts_wald_coverage() {
    let (zen2, _) = resolve_cpu_profile("zen2_rome", None).expect("zen2_rome");
    let opts = PerfOptions::default();

    let before_src = concat!(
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
        "pub fn match_mismatch_break(a: &[u8], b: &[u8], max_len: usize) -> usize {\n",
        "    let mut len = 0usize;\n",
        "    while len < max_len {\n",
        "        if a[len] != b[len] { break; }\n",
        "        len += 1;\n",
        "    }\n",
        "    len\n",
        "}\n",
    );
    let after_src = concat!(
        "pub fn probe_tag8_ballot(\n",
        "    slots: &[u32; 8], mask: &[u32; 1], tag: &[u32; 1], out_mask: &mut [u32; 1],\n",
        ") {\n",
        "    let (m_val, t_val) = (mask[0], tag[0]);\n",
        "    let mut bits = 0u32;\n",
        "    for k in 0..8usize {\n",
        "        bits |= (((slots[k] & m_val) == t_val) as u32) << k;\n",
        "    }\n",
        "    out_mask[0] = bits;\n",
        "}\n",
        "pub fn match_eq32_len(a: &[u8; 32], b: &[u8; 32], out_len: &mut [u32; 1]) {\n",
        "    let mut eq_mask = 0u32;\n",
        "    for k in 0..32usize {\n",
        "        eq_mask |= ((a[k] == b[k]) as u32) << k;\n",
        "    }\n",
        "    let diff = ((!eq_mask) as u64) | (1u64 << 32);\n",
        "    out_len[0] = diff.trailing_zeros() as u32;\n",
        "}\n",
    );

    let before = catalyze_rust_source("before_horiz.rs", before_src, &zen2, opts);
    let after = catalyze_rust_source("after_horiz.rs", after_src, &zen2, opts);

    assert!(before.censored_hot_loops >= 2, "expected >=2 censored hot loops, got {}", before.censored_hot_loops);
    assert!(
        before.horizontal_candidates >= 2,
        "expected >=2 horizontal candidates, got {}",
        before.horizontal_candidates
    );
    assert!(
        before.observed_coverage_pct < 100,
        "raw scalar horizontal loops must censor coverage: {}",
        before.observed_coverage_pct
    );
    let has_tag8 = before.hints.iter().any(|h| {
        h.blockers.contains(&CatalyzeBlocker::HorizontalBallot)
            && h.replacement_patch.contains("probe_tag8_ballot")
    });
    let has_eq32_while = before.hints.iter().any(|h| {
        h.fn_name == "match_prefix"
            && h.blockers.contains(&CatalyzeBlocker::HorizontalBallot)
            && h.replacement_patch.contains("match_eq32_len")
            && h.replacement_patch.contains("1u64 << 32")
    });
    let has_eq32_break = before.hints.iter().any(|h| {
        h.fn_name == "match_mismatch_break"
            && h.blockers.contains(&CatalyzeBlocker::HorizontalBallot)
            && h.replacement_patch.contains("match_eq32_len")
            && h.replacement_patch.contains("1u64 << 32")
    });
    assert!(has_tag8, "missing probe_tag8_ballot hint in {:?}", before.hints);
    assert!(has_eq32_while, "missing while-header match_eq32_len hint in {:?}", before.hints);
    assert!(has_eq32_break, "missing break-body match_eq32_len hint in {:?}", before.hints);

    assert!(after.proven_fns >= 2, "expected both canonical horizontal kernels proven, got {}", after.proven_fns);
    assert_eq!(after.censored_hot_loops, 0, "canonical kernels must leave 0 censored hot loops");
    assert_eq!(after.observed_coverage_pct, 100, "canonical kernels must achieve 100% observed coverage");
    assert_ne!(
        before.censored_hot_loops, after.censored_hot_loops,
        "horizontal refactoring must drop censored_hot_loops"
    );
    assert_ne!(
        before.observed_coverage_pct, after.observed_coverage_pct,
        "horizontal refactoring must lift observed_coverage_pct"
    );
    assert!(
        after.observed_coverage_pct > before.observed_coverage_pct,
        "after {}% must exceed before {}%",
        after.observed_coverage_pct,
        before.observed_coverage_pct
    );
}
