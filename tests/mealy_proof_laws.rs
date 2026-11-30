#![forbid(unsafe_code)]

use std::fs;
use zero_check::{
    verify_crate_functions_with_opts, verify_rust_functions_with_opts, ArchProfile, RefineConfig,
    RustFeOptions,
};

fn mealy_opts() -> RustFeOptions {
    RustFeOptions {
        skip_cfg_test: true,
        enforce_reg_budget: false,
        interprocedural_reachability: false,
    }
}

fn verify_src(name: &str, src: &str) -> zero_check::RustProofReport {
    verify_rust_functions_with_opts(
        name,
        src,
        ArchProfile::X86_64Avx2,
        RefineConfig::default(),
        mealy_opts(),
    )
}

#[test]
fn law_ir1_loops_arrays_shifts_and_bit_ops() {
    let good_src = r#"
        pub fn cursor_sum_while(buf: &[u8]) -> u32 {
            let mut i: usize = 0;
            let mut acc: u32 = 0;
            while i < buf.len() {
                acc = acc.wrapping_add(buf[i] as u32);
                i += 1;
            }
            acc
        }

        pub fn hist_for_and_array(buf: &[u8]) -> u32 {
            let mut hist = [0u32; 256];
            for i in 0..buf.len() {
                let b = buf[i] as usize;
                hist[b] = hist[b].wrapping_add(1);
            }
            hist[0]
        }

        pub fn shifts_and_bit_methods(x: u32, y: u32) -> u32 {
            let mut v: u32 = 1;
            v <<= 3;
            v >>= 1;
            let lz_term = if x != 0 { 31 - x.leading_zeros() } else { 0 };
            let pop_term = if x != 0 { 100 / x.count_ones() } else { 0 };
            let d = x.abs_diff(y);
            let p2: u32 = if x.is_power_of_two() { 1 } else { 0 };
            let narrow = match u32::try_from(v) {
                Ok(n) => n,
                Err(_) => 0,
            };
            lz_term
                .wrapping_add(pop_term)
                .wrapping_add(d)
                .wrapping_add(p2)
                .wrapping_add(narrow)
        }
    "#;
    let good = verify_src("ir1_good.rs", good_src);
    assert!(good.skipped_non_kernel_fns.is_empty(), "skipped={:?}", good.skipped_non_kernel_fns);
    assert!(good.failed.is_empty(), "failed={:?}", good.failed);
    assert_eq!(good.proven.len(), 3, "proven={:?}", good.proven);

    // Counterfactual knockouts: every unguarded fault MUST fail closed.
    let bad_for = verify_src(
        "ir1_bad_for.rs",
        r#"
        pub fn bad_for_oob(buf: &[u8]) -> u8 {
            let mut acc: u8 = 0;
            for i in 0..buf.len() {
                acc = acc.wrapping_add(buf[i + 1]);
            }
            acc
        }
        "#,
    );
    assert!(bad_for.skipped_non_kernel_fns.is_empty());
    assert_ne!(bad_for.failed.len(), good.failed.len(), "for OOB must fail closed");

    let bad_while = verify_src(
        "ir1_bad_while.rs",
        r#"
        pub fn bad_while_oob(buf: &[u8]) -> u8 {
            let mut i: usize = 0;
            let mut acc: u8 = 0;
            while i < buf.len() {
                acc = acc.wrapping_add(buf[i + 1]);
                i += 1;
            }
            acc
        }
        "#,
    );
    assert!(bad_while.skipped_non_kernel_fns.is_empty());
    assert_ne!(bad_while.failed.len(), good.failed.len(), "while OOB must fail closed");

    let bad_lz = verify_src(
        "ir1_bad_lz.rs",
        r#"
        pub fn bad_leading_zeros(x: u32) -> u32 {
            31 - x.leading_zeros()
        }
        "#,
    );
    assert!(bad_lz.skipped_non_kernel_fns.is_empty());
    assert_ne!(bad_lz.failed.len(), good.failed.len(), "31 - 0u32.leading_zeros() must fail");

    let bad_pop = verify_src(
        "ir1_bad_pop.rs",
        r#"
        pub fn bad_count_ones(x: u32) -> u32 {
            100 / x.count_ones()
        }
        "#,
    );
    assert!(bad_pop.skipped_non_kernel_fns.is_empty());
    assert_ne!(bad_pop.failed.len(), good.failed.len(), "100 / 0u32.count_ones() must fail");
}

#[test]
fn law_ir2_struct_array_and_mut_self_methods() {
    let good_src = r#"
        pub struct RingCursor<'a> {
            pub arr: [u32; 16],
            pub data: &'a [u8],
            pub pos: usize,
        }

        impl<'a> RingCursor<'a> {
            pub fn peek_or_zero(&self) -> u32 {
                if self.pos < self.data.len() {
                    self.data[self.pos] as u32
                } else {
                    0
                }
            }

            pub fn bump_slot(&mut self, slot: usize) -> u32 {
                let v = self.peek_or_zero();
                let idx = slot & 15;
                self.arr[idx] = self.arr[idx].wrapping_add(v);
                self.arr[idx]
            }
        }
    "#;
    let good = verify_src("ir2_good.rs", good_src);
    assert!(good.skipped_non_kernel_fns.is_empty(), "skipped={:?}", good.skipped_non_kernel_fns);
    assert!(good.failed.is_empty(), "failed={:?}", good.failed);
    assert_eq!(good.proven.len(), 2, "proven={:?}", good.proven);

    // Counterfactual knockout: unguarded self.arr[self.pos] MUST fail closed.
    let bad = verify_src(
        "ir2_bad.rs",
        r#"
        pub struct RingCursor<'a> {
            pub arr: [u32; 16],
            pub data: &'a [u8],
            pub pos: usize,
        }

        impl<'a> RingCursor<'a> {
            pub fn bad_arr_index(&mut self) -> u32 {
                self.arr[self.pos]
            }
        }
        "#,
    );
    assert!(bad.skipped_non_kernel_fns.is_empty());
    assert_ne!(bad.failed.len(), good.failed.len(), "unguarded self.arr[self.pos] must fail");
}

#[test]
fn law_ir3_result_question_mark_and_let_else() {
    let good_src = r#"
        pub enum MyErr {
            At(usize),
            BadVal,
        }

        /// @domain i: 0..=1000
        pub fn read_byte_checked(buf: &[u8], i: usize) -> Result<u32, MyErr> {
            let Some(&b) = buf.get(i) else {
                return Err(MyErr::At(i + 1));
            };
            let v = match u32::try_from(b) {
                Ok(n) => n,
                Err(_) => return Err(MyErr::BadVal),
            };
            Ok(v)
        }

        /// @domain i: 0..=1000
        pub fn read_pair_qmark(buf: &[u8], i: usize) -> Result<u32, MyErr> {
            let a = read_byte_checked(buf, i)?;
            let b = read_byte_checked(buf, i + 1)?;
            Ok(a.wrapping_add(b))
        }
    "#;
    let good = verify_src("ir3_good.rs", good_src);
    assert!(good.skipped_non_kernel_fns.is_empty(), "skipped={:?}", good.skipped_non_kernel_fns);
    assert!(good.failed.is_empty(), "failed={:?}", good.failed);
    assert_eq!(good.proven.len(), 2, "proven={:?}", good.proven);

    // Counterfactual knockout (a): div0 statement inside else branch MUST be actively checked.
    let bad_stmt = verify_src(
        "ir3_bad_stmt.rs",
        r#"
        pub enum MyErr {
            At(usize),
        }

        pub fn bad_else_stmt_div0(buf: &[u8], i: usize, d: usize) -> Result<u32, MyErr> {
            let Some(&b) = buf.get(i) else {
                let q = 100 / d;
                return Err(MyErr::At(q));
            };
            Ok(b as u32)
        }
        "#,
    );
    assert!(bad_stmt.skipped_non_kernel_fns.is_empty());
    assert!(!bad_stmt.failed.is_empty());
    assert_ne!(
        bad_stmt.failed.len(),
        good.failed.len(),
        "div0 statement inside else branch must fail closed"
    );

    // Counterfactual knockout (b): inline `/` inside opaque Err(...) MUST never falsely prove.
    let bad_inline = verify_src(
        "ir3_bad_inline.rs",
        r#"
        pub enum MyErr {
            At(usize),
        }

        pub fn bad_err_ctor_div0(buf: &[u8], i: usize, d: usize) -> Result<u32, MyErr> {
            let Some(&b) = buf.get(i) else {
                return Err(MyErr::At(100 / d));
            };
            Ok(b as u32)
        }
        "#,
    );
    assert!(bad_inline.proven.is_empty(), "proven={:?}", bad_inline.proven);
    assert_ne!(bad_inline.proven.len(), good.proven.len());
    assert!(
        !bad_inline.skipped_non_kernel_fns.is_empty() || !bad_inline.failed.is_empty(),
        "opaque Err(...) with `/` must fail closed"
    );
}

#[test]
fn law_ir4_modular_fn_summary_and_domain_contracts() {
    let base = std::env::temp_dir().join(format!("zchk_ir4_sum_{}", std::process::id()));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(&base).expect("create temp dir");

    // Cross-file modular verification: caller in b.rs CANNOT inline a.rs::quantize_bucket,
    // so it MUST use FnSummary with @domain x: 1..=100 and @domain ret: 0..=15.
    fs::write(
        base.join("a.rs"),
        r#"
        /// @domain x: 1..=100
        /// @domain ret: 0..=15
        pub fn quantize_bucket(x: u32) -> u32 {
            (x - 1) & 15
        }
        "#,
    )
    .expect("write a.rs");
    fs::write(
        base.join("b.rs"),
        r#"
        /// @domain x: 1..=100
        pub fn lookup_with_summary(table: &[u32; 16], x: u32) -> u32 {
            let idx = quantize_bucket(x) as usize;
            table[idx]
        }
        "#,
    )
    .expect("write b.rs");

    let good_reps = verify_crate_functions_with_opts(
        &base,
        ArchProfile::X86_64Avx2,
        RefineConfig::default(),
        &[],
        mealy_opts(),
    )
    .expect("verify good crate");
    let good_proven: usize = good_reps.iter().map(|r| r.proven.len()).sum();
    let good_failed: usize = good_reps.iter().map(|r| r.failed.len()).sum();
    let good_skipped: usize = good_reps.iter().map(|r| r.skipped_non_kernel_fns.len()).sum();
    assert_eq!(good_skipped, 0, "reports={good_reps:?}");
    assert_eq!(good_failed, 0, "reports={good_reps:?}");
    assert_eq!(good_proven, 2, "both callee and cross-file caller must prove");

    // Counterfactual knockout A: caller violates @domain x: 1..=100 precondition on summarized callee.
    fs::write(
        base.join("b.rs"),
        r#"
        pub fn bad_caller_precond(table: &[u32; 16], x: u32) -> u32 {
            let idx = quantize_bucket(x) as usize;
            table[idx]
        }
        "#,
    )
    .expect("write bad b.rs");
    let bad_pre = verify_crate_functions_with_opts(
        &base,
        ArchProfile::X86_64Avx2,
        RefineConfig::default(),
        &[],
        mealy_opts(),
    )
    .expect("verify bad precond crate");
    let bad_pre_failed: usize = bad_pre.iter().map(|r| r.failed.len()).sum();
    assert_ne!(bad_pre_failed, good_failed, "violated @domain precondition must fail closed");

    // Counterfactual knockout B: callee lies about @domain ret: 0..=15 (including early return path).
    let bad_post = verify_src(
        "ir4_bad_post.rs",
        r#"
        /// @domain x: 1..=100
        /// @domain ret: 0..=15
        pub fn lying_postcond(x: u32) -> u32 {
            if x == 1 {
                return 99;
            }
            x & 15
        }
        "#,
    );
    assert!(bad_post.skipped_non_kernel_fns.is_empty());
    assert_ne!(bad_post.failed.len(), good_failed, "lied @domain ret postcondition must fail closed");

    let _ = fs::remove_dir_all(&base);
}
