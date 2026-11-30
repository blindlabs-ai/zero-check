use std::{collections::BTreeSet, fs, path::Path};

use crate::abstract_eval::{ArchProfile as Ap, Domain, Op, Program, ProofStatus, VerifyError};
use crate::lint_rs::LintKind;
use crate::ntf1::{verify_ntf1_source, Ntf1Error};
use crate::rust_fe::verify_rust_functions;
use crate::simd_fuzz::{
    eval_lanes_x8, fault_name, prove_exhaustive, ProofVerdict as Pv, RefineConfig,
    FAULT_DOUBLE_FREE, FAULT_OOB, FAULT_UAF, FAULT_UNINIT, LANES,
};
use crate::{verify_kernel_rust_source, verify_program as vp};

macro_rules! prog {
    ($n:expr; $($b:tt)*) => {{ let mut p = Program::new($n); prog!(@s p; $($b)*); p }};
    (@s $p:ident;) => {};
    (@s $p:ident; buf $v:ident=($n:expr,$l:expr,$m:expr,$r:expr,$o:expr,$d:expr); $($t:tt)*) => {
        let $v = $p.add_buf($n, $l, $m, $r, $o, $d); prog!(@s $p; $($t)*);
    };
    (@s $p:ident; uninit $v:ident=($n:expr,$l:expr,$m:expr,$r:expr,$o:expr,$d:expr); $($t:tt)*) => {
        let $v = $p.add_uninit_buf($n, $l, $m, $r, $o, $d); prog!(@s $p; $($t)*);
    };
    (@s $p:ident; param $v:ident=$d:expr; $($t:tt)*) => { let $v = $p.add_param($d); prog!(@s $p; $($t)*); };
    (@s $p:ident; let $v:ident=$op:expr; $($t:tt)*) => { let $v = $p.push($op); prog!(@s $p; $($t)*); };
    (@s $p:ident; do $op:expr; $($t:tt)*) => { $p.push($op); prog!(@s $p; $($t)*); };
    (@s $p:ident; out $v:expr; $($t:tt)*) => { $p.add_output($v); prog!(@s $p; $($t)*); };
}

#[derive(Clone, Debug)]
pub struct GauntletSummary {
    pub checks_passed: usize, pub checks_total: usize,
    pub proven_invariants: Vec<String>, pub learned_guards: Vec<String>, pub failures: Vec<String>,
}

impl GauntletSummary {
    #[must_use]
    pub fn is_clean(&self) -> bool { self.failures.is_empty() && self.checks_passed == self.checks_total }
    fn rec(&mut self, ok: bool, inv: Option<&str>, guard: Option<&str>, fail: &str) {
        if ok {
            self.checks_passed += 1;
            if let Some(i) = inv { self.proven_invariants.push(i.into()); }
            if let Some(g) = guard { self.learned_guards.push(g.into()); }
        } else { self.failures.push(fail.into()); }
    }
}

/// Build the non-linear `(x * x) % 16` kernel on `x in [0, 1000]` with optional fault at `x == 777`.
#[must_use]
pub fn build_quad_mod16_kernel(with_777_fault: bool) -> Program {
    let name = if with_777_fault { "quad_mod16_fault777" } else { "quad_mod16_clean" };
    let mut p = prog!(name;
        buf lut=("qr16_lut", 10, false, 1, 0, Domain::range(0, 255)); param x=Domain::range(0, 1000);
        let sq=Op::Mul(x, x); let c16=Op::Const(16); let idx=Op::Rem(sq, c16); do Op::Load { buf: lut, idx };
    );
    if with_777_fault {
        let c777 = p.push(Op::Const(777)); let denom = p.push(Op::Sub(0, c777));
        let q = p.push(Op::Div(4, denom)); p.add_output(q);
    } else { p.add_output(4); }
    p
}

fn check_miri_suite(s: &mut GauntletSummary) {
    let cfg = RefineConfig::default();
    let alias = prog!("miri_noalias";
        buf a=("a", 16, true, 1, 0, Domain::range(0, 100));
        buf b=("b", 16, false, 1, 8, Domain::range(0, 100));
        param i=Domain::range(0, 15); let v=Op::Load { buf: b, idx: i };
        let st=Op::Store { buf: a, idx: i, val: v }; out st;
    );
    s.rec(
        matches!(vp(&alias, Ap::Aarch64Neon, cfg), Err(VerifyError::NoAliasViolation { .. })),
        None, Some("miri:noalias rejected overlapping &mut/& in region 1"),
        "miri:noalias failed to catch overlap",
    );
    let sh = prog!("miri_shl64"; param x=Domain::range(0, 100); let o=Op::Shl(x, 64); out o;);
    s.rec(
        matches!(vp(&sh, Ap::X86_64Avx2, cfg), Err(VerifyError::ShiftOverflow { lo: 64, hi: 64, .. })),
        None, Some("miri:shift_ub rejected << 64 statically"), "miri:shift_ub failed to catch << 64",
    );
    let dv = prog!("miri_div0_42";
        param xd=Domain::range(0, 100_000); let c100=Op::Const(100); let c42=Op::Const(42);
        let sub=Op::Sub(xd, c42); let q=Op::Div(c100, sub); out q;
    );
    let dv_ok = matches!(
        vp(&dv, Ap::Aarch64Neon, cfg),
        Err(VerifyError::CounterexampleFound { inputs, .. }) if inputs == vec![42]
    );
    s.rec(dv_ok, None, Some("miri:div0 ce=[42] isolated in [0..=100000]"), "miri:div0 missed x == 42");
    let eg = prog!("miri_egraph";
        buf tb=("tbl", 16, false, 1, 0, Domain::range(0, 255)); param xe=Domain::range(0, 1000);
        let c12=Op::Const(12); let sm=Op::Add(xe, c12); let df=Op::Sub(sm, xe);
        let ld=Op::Load { buf: tb, idx: df }; out ld;
    );
    if matches!(vp(&eg, Ap::Aarch64Neon, cfg), Ok(r) if r.abstract_report.status == ProofStatus::ProvenSafe) {
        s.proven_invariants.push(
            "miri:egraph (x + 12) - x == 12 statically proven on x in 0..=1000".into(),
        );
    }
}

fn check_asan_suite(s: &mut GauntletSummary) {
    let cfg = RefineConfig::default();
    let oob = prog!("asan_oob16";
        buf b=("arr", 16, false, 1, 0, Domain::range(0, 255)); param x=Domain::range(0, 16);
        let v=Op::Load { buf: b, idx: x }; out v;
    );
    match prove_exhaustive(&oob, cfg) {
        Pv::Counterexample { input, fault, synthesized_guard, .. }
            if input == vec![16] && (fault & FAULT_OOB) != 0 && synthesized_guard == "p0 in 0..=15" =>
        {
            s.checks_passed += 1;
            let f = fault_name(fault);
            s.learned_guards.push(format!("asan:oob16 fault={f} ce={input:?} guard=({synthesized_guard})"));
        }
        other => s.failures.push(format!("asan:oob16 unexpected verdict: {other:?}")),
    }
    let uaf = prog!("asan_uaf";
        buf bu=("heap", 16, true, 1, 0, Domain::range(0, 255)); param iu=Domain::range(0, 15);
        do Op::Free(bu); let lu=Op::Load { buf: bu, idx: iu }; out lu;
    );
    if let Err(VerifyError::UseAfterFree { buf, generation, .. }) = vp(&uaf, Ap::Aarch64Neon, cfg) {
        let msg = format!("asan:uaf fault=UseAfterFree buf={buf} gen={generation} simd_lanes=8/8");
        let ok = eval_lanes_x8(&uaf, &[[0; LANES]]).faults.iter().all(|&f| (f & FAULT_UAF) != 0);
        s.rec(ok, None, Some(&msg), "asan:uaf SIMD replay missed FAULT_UAF");
    } else { s.failures.push("asan:uaf static missed UAF".into()); }
    let df = prog!("asan_double_free";
        buf bd=("heap", 16, true, 1, 0, Domain::range(0, 255)); do Op::Free(bd); let f2=Op::Free(bd); out f2;
    );
    if let Err(VerifyError::DoubleFree { buf, generation, .. }) = vp(&df, Ap::Aarch64Neon, cfg) {
        let msg = format!("asan:double_free fault=DoubleFree buf={buf} gen={generation} simd_lanes=8/8");
        let ok = eval_lanes_x8(&df, &[]).faults.iter().all(|&f| (f & FAULT_DOUBLE_FREE) != 0);
        s.rec(ok, None, Some(&msg), "asan:double_free SIMD replay missed FAULT_DOUBLE_FREE");
    } else { s.failures.push("asan:double_free static missed DoubleFree".into()); }
    let uninit = prog!("asan_uninit";
        uninit bn=("scratch", 16, true, 1, 0, Domain::range(0, 255)); param ix=Domain::range(0, 15);
        let ln=Op::Load { buf: bn, idx: ix }; out ln;
    );
    let init_ok = prog!("asan_init_ok";
        uninit bi=("scratch", 16, true, 1, 0, Domain::range(0, 255)); param ii=Domain::range(0, 15);
        let cv=Op::Const(7); do Op::Store { buf: bi, idx: ii, val: cv };
        let li=Op::Load { buf: bi, idx: ii }; out li;
    );
    let lanes = [0, 1, 2, 3, 4, 5, 6, 7];
    let ok = matches!(vp(&uninit, Ap::Aarch64Neon, cfg), Err(VerifyError::UninitializedRead { .. }))
        && vp(&init_ok, Ap::Aarch64Neon, cfg).is_ok()
        && eval_lanes_x8(&uninit, &[lanes]).faults.iter().all(|&f| (f & FAULT_UNINIT) != 0);
    s.rec(
        ok, Some("asan:init_mask store(buf[x]) -> load(buf[x]) proven initialized"),
        Some("asan:uninit fault=UninitializedRead buf=0 idx=[0..=15] simd_lanes=8/8"),
        "asan:uninit knockout failed",
    );
}

fn check_kani_and_arch_suite(s: &mut GauntletSummary) {
    let cfg = RefineConfig::default();
    let v_ok = prove_exhaustive(&build_quad_mod16_kernel(false), cfg);
    let v_bad = prove_exhaustive(&build_quad_mod16_kernel(true), cfg);
    match (v_ok, v_bad) {
        (
            Pv::ProvenTotal { boxes_discharged, learned_invariants },
            Pv::Counterexample { input, fault, synthesized_guard, .. },
        ) if boxes_discharged > 0 && input == vec![777]
            && synthesized_guard == "p0 in 0..=776 || p0 in 778..=1000" =>
        {
            s.checks_passed += 1;
            let inv = format!("kani:quad_mod16 ProvenTotal boxes={boxes_discharged} domain=[0..=1000]");
            s.proven_invariants.push(inv);
            for li in learned_invariants { s.proven_invariants.push(format!("kani:quad_mod16 {li}")); }
            let f = fault_name(fault);
            let grd = format!("kani:quad_mod16_777 fault={f} ce={input:?} guard=({synthesized_guard})");
            s.learned_guards.push(grd);
        }
        (vc, vb) => s.failures.push(format!("kani:quad_mod16 unexpected: clean={vc:?}, buggy={vb:?}")),
    }
    let mut k20 = Program::new("arch_20reg");
    k20.simd_lanes = 2;
    for _ in 0..20 { let p = k20.add_param(Domain::range(0, 1000)); k20.add_output(p); }
    let ok20 = matches!(
        vp(&k20, Ap::X86_64Avx2, cfg),
        Err(VerifyError::RegisterSpill { peak_gprs: 20, max_gprs: 14, .. })
    ) && vp(&k20, Ap::Aarch64Neon, cfg).is_ok();
    s.rec(
        ok20, Some("arch:20reg avx2=spill(20/14) neon=pass(20/28,20/32)"), None,
        "arch:20reg dual-arch spill knockout failed",
    );
    let ok = verify_ntf1_source(
        "inline.ntf1",
        "NTF1 airlock\n+t zero_cc -> zero_check\n+t zero_check -> Fault.Spill\n\
         -t Fault.Spill <- Guard.Avx2\n0t zero_cc >< zero_check\n",
    );
    let bad_svo = verify_ntf1_source("svo.ntf1", "NTF1 airlock\n# this is prose\n+t a -> b\n");
    let bad_cov = verify_ntf1_source("uncov.ntf1", "NTF1 airlock\n+t a -> Fault.Leak\n");
    let ntf_ok = matches!(ok, Ok(ref r) if r.canonical_idempotent && r.faults_covered == 1)
        && matches!(bad_svo, Err(Ntf1Error::SvoTax { .. }))
        && matches!(bad_cov, Err(Ntf1Error::UncoveredFault { .. }));
    s.rec(
        ntf_ok, Some("ntf1:airlock canonical_idempotent=true faults_covered=1"),
        Some("ntf1:svo_and_retro rejected SVO prose and uncovered Fault.Leak"),
        "ntf1:airlock knockout failed",
    );
    let rs_ok = "/// @domain x: 0..=1000\npub fn lut_ok(x: i64, tbl: &[i64; 10]) -> i64 \
                 { tbl[((x * x) % 16) as usize] }\n";
    let rs_bad = "/// @domain x: 0..=1000\npub fn lut_bad(x: i64, tbl: &[i64; 10]) -> i64 \
                  { tbl[((x * x) % 16) as usize] / (x - 777) }\n";
    let rs_panic = "pub fn bad_k(x: Option<i64>) -> i64 { x.unwrap() }\n";
    let bad_res = verify_rust_functions("bad.rs", rs_bad, Ap::X86_64Avx2, cfg);
    let c777 = matches!(
        bad_res.failed.first().map(|f| &f.error),
        Some(VerifyError::CounterexampleFound { inputs, .. }) if inputs == &vec![777]
    );
    let p_res = verify_kernel_rust_source("panic.rs", rs_panic, Ap::X86_64Avx2, cfg);
    let cpan = matches!(p_res, Err(VerifyError::LintViolations { count: 1 }))
        && crate::scan_rust_source("panic.rs", rs_panic)
            .findings.iter().any(|f| f.kind == LintKind::PanicCall);
    let fe_ok = verify_kernel_rust_source("ok.rs", rs_ok, Ap::X86_64Avx2, cfg).is_ok() && c777 && cpan;
    s.rec(
        fe_ok, Some("rust_fe:lut_ok ProvenTotal directly from .rs source"),
        Some("rust_fe:div0_777_and_kernel_panic rejected x==777 and .unwrap()"),
        "rust_fe:raw .rs semantic knockout failed",
    );
}

/// Run the full Miri/ASan/Kani/AVX2/NEON/NTF1/Rust-FE self-verification gauntlet.
#[must_use]
pub fn run_gauntlet() -> GauntletSummary {
    let mut s = GauntletSummary {
        checks_passed: 0, checks_total: 11,
        proven_invariants: Vec::new(), learned_guards: Vec::new(), failures: Vec::new(),
    };
    check_miri_suite(&mut s); check_asan_suite(&mut s); check_kani_and_arch_suite(&mut s);
    s
}

/// Zero-dependency autopoietic JSON ledger persisting proven invariants and learned guards across runs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AutopoieticLedger {
    pub epochs: u64, pub crates_verified: usize, pub files_scanned: usize, pub lines_scanned: usize,
    pub lint_errors: usize, pub lint_warnings: usize, pub gauntlet_passed: usize, pub gauntlet_total: usize,
    pub elapsed_us: u64, pub proven_invariants: BTreeSet<String>, pub learned_guards: BTreeSet<String>,
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""), b'\\' => out.push_str("\\\\"), b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"), b'\t' => out.push_str("\\t"), 0x20..=0x7E => out.push(b as char),
            o => out.push_str(&format!("\\u00{o:02x}")),
        }
    }
    out.push('"');
    out
}

/// @domain b: 0..=255
const fn unescape_json_byte(b: u8) -> u8 {
    if b == 110 { 10 } else if b == 114 { 13 } else if b == 116 { 9 } else { b }
}

fn parse_u64_field(src: &str, key: &str) -> Option<u64> {
    let needle = format!("\"{key}\"");
    let rest = src[src.find(&needle)? + needle.len()..].trim_start().strip_prefix(':')?.trim_start();
    rest[..rest.bytes().take_while(u8::is_ascii_digit).count()].parse().ok()
}

fn parse_string_array(src: &str, key: &str) -> BTreeSet<String> {
    let needle = format!("\"{key}\"");
    let Some(pos) = src.find(&needle) else { return BTreeSet::new(); };
    let rest = &src[pos + needle.len()..];
    let Some(lb) = rest.find('[') else { return BTreeSet::new(); };
    let (mut out, mut item, mut in_str, mut esc) = (BTreeSet::new(), String::new(), false, false);
    for b in rest.as_bytes()[lb + 1..].iter().copied() {
        if esc { item.push(unescape_json_byte(b) as char); esc = false; }
        else if in_str && b == b'\\' { esc = true; }
        else if in_str && b == b'"' { out.insert(std::mem::take(&mut item)); in_str = false; }
        else if in_str { item.push(b as char); }
        else if b == b'"' { in_str = true; }
        else if b == b']' { break; }
    }
    out
}

impl AutopoieticLedger {
    #[must_use]
    pub fn from_json(src: &str) -> Self {
        Self {
            epochs: parse_u64_field(src, "epochs").unwrap_or(0),
            proven_invariants: parse_string_array(src, "proven_invariants"),
            learned_guards: parse_string_array(src, "learned_guards"),
            ..Self::default()
        }
    }
    #[must_use]
    pub fn load_or_new(path: &Path) -> Self {
        fs::read_to_string(path).map(|s| Self::from_json(&s)).unwrap_or_default()
    }
    pub fn absorb_invariants(
        &mut self,
        invariants: impl IntoIterator<Item = String>,
        guards: impl IntoIterator<Item = String>,
    ) {
        self.epochs = self.epochs.saturating_add(1);
        self.proven_invariants.extend(invariants);
        self.learned_guards.extend(guards);
    }
    #[must_use]
    pub fn to_json(&self) -> String {
        let fmt_arr = |set: &BTreeSet<String>| {
            if set.is_empty() { "[]".to_string() } else {
                let body = set.iter().map(|s| format!("    {}", json_escape(s)))
                    .collect::<Vec<_>>().join(",\n");
                format!("[\n{body}\n  ]")
            }
        };
        format!(
            "{{\n  \"schema\": \"zero-check.autopoietic/v2\",\n  \"epochs\": {},\n\
             \x20 \"crates_verified\": {},\n  \"files_scanned\": {},\n  \"lines_scanned\": {},\n\
             \x20 \"lint_errors\": {},\n  \"lint_warnings\": {},\n  \"gauntlet_passed\": {},\n\
             \x20 \"gauntlet_total\": {},\n  \"elapsed_us\": {},\n  \"proven_invariants\": {},\n\
             \x20 \"learned_guards\": {}\n}}\n",
            self.epochs, self.crates_verified, self.files_scanned, self.lines_scanned,
            self.lint_errors, self.lint_warnings, self.gauntlet_passed, self.gauntlet_total,
            self.elapsed_us, fmt_arr(&self.proven_invariants), fmt_arr(&self.learned_guards)
        )
    }
    pub fn save(&self, path: &Path) -> Result<(), VerifyError> {
        fs::write(path, self.to_json()).map_err(|e| VerifyError::Io(format!("{}: {e}", path.display())))
    }
}
