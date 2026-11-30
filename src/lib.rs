#![forbid(unsafe_code)]

macro_rules! define_errors {
    (@build $vis:vis $name:ident $f:ident [ $($vars:tt)* ] [ $($arms:tt)* ]) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        $vis enum $name { $($vars)* }
        impl std::fmt::Display for $name {
            fn fmt(&self, $f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                match self { $($arms)* }
            }
        }
        impl std::error::Error for $name {}
    };
    (@parse $vis:vis $name:ident $f:ident $v:tt $a:tt) => {
        $crate::define_errors!(@build $vis $name $f $v $a);
    };
    (@parse $vis:vis $name:ident $f:ident [$($v:tt)*] [$($a:tt)*]
        $var:ident ( $($tf:ident : $tt:ty),+ ) => ($fmt:expr $(, $arg:expr)*) $(, $($rest:tt)*)?) => {
        $crate::define_errors!(
            @parse $vis $name $f
            [$($v)* $var($($tt),+),]
            [$($a)* Self::$var($($tf),+) => write!($f, $fmt $(, $arg)*),]
            $($($rest)*)?
        );
    };
    (@parse $vis:vis $name:ident $f:ident [$($v:tt)*] [$($a:tt)*]
        $var:ident { $($sf:ident : $st:ty),+ } => ($fmt:expr $(, $arg:expr)*) $(, $($rest:tt)*)?) => {
        $crate::define_errors!(
            @parse $vis $name $f
            [$($v)* $var { $($sf : $st),+ },]
            [$($a)* Self::$var { $($sf),+ } => write!($f, $fmt $(, $arg)*),]
            $($($rest)*)?
        );
    };
    (@parse $vis:vis $name:ident $f:ident [$($v:tt)*] [$($a:tt)*]
        $var:ident => ($fmt:expr $(, $arg:expr)*) $(, $($rest:tt)*)?) => {
        $crate::define_errors!(
            @parse $vis $name $f
            [$($v)* $var,]
            [$($a)* Self::$var => write!($f, $fmt $(, $arg)*),]
            $($($rest)*)?
        );
    };
    ($vis:vis $name:ident { $($rest:tt)* }) => {
        $crate::define_errors!(@parse $vis $name f [] [] $($rest)*);
    };
}

macro_rules! define_ops {
    (@build $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum Op<Id> { $($v)* }
        impl<Id: Copy> Op<Id> {
            #[must_use]
            pub const fn is_pure(self) -> bool { !matches!(self, $($i)|*) }
            #[must_use]
            pub fn children(self) -> ([Id; 3], usize) where Id: Default {
                let $d = Id::default();
                match self { $($k)* }
            }
            pub fn map_ids<Out>(self, mut $f: impl FnMut(Id) -> Out) -> Op<Out> {
                match self { $($m)* }
            }
        }
    };
    (@parse $d:ident $f:ident $v:tt $i:tt $k:tt $m:tt) => {
        $crate::define_ops!(@build $d $f $v $i $k $m);
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @0 pure $n:ident($t:ty), $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n($t),] [$($i),*]
            [$($k)* Self::$n(_) => ([$d, $d, $d], 0),]
            [$($m)* Self::$n(x) => Op::$n(x),] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @0 eff $n:ident($t:ty), $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n($t),] [$($i,)* Self::$n(_)]
            [$($k)* Self::$n(_) => ([$d, $d, $d], 0),]
            [$($m)* Self::$n(x) => Op::$n(x),] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @0s eff $n:ident { $a:ident : $at:ty, $b:ident : $bt:ty }, $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n { $a: $at, $b: $bt },] [$($i,)* Self::$n { .. }]
            [$($k)* Self::$n { .. } => ([$d, $d, $d], 0),]
            [$($m)* Self::$n { $a, $b } => Op::$n { $a, $b },] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @1s eff $n:ident { $x:ident : $xt:ty, $id:ident : Id }, $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n { $x: $xt, $id: Id },] [$($i,)* Self::$n { .. }]
            [$($k)* Self::$n { $id, .. } => ([$id, $d, $d], 1),]
            [$($m)* Self::$n { $x, $id } => Op::$n { $x, $id: $f($id) },] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @1s pure $n:ident { $id:ident : Id, $x:ident : $xt:ty }, $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n { $id: Id, $x: $xt },] [$($i),*]
            [$($k)* Self::$n { $id, .. } => ([$id, $d, $d], 1),]
            [$($m)* Self::$n { $id, $x } => Op::$n { $id: $f($id), $x },] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @1t pure $n:ident(Id, $t:ty), $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n(Id, $t),] [$($i),*]
            [$($k)* Self::$n(a, _) => ([a, $d, $d], 1),]
            [$($m)* Self::$n(a, s) => Op::$n($f(a), s),] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @2 pure $n:ident(Id, Id), $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n(Id, Id),] [$($i),*]
            [$($k)* Self::$n(a, b) => ([a, b, $d], 2),]
            [$($m)* Self::$n(a, b) => Op::$n($f(a), $f(b)),] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @2k pure $n:ident($kty:ty, Id, Id), $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n($kty, Id, Id),] [$($i),*]
            [$($k)* Self::$n(_, a, b) => ([a, b, $d], 2),]
            [$($m)* Self::$n(k, a, b) => Op::$n(k, $f(a), $f(b)),] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @2s eff $n:ident { $x:ident : $xt:ty, $a:ident : Id, $b:ident : Id }, $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n { $x: $xt, $a: Id, $b: Id },] [$($i,)* Self::$n { .. }]
            [$($k)* Self::$n { $a, $b, .. } => ([$a, $b, $d], 2),]
            [$($m)* Self::$n { $x, $a, $b } => Op::$n { $x, $a: $f($a), $b: $f($b) },] $($r)*
        );
    };
    (@parse $d:ident $f:ident [$($v:tt)*] [$($i:pat),*] [$($k:tt)*] [$($m:tt)*]
        @3s pure $n:ident { $a:ident : Id, $b:ident : Id, $c:ident : Id }, $($r:tt)*) => {
        $crate::define_ops!(
            @parse $d $f [$($v)* $n { $a: Id, $b: Id, $c: Id },] [$($i),*]
            [$($k)* Self::$n { $a, $b, $c } => ([$a, $b, $c], 3),]
            [$($m)* Self::$n { $a, $b, $c } => Op::$n { $a: $f($a), $b: $f($b), $c: $f($c) },] $($r)*
        );
    };
    ($($r:tt)*) => {
        $crate::define_ops!(@parse d f [] [] [] [] $($r)*);
    };
}

pub(crate) use {define_errors, define_ops};

pub mod abstract_eval;
pub mod callgraph;
pub mod catalyze;
pub mod common;
pub mod dep_graph;
pub mod fractal_1d;
pub mod gauntlet;
pub mod goal_prescribe;
pub mod lint_rs;
pub mod linter_morphism;
pub mod mir_mono;
pub mod ntf1;
pub mod perf_lint;
pub mod poll_mealy;
pub mod rust_fe;
pub mod simd_fuzz;
pub mod tri_oracle;

use std::path::Path;

pub use abstract_eval::{
    AbstractReport, AllocState, ArchProfile, BufSpec, CmpKind, Domain, IrOp, NodeId, Op, Program,
    ProofStatus, RegBudget, ScheduleReport, VerifyError,
};
pub use callgraph::{CallGraph, CallerArgSummary, SuppressedHelper};
pub use catalyze::{
    catalyze_crate_dir, catalyze_rust_source, sethi_ullman_k_unroll, CatalyzeBlocker, CatalyzeHint,
    CatalyzeReport, DomainPatch,
};
pub use common::{
    is_ident_continue, is_ident_start, lookup_scalar_meta, strip_int_radix, ScalarMeta,
    SCALAR_METAS,
};
pub use dep_graph::{
    audit_dep_graph, cert_belongs_to_crate, dep_graph_exit_code, filter_certs_for_crate,
    kahn_topo_sort, parse_cargo_lock, parse_cargo_toml, parse_dep_graph_markdown,
    resolve_dep_graph, sha256_bytes, sha256_compress_state, sha256_file_hex, sha256_hex,
    CargoDepSpec, CargoManifest, DepAuditOptions, DepCrateAuditRow, DepCrateNode, DepGraphReport,
    DepOrigin, DepStatus, ExportedFnContract, LockPackage, LockSha256Status, SupplyChainFinding,
    DEP_GRAPH_SCHEMA_V1,
};
pub use fractal_1d::{
    audit_crate_decision_trees, audit_decision_tree_depth, dual_ballot_3state, emit_frac1,
    extract_crumb_u32, extract_nibble_u64, floor_log2_u64, format_fractal_json,
    format_fractal_report, fractal_tier_slots, haar2_fwd_i32, haar2_inv_i32, haar2_zero_detail,
    measure_run_surprisal_q4, parse_frac1, pow2_join_u32, pow2_split_u32, prescribe_fractal_1d,
    should_skip_by_surprisal_q4, surprisal_threshold_q4, Fractal1dPlan, TreeAuditKind,
    TreeDepthFinding, DEFAULT_TREE_DEPTH_LIMIT, TIER0_REG_MTF_SLOTS,
};
pub use gauntlet::{build_quad_mod16_kernel, run_gauntlet, AutopoieticLedger, GauntletSummary};
pub use goal_prescribe::{
    arena_bytes_for_layout, audit_source_against_blueprint, cycle_budget_q8, dp_bytes_for_win,
    emit_lz_blueprint_rust, false_tag_load_cyc_q8, format_prescribe_json, format_prescribe_report,
    log2_q8_u64, parse_lz_blueprint_rust, prefix_censorship_bits_q8, prescribe_lz_blueprint,
    ChainKind, CodecGoal, CorpusProfile, GoalDeviation, GoalDeviationKind, GoalError, LzBlueprint,
    OffsetCoding,
};
pub use lint_rs::{
    promote_kernel_strict, scan_crate_dir, scan_crate_dir_skip, scan_crate_dir_with_opts,
    scan_rust_source, scan_rust_source_with_opts, LintFinding, LintKind, LintOptions, LintReport,
    Severity,
};
pub use linter_morphism::{
    admit_linter_rewrite, morphism_rule_name, rule_code_to_id, synthesize_linter_morphisms,
    LinterMorphism, MORPH_RULE_REG_SPILL,
};
pub use mir_mono::{
    classify_protocol_wrapper_ty, monomorphize_rust_source, resolve_const_generic_default,
    MonoFnSpec, MonoParamBinding, ProtocolWrapperKind,
};
pub use ntf1::{
    check_svo_tax, emit_ntf1, parse_ntf1, verify_ntf1_file, verify_ntf1_source, Ntf1Doc, Ntf1Error,
    Ntf1Kind, Ntf1Report, Ntf1Stmt,
};
pub use perf_lint::{
    all_supported_cpu_specs, analyze_crate_perf, analyze_rust_source, detect_host_cpu_profile,
    parse_cpu_spec, resolve_cpu_profile, resolve_cpu_profiles, run_zero_cc_bench, CpuProfile,
    PerfFinding, PerfOptions, PerfReport, PerfRule, PerfSeverity, ProfileResidencyRow,
    DEFAULT_AMD_ZEN_EPYC_SPEC, DEFAULT_PORTABLE_SPEC,
};
pub use poll_mealy::{
    verify_poll_mealy_source, PinnedCoroutineSummary, PollMealyFrame, PollMealyReport, PollStep,
    MAX_POLL_MEALY_REGS, POLL_MEALY_CACHE_LINE_BYTES,
};
pub use rust_fe::{
    parse_rust_programs, parse_rust_programs_with_opts, verify_crate_functions,
    verify_crate_functions_skip, verify_crate_functions_with_opts, verify_rust_functions,
    verify_rust_functions_mono, verify_rust_functions_with_opts, ParsedRustUnit, RustFeOptions,
    RustFnFailure, RustProofReport, MAX_SYM_SLICE_LEN,
};
pub use simd_fuzz::{
    eval_lanes_x8, fault_name, format_box_invariant, prove_exhaustive, refine_and_fuzz,
    sample_batch_x8, sample_counterexample, synthesize_rust_poc_test,
    synthesize_rust_poc_test_for_prog, synthesize_rust_poc_test_named, BatchEval, Counterexample,
    ProofVerdict, RefineConfig, RefineReport, FAULT_DIV0, FAULT_DOUBLE_FREE, FAULT_NONE, FAULT_OOB,
    FAULT_OVERFLOW, FAULT_PANIC, FAULT_SHIFT, FAULT_UAF, FAULT_UNINIT, LANES,
};
pub use tri_oracle::{
    check_exit_code, detect_dead_kernels, parse_catalyze_json, parse_catalyze_markdown,
    permille_ratio, run_zero_check, run_zero_check_checked, BlockerEntry, BlockerErrorKind,
    CatalyzeCrateReport, CatalyzeSummary, CensoredLoopEntry, CheckFinding, CompiledKernelEntry,
    FindingSeverity, ProvenCertEntry, RegPressure, ZeroCheckReport, CATALYZE_SCHEMA_V1,
    CHECK_SCHEMA_V1,
};

#[derive(Clone, Debug)]
pub struct ProgramReport {
    pub abstract_report: AbstractReport,
    pub refine_report: Option<RefineReport>,
    pub verdict: ProofVerdict,
}

/// Autodidactic verification: Miri noalias, ASan shadow-epoch, dual-arch spill, E-Graph, and B&B.
pub fn verify_program(
    prog: &Program,
    profile: ArchProfile,
    cfg: RefineConfig,
) -> Result<ProgramReport, VerifyError> {
    let abstract_report = prog.verify_abstract(profile)?;
    match &abstract_report.status {
        ProofStatus::ProvenSafe => {
            let inv = format_box_invariant(&prog.param_domains, prog, &abstract_report.domains);
            Ok(ProgramReport {
                verdict: ProofVerdict::ProvenTotal {
                    boxes_discharged: 1,
                    learned_invariants: vec![inv],
                },
                abstract_report,
                refine_report: None,
            })
        }
        ProofStatus::DefiniteBug(err) => Err(err.clone()),
        ProofStatus::Uncertain(err) => {
            let refine = refine_and_fuzz(prog, cfg);
            match &refine.verdict {
                ProofVerdict::Counterexample { input, node, fault, .. } => {
                    Err(VerifyError::CounterexampleFound {
                        node: *node,
                        fault: *fault,
                        inputs: input.clone(),
                    })
                }
                ProofVerdict::ProvenTotal { .. } => Ok(ProgramReport {
                    verdict: refine.verdict.clone(),
                    abstract_report,
                    refine_report: Some(refine),
                }),
                ProofVerdict::Incomplete { .. } => Err(err.clone()),
            }
        }
    }
}

fn require_clean(report: LintReport) -> Result<LintReport, VerifyError> {
    if report.is_clean() {
        Ok(report)
    } else {
        Err(VerifyError::LintViolations { count: report.error_count() })
    }
}

pub fn verify_crate_dir(dir: &Path) -> Result<LintReport, VerifyError> {
    require_clean(scan_crate_dir(dir)?)
}

pub fn verify_rust_source(file: &str, src: &str) -> Result<LintReport, VerifyError> {
    require_clean(scan_rust_source(file, src))
}

/// Fail-closed kernel-strict Rust gate: promotes panic calls to hard errors and proves kernels.
pub fn verify_kernel_rust_source(
    file: &str,
    src: &str,
    profile: ArchProfile,
    cfg: RefineConfig,
) -> Result<(LintReport, RustProofReport), VerifyError> {
    let mut lint = scan_rust_source(file, src);
    promote_kernel_strict(&mut lint);
    let lint = require_clean(lint)?;
    let proofs = verify_rust_functions(file, src, profile, cfg);
    if let Some(first) = proofs.failed.first() {
        return Err(first.error.clone());
    }
    Ok((lint, proofs))
}

/// Fail-closed kernel-strict + totality gate: also rejects any skipped non-kernel functions.
pub fn verify_kernel_rust_source_total(
    file: &str,
    src: &str,
    profile: ArchProfile,
    cfg: RefineConfig,
) -> Result<(LintReport, RustProofReport), VerifyError> {
    let (lint, proofs) = verify_kernel_rust_source(file, src, profile, cfg)?;
    if !proofs.skipped_non_kernel_fns.is_empty() {
        return Err(VerifyError::LintViolations {
            count: proofs.skipped_non_kernel_fns.len(),
        });
    }
    Ok((lint, proofs))
}
