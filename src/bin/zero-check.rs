#![forbid(unsafe_code)]
use std::{
    env,
    fmt::Write as _,
    io::{self, Write as _},
    path::PathBuf,
    process::ExitCode,
    time::Instant,
};
use zero_check::{
    analyze_crate_perf, audit_dep_graph, catalyze_crate_dir, dep_graph_exit_code,
    perf_lint::resolve_cpu_profiles, promote_kernel_strict, run_gauntlet, run_zero_cc_bench,
    run_zero_check_checked, scan_crate_dir_with_opts, verify_crate_functions_with_opts,
    verify_ntf1_file, ArchProfile, AutopoieticLedger, DepAuditOptions, DepStatus, LintOptions, PerfOptions,
    RefineConfig, RustFeOptions, Severity,
};
#[derive(Clone, Copy, PartialEq, Eq)]
enum OutputFmt {
    Text,
    Json,
    Markdown,
}
struct CliArgs {
    targets: Vec<PathBuf>,
    ntf1_files: Vec<PathBuf>,
    skip: Vec<String>,
    ledger_path: Option<PathBuf>,
    out_fmt: OutputFmt,
    format_flag: bool,
    catalyze_json: Option<PathBuf>,
    min_m_obs: Option<u32>,
    quiet: bool,
    prove_fns: bool,
    kernel_strict: bool,
    require_totality: bool,
    exclude_cfg_test: bool,
    audit_external: bool,
    no_callgraph: bool,
    emit_poc: bool,
    arch: ArchProfile,
    perf: bool,
    perf_strict: bool,
    perf_bench: bool,
    catalyze: bool,
    deps: bool,
    features: Vec<String>,
    cpu: String,
    cpu_spec: Option<PathBuf>,
}
const USAGE: &str = "usage: zero-check [--format json|text|markdown|md] [--emit-json] \
[--deps] [--features <f1,f2>] [--catalyze-json <file>] [--min-m-obs <0..=1000>] [--ledger <path>] \
[--no-ledger] [--ntf1 <file>] [--skip <file>] [--exclude-cfg-test] [--audit-external] \
[--no-callgraph] [--emit-poc] [--prove-fns] [--kernel-strict] [--require-totality] \
[--arch avx2|neon] [--perf] [--perf-strict] [--perf-bench] [--catalyze] [--cpu <profile|auto|all>] \
[--cpu-spec <path>] [--quiet] <target1> [target2 ...]";
fn main() -> ExitCode {
    let parse_args = || -> Result<CliArgs, String> {
        let mut a = CliArgs {
            targets: Vec::new(),
            ntf1_files: Vec::new(),
            skip: Vec::new(),
            ledger_path: Some(env::temp_dir().join("zero_check_ledger.json")),
            out_fmt: OutputFmt::Text,
            format_flag: false,
            catalyze_json: None,
            min_m_obs: None,
            quiet: false,
            prove_fns: false,
            kernel_strict: false,
            require_totality: false,
            exclude_cfg_test: false,
            audit_external: false,
            no_callgraph: false,
            emit_poc: false,
            arch: ArchProfile::X86_64Avx2,
            perf: false,
            perf_strict: false,
            perf_bench: false,
            catalyze: false,
            deps: false,
            features: Vec::new(),
            cpu: "auto".to_string(),
            cpu_spec: None,
        };
        let mut it = env::args().skip(1);
        let next_arg = |iter: &mut std::iter::Skip<env::Args>, msg: &str| -> Result<String, String> {
            iter.next().ok_or_else(|| msg.to_string())
        };
        while let Some(arg) = it.next() {
            match arg.as_str() {
                "--json" | "--ledger" => {
                    let p = next_arg(&mut it, &format!("{arg} requires a file path"))?;
                    a.ledger_path = Some(PathBuf::from(p));
                }
                "--format" => {
                    let v = next_arg(&mut it, "--format requires json, text, markdown, or md")?;
                    match v.as_str() {
                        "json" => a.out_fmt = OutputFmt::Json,
                        "text" => a.out_fmt = OutputFmt::Text,
                        "markdown" | "md" => a.out_fmt = OutputFmt::Markdown,
                        _ => return Err(format!("unknown format: {v} (expected json, text, markdown, or md)")),
                    }
                    a.format_flag = true;
                }
                "--catalyze-json" | "--catalyze-md" | "--catalyze-report" => {
                    let p = next_arg(&mut it, &format!("{arg} requires a file path"))?;
                    a.catalyze_json = Some(PathBuf::from(p));
                }
                "--min-m-obs" => {
                    let v = next_arg(&mut it, "--min-m-obs requires permille in 0..=1000")?;
                    let parsed = v
                        .parse::<u32>()
                        .map_err(|_| format!("invalid --min-m-obs value: {v}"))?;
                    if parsed > 1000 {
                        return Err(format!("--min-m-obs out of 0..=1000 range: {parsed}"));
                    }
                    a.min_m_obs = Some(parsed);
                }
                "--ntf1" => {
                    let p = next_arg(&mut it, &format!("{arg} requires a file path"))?;
                    a.ntf1_files.push(PathBuf::from(p));
                }
                "--skip" => a.skip.push(next_arg(&mut it, "--skip requires a filename")?),
                "--arch" => {
                    let v = next_arg(&mut it, "--arch requires avx2 or neon")?;
                    a.arch = match v.as_str() {
                        "avx2" => ArchProfile::X86_64Avx2,
                        "neon" => ArchProfile::Aarch64Neon,
                        _ => return Err(format!("unknown arch: {v} (expected avx2 or neon)")),
                    };
                }
                "--exclude-cfg-test" => a.exclude_cfg_test = true,
                "--audit-external" => {
                    a.audit_external = true;
                    a.exclude_cfg_test = true;
                    a.prove_fns = true;
                    a.kernel_strict = false;
                }
                "--no-callgraph" => a.no_callgraph = true,
                "--emit-poc" => {
                    a.emit_poc = true;
                    a.prove_fns = true;
                }
                "--prove-fns" => a.prove_fns = true,
                "--kernel-strict" => {
                    a.kernel_strict = true;
                    a.audit_external = false;
                    a.prove_fns = true;
                }
                "--require-totality" => {
                    a.require_totality = true;
                    a.prove_fns = true;
                }
                "--perf" => a.perf = true,
                "--perf-strict" => {
                    a.perf = true;
                    a.perf_strict = true;
                }
                "--perf-bench" => {
                    a.perf = true;
                    a.perf_bench = true;
                }
                "--catalyze" => a.catalyze = true,
                "--deps" => a.deps = true,
                "--features" => {
                    let raw = next_arg(&mut it, "--features requires comma-separated feature names")?;
                    for feat in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                        a.features.push(feat.to_string());
                    }
                }
                "--cpu" => a.cpu = next_arg(&mut it, "--cpu requires a profile name, auto, or all")?,
                "--cpu-spec" => {
                    let p = next_arg(&mut it, "--cpu-spec requires a file path")?;
                    a.cpu_spec = Some(PathBuf::from(p));
                }
                "--no-ledger" => a.ledger_path = None,
                "--emit-json" => a.out_fmt = OutputFmt::Json,
                "--quiet" | "-q" => a.quiet = true,
                "--help" | "-h" => return Err(USAGE.to_string()),
                other if other.starts_with('-') => return Err(format!("unknown flag: {other}")),
                path => {
                    let pb = PathBuf::from(path);
                    if pb.extension().and_then(|s| s.to_str()) == Some("ntf1") {
                        a.ntf1_files.push(pb);
                    } else {
                        a.targets.push(pb);
                    }
                }
            }
        }
        if a.targets.is_empty() && a.ntf1_files.is_empty() {
            return Err(USAGE.to_string());
        }
        Ok(a)
    };
    let args = match parse_args() {
        Ok(a) => a,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(2);
        }
    };
    let emit_stdout = |txt: &str, tag: &str| -> Result<bool, ExitCode> {
        if let Err(e) = io::stdout().lock().write_all(txt.as_bytes()) {
            if e.kind() == io::ErrorKind::BrokenPipe {
                return Ok(false);
            }
            eprintln!("[{tag}] stdout write failed: {e}");
            return Err(ExitCode::from(1));
        }
        Ok(true)
    };
    if args.deps {
        let mut exit_code = 0i32;
        for target in &args.targets {
            let opts = DepAuditOptions {
                features: args.features.clone(),
                cargo_home: None,
                cpu: args.cpu.clone(),
                cpu_spec: args.cpu_spec.clone(),
            };
            match audit_dep_graph(target, &opts) {
                Ok(rep) => {
                    if dep_graph_exit_code(&rep) != 0 {
                        exit_code = 1;
                    }
                    let out_txt = match args.out_fmt {
                        OutputFmt::Json => Some(rep.to_json()),
                        OutputFmt::Markdown => Some(rep.to_markdown()),
                        OutputFmt::Text if !args.quiet => {
                            let mut out = String::new();
                            let tampered = rep.rows.iter().filter(|r| r.status == DepStatus::Tampered).count();
                            let uncached = rep.rows.iter().filter(|r| r.status == DepStatus::Uncached).count();
                            let _ = writeln!(
                                out,
                                "[ZERO-CHECK-DEPS] root={} cpu={} crates={} findings={} tampered={} uncached={} \
                                 certs={} wall={:.3}ms",
                                rep.root, rep.cpu, rep.rows.len(), rep.findings.len(), tampered, uncached,
                                rep.proven_certs.len(), rep.elapsed_ms
                            );
                            for r in &rep.rows {
                                let _ = writeln!(
                                    out,
                                    "  [DEP] {}@{} origin={} sha256={} proven={} censored={} findings={} unsafe_oob={} \
                                     contracts_in={} contracts_out={} status={}",
                                    r.name, r.version, r.origin.as_str(), r.lock_sha256.as_str(), r.compiled_or_proven,
                                    r.censored, r.findings_count, r.unsafe_or_oob, r.contracts_in, r.contracts_out,
                                    r.status.as_str()
                                );
                            }
                            for f in rep.findings.iter().take(32) {
                                let _ = writeln!(
                                    out,
                                    "  [{}][{}] {}/{}:{} fn={} | {} | fix: {}",
                                    f.code, f.severity.as_str(), f.crate_name, f.file, f.line, f.fn_name, f.detail, f.fix_hint
                                );
                            }
                            Some(out)
                        }
                        OutputFmt::Text => None,
                    };
                    if let Some(txt) = out_txt {
                        match emit_stdout(&txt, "ZERO-CHECK-DEPS-ERR") {
                            Ok(true) => {}
                            Ok(false) => break,
                            Err(ec) => return ec,
                        }
                    }
                }
                Err(e) => {
                    eprintln!("[ZERO-CHECK-DEPS-ERR] {}: {e}", target.display());
                    return ExitCode::from(1);
                }
            }
        }
        return if exit_code == 0 { ExitCode::SUCCESS } else { ExitCode::from(1) };
    }
    let legacy_mode = !args.ntf1_files.is_empty()
        || args.audit_external
        || args.kernel_strict
        || args.require_totality
        || args.emit_poc
        || args.prove_fns
        || args.perf
        || args.catalyze;
    let force_tri = args.format_flag || args.catalyze_json.is_some() || args.min_m_obs.is_some();
    if !legacy_mode || force_tri {
        let mut exit_code = 0i32;
        for target in &args.targets {
            match run_zero_check_checked(
                target,
                args.catalyze_json.as_deref(),
                args.min_m_obs,
                &args.cpu,
                args.cpu_spec.as_deref(),
                &args.skip,
            ) {
                Ok((rep, code, safety_errs, files, loc)) => {
                    if code != 0 {
                        exit_code = 1;
                    }
                    let out_txt = match args.out_fmt {
                        OutputFmt::Json => Some(rep.to_json()),
                        OutputFmt::Markdown => Some(rep.to_markdown()),
                        OutputFmt::Text if !args.quiet => Some(rep.format_summary(safety_errs, files, loc)),
                        OutputFmt::Text => None,
                    };
                    if let Some(txt) = out_txt {
                        match emit_stdout(&txt, "ZERO-CHECK-ERR") {
                            Ok(true) => {}
                            Ok(false) => break,
                            Err(ec) => return ec,
                        }
                    }
                }
                Err(e) => {
                    eprintln!("[ZERO-CHECK-ERR] {}: {e}", target.display());
                    return ExitCode::from(1);
                }
            }
        }
        return if exit_code == 0 { ExitCode::SUCCESS } else { ExitCode::from(1) };
    }
    let t0 = Instant::now();
    let mut ledger = args
        .ledger_path
        .as_ref()
        .map_or_else(AutopoieticLedger::default, |p| AutopoieticLedger::load_or_new(p));
    let (mut crate_invariants, mut crate_rows) = (Vec::new(), Vec::new());
    let (mut fn_rows, mut ntf1_rows) = (Vec::new(), Vec::new());
    let (mut total_files, mut total_lines, mut total_errors, mut total_warnings) = (0, 0, 0, 0);
    let skip_tests = args.exclude_cfg_test || args.audit_external;
    let lint_opts = LintOptions { exclude_cfg_test: skip_tests, audit_external: args.audit_external };
    let fe_opts = RustFeOptions {
        skip_cfg_test: skip_tests,
        enforce_reg_budget: !args.audit_external,
        interprocedural_reachability: args.audit_external && !args.no_callgraph,
    };
    for dir in &args.targets {
        let mut rep = match scan_crate_dir_with_opts(dir, &args.skip, lint_opts) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("[ZERO-CHECK-ERR] {}: {e}", dir.display());
                return ExitCode::from(1);
            }
        };
        if args.kernel_strict && !args.audit_external {
            promote_kernel_strict(&mut rep);
        }
        let (errs, warns) = (rep.error_count(), rep.warning_count());
        total_files += rep.files_scanned;
        total_lines += rep.lines_scanned;
        total_errors += errs;
        total_warnings += warns;
        if errs == 0 {
            let zero_unsafe = !rep.findings.iter().any(|f| f.severity == Severity::Error);
            crate_invariants.push(format!(
                "crate:{} files={} loc={} errors=0 zero_unsafe={zero_unsafe}",
                dir.display(),
                rep.files_scanned,
                rep.lines_scanned
            ));
        }
        crate_rows.push((
            dir.display().to_string(),
            rep.files_scanned,
            rep.lines_scanned,
            errs,
            warns,
            rep.elapsed_us,
            rep.findings,
        ));
        if args.prove_fns {
            let cfg = RefineConfig::default();
            let reps = match verify_crate_functions_with_opts(dir, args.arch, cfg, &args.skip, fe_opts) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("[ZERO-CHECK-ERR] {}: {e}", dir.display());
                    return ExitCode::from(1);
                }
            };
            for r in reps {
                total_errors += r.failed.len();
                if args.require_totality {
                    total_errors += r.skipped_non_kernel_fns.len();
                }
                for (fn_name, _) in &r.proven {
                    crate_invariants.push(format!("fn:{}::{} proven({})", r.file, fn_name, args.arch.name()));
                }
                fn_rows.push(r);
            }
        }
    }
    for nf in &args.ntf1_files {
        match verify_ntf1_file(nf) {
            Ok(rep) => {
                crate_invariants.push(format!(
                    "ntf1:{} +t={} -t={} 0t={} |>={} faults={}",
                    nf.display(),
                    rep.forward_count,
                    rep.retro_count,
                    rep.airlock_count,
                    rep.pipe_count,
                    rep.faults_covered
                ));
                ntf1_rows.push((nf.display().to_string(), rep));
            }
            Err(e) => {
                total_errors += 1;
                eprintln!("[ZERO-CHECK-NTF1-ERR] {}: {e}", nf.display());
            }
        }
    }
    let mut perf_reports = Vec::new();
    let mut cat_reports = Vec::new();
    if args.perf || args.catalyze {
        let (cpu_profs, all_profs) = match resolve_cpu_profiles(&args.cpu, args.cpu_spec.as_deref()) {
            Ok(v) => v,
            Err(e) => {
                let tag = if args.perf { "PERF" } else { "CATALYZE" };
                eprintln!("[ZERO-CHECK-{tag}-ERR] {e}");
                return ExitCode::from(2);
            }
        };
        let popts = PerfOptions { exclude_cfg_test: true };
        for cpu_prof in &cpu_profs {
            for dir in &args.targets {
                if args.perf {
                    let mut prep = match analyze_crate_perf(dir, &args.skip, cpu_prof, &all_profs, popts) {
                        Ok(r) => r,
                        Err(e) => {
                            eprintln!("[ZERO-CHECK-PERF-ERR] {}: {e}", dir.display());
                            return ExitCode::from(1);
                        }
                    };
                    if args.perf_bench {
                        prep.bench_telemetry = run_zero_cc_bench(dir, cpu_prof, args.cpu_spec.as_deref());
                    }
                    if args.perf_strict {
                        total_errors += prep.high_count();
                    }
                    perf_reports.push((dir.display().to_string(), prep));
                }
                if args.catalyze {
                    let crep = match catalyze_crate_dir(dir, &args.skip, cpu_prof, popts) {
                        Ok(r) => r,
                        Err(e) => {
                            eprintln!("[ZERO-CHECK-CATALYZE-ERR] {}: {e}", dir.display());
                            return ExitCode::from(1);
                        }
                    };
                    cat_reports.push((dir.display().to_string(), crep));
                }
            }
        }
    }
    let gauntlet = run_gauntlet();
    let mut all_invariants = crate_invariants;
    all_invariants.extend(gauntlet.proven_invariants.clone());
    ledger.crates_verified = args.targets.len();
    ledger.files_scanned = total_files;
    ledger.lines_scanned = total_lines;
    ledger.lint_errors = total_errors;
    ledger.lint_warnings = total_warnings;
    ledger.gauntlet_passed = gauntlet.checks_passed;
    ledger.gauntlet_total = gauntlet.checks_total;
    ledger.absorb_invariants(all_invariants, gauntlet.learned_guards.clone());
    ledger.elapsed_us = t0.elapsed().as_micros() as u64;
    if let Some(ref lp) = args.ledger_path {
        if let Err(e) = ledger.save(lp) {
            eprintln!("[ZERO-CHECK-ERR] failed writing ledger: {e}");
            return ExitCode::from(1);
        }
    }
    ledger.elapsed_us = t0.elapsed().as_micros() as u64;
    let mut out_buf = String::new();
    if args.out_fmt == OutputFmt::Json {
        out_buf.push_str(&ledger.to_json());
    } else if !args.quiet {
        for (path, files, lines, errs, warns, us, findings) in &crate_rows {
            let _ = writeln!(out_buf, "[CRATE] {path}: {files} files, {lines} LOC, {errs} errors, {warns} warnings ({us} us)");
            for f in findings.iter().filter(|f| f.severity == Severity::Error) {
                eprintln!("  ERROR {}:{}:{} {:?}: {}", f.file, f.line, f.col, f.kind, f.snippet);
            }
        }
        for (path, rep) in &ntf1_rows {
            let _ = writeln!(
                out_buf,
                "[NTF1] {path}: +t={} -t={} 0t={} |>={} faults_covered={} idempotent={}",
                rep.forward_count,
                rep.retro_count,
                rep.airlock_count,
                rep.pipe_count,
                rep.faults_covered,
                rep.canonical_idempotent
            );
        }
        for r in &fn_rows {
            let show_skips = args.require_totality && !r.skipped_non_kernel_fns.is_empty();
            if !r.proven.is_empty() || !r.failed.is_empty() || !r.suppressed_guarded.is_empty() || show_skips {
                if r.suppressed_guarded.is_empty() {
                    let _ = writeln!(
                        out_buf,
                        "[RUST-FE] {}: proven={} failed={} skipped={}",
                        r.file,
                        r.proven.len(),
                        r.failed.len(),
                        r.skipped_non_kernel_fns.len()
                    );
                } else {
                    let _ = writeln!(
                        out_buf,
                        "[RUST-FE] {}: proven={} failed={} suppressed={} skipped={}",
                        r.file,
                        r.proven.len(),
                        r.failed.len(),
                        r.suppressed_guarded.len(),
                        r.skipped_non_kernel_fns.len()
                    );
                    for s in &r.suppressed_guarded {
                        let _ = writeln!(out_buf, "  FN-SUPPRESSED {}::{}: {}", r.file, s.fn_name, s.reason);
                    }
                }
            }
            for f in &r.failed {
                eprintln!("  FN-FAIL {}::{}: {}", r.file, f.fn_name, f.error);
                if let Some(tr) = &f.entrypoint_trace {
                    eprintln!("    ENTRY-TRACE: {}", tr.join(" -> "));
                }
                if args.emit_poc {
                    if let Some(poc) = &f.poc_test {
                        let _ = writeln!(out_buf, "{poc}");
                    }
                }
            }
            if show_skips {
                eprintln!("  FN-SKIP-FAIL {}: {:?}", r.file, r.skipped_non_kernel_fns);
            }
        }
        for fail in &gauntlet.failures {
            eprintln!("  GAUNTLET-FAIL: {fail}");
        }
        for (path, prep) in &perf_reports {
            let _ = write!(out_buf, "[PERF-TARGET] {path}\n{}", prep.format_report(10));
        }
        for (path, crep) in &cat_reports {
            let _ = write!(out_buf, "[PERF-CATALYZE-TARGET] {path}\n{}", crep.format_report(16));
        }
        let lp_str = args.ledger_path.as_ref().map_or_else(|| "none".to_string(), |p| p.display().to_string());
        let _ = writeln!(
            out_buf,
            "[ZERO-CHECK-V2] crates={} files={} loc={} errors={} warnings={} gauntlet={}/{} \
             invariants={} guards={} epoch={} wall={:.3} ms ({} us) ledger={}",
            ledger.crates_verified,
            ledger.files_scanned,
            ledger.lines_scanned,
            ledger.lint_errors,
            ledger.lint_warnings,
            ledger.gauntlet_passed,
            ledger.gauntlet_total,
            ledger.proven_invariants.len(),
            ledger.learned_guards.len(),
            ledger.epochs,
            (ledger.elapsed_us as f64) / 1000.0,
            ledger.elapsed_us,
            lp_str
        );
    } else if args.emit_poc {
        for r in &fn_rows {
            for f in &r.failed {
                if let Some(poc) = &f.poc_test {
                    let _ = writeln!(out_buf, "{poc}");
                }
            }
        }
    }
    if !out_buf.is_empty() {
        if let Err(e) = io::stdout().lock().write_all(out_buf.as_bytes()) {
            if e.kind() != io::ErrorKind::BrokenPipe {
                eprintln!("[ZERO-CHECK-ERR] stdout write failed: {e}");
                return ExitCode::from(1);
            }
        }
    }
    if total_errors == 0 && gauntlet.is_clean() { ExitCode::SUCCESS } else { ExitCode::from(1) }
}
