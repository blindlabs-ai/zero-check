---
name: zero-check
description: Deterministic, zero-dependency Rust static analyzer, abstract-interpretation safety prover (DBM + Extended-GCD CRT + shadow-epoch memory model), microarchitectural performance linter (--perf), and reproducible counterexample synthesizer (--emit-poc). Use when auditing Rust crates for UB/panics/overflows, proving kernel safety over all 2^64 inputs, diagnosing register spills or cache/loop bottlenecks, or auditing Cargo.lock dependency DAGs (--deps).
---

# zero-check: Deterministic Rust Static Analyzer & Safety Prover

`zero-check` parses unmodified Rust source files or full Cargo dependency DAGs into SSA IR and verifies memory safety, arithmetic totality, slice bounds, shift widths, aliasing (`noalias`), and hardware register budgets using interval, Difference-Bound Matrix (DBM), and Extended-GCD Chinese Remainder Theorem (CRT) abstract domains.

## 1. Core CLI Workflows

Always invoke Cargo with `env -u RUSTFLAGS` when building `zero-check`. Prefer `--format md` for structured diagnostics.

### A. Strict Kernel Verification (`--kernel-strict`)
```bash
# Prove every kernel function over all 2^64 inputs and enforce AVX2/NEON register ceilings
zero-check --no-ledger --prove-fns --kernel-strict --require-totality path/to/src

# Target AArch64 NEON register budget (28 GPR / 32 V) instead of default AVX2 (14 GPR / 16 YMM)
zero-check --no-ledger --prove-fns --kernel-strict --arch neon path/to/src
```
- Enforces zero `unsafe`, zero panics/unwraps, zero `.clamp(`, zero lint suppressions, 7-bit ASCII, and Sethi-Ullman register-spill bounds.

### B. External Crate Auditing & Reproducible Counterexample Synthesis (`--audit-external --emit-poc`)
```bash
# Audit an external safe-Rust crate (skips tests/ and #[cfg(test)]) and emit runnable #[test] PoCs
zero-check --no-ledger --audit-external --emit-poc path/to/crate/src
```
- Covers sync and `async fn` / `.await` / `.await?` functions (modeling suspension-point `&mut` havoc).
- Synthesizes copy-pasteable `#![forbid(unsafe_code)]` `#[test]` reproducers for every reachable fault (`FAULT_OOB`, `FAULT_OVERFLOW`, `FAULT_SHIFT`, `FAULT_DIV0`, `FAULT_PANIC`, `FAULT_UAF`, `FAULT_UNINIT`, `FAULT_DOUBLE_FREE`).
- **Triage rule:** Before reporting an external crate finding, verify public-entrypoint reachability (`R_pub intersect NegGuard_f != empty`) -- discard internal helpers guarded by private invariants.

### C. Crate-Wide Analysis & Zero-Blank-Cell Markdown Hinters (`--catalyze --format md`)
```bash
zero-check --catalyze path/to/crate/src --format md
```
- Outputs `M_obs_Permille`, `Lowering_Permille`, `Hot_Blockers`, and a 5-column table (`Function`, `File:Line`, `Broken_Line`, `Blocker`, `Fix_Hint`) pinpointing exact lines and required source rewrites.

### D. Microarchitectural Performance Linter (`--perf`)
```bash
zero-check --perf path/to/crate/src
```
- Inspects ASTs and CFGs against AMD Zen 1-5/EPYC and Intel Skylake..Granite Rapids profiles to flag cache-line striding (`PERF-01`/`PERF-02`), serial bit-loops (`PERF-04`), and loop-carried `while`-chain latency bottlenecks (`PERF-05`).

### E. Zero-Dependency Cargo Dependency DAG Audit (`--deps`)
```bash
zero-check --deps --format md path/to/crate
```
- Resolves `Cargo.toml` + `Cargo.lock` without invoking `cargo`, verifies `.crate` archive SHA-256 digests in pure Rust, and audits crates in Kahn topological bottom-up order.

## 2. How to Discharge Diagnostics Cleanly

- **`VerifyOOB` / `FAULT_OOB`:** Hoist slice-length checks (`if buf.len() >= k && off <= buf.len() - k`) or use `.chunks_exact(N)` / `.get(...)` so the relational DBM discharges `off + i < buf.len()` in `0` splits.
- **`DivByZero` / `FAULT_DIV0`:** Guard divisors explicitly (`d.max(1)` or `if d == 0 { return ...; }`) or tighten input intervals with `/// @domain d: 1..=65535`.
- **`ShiftOverflow`:** Mask dynamic shift counts (`sh & 63` for `u64`, `sh & 31` for `u32`, `sh & 127` for `u128`) or annotate wide integer operands explicitly.
- **`UninitAccess`:** Pair `Vec::reserve(k)` with bounded writes and `Vec::set_len(v.len() + n)` (`n <= k`), or prefer safe slice/array initialization.
- **`RegisterSpill`:** Reduce live-value pressure across loop bodies (`<= 14` GPR / `<= 16` YMM on AVX2) by hoisting invariants or splitting multi-stage pipelines.
- **Never suppress diagnostics:** Never add `#[allow(...)]`, `.clamp(...)` workarounds, or dead `_var` bindings; fix the underlying invariant so the proof succeeds.
