# zero-check

A zero-dependency, deterministic Rust static analyzer, abstract-interpretation safety prover, microarchitectural performance linter, and reproducible counterexample synthesizer (`20,765` LOC across `19` files in `src/`, `0` external crates, `#![forbid(unsafe_code)]`, `103/103` release tests across `13` test binaries).

## Design Principles

- **Mathematical Soundness & Completeness:** Verifies memory safety, integer overflow, shift-width validity, division-by-zero, slice bounds, and register-allocation pressure via formal abstract interpretation over interval, Difference-Bound Matrix (DBM), and Extended-GCD Chinese Remainder Theorem (CRT) domains.
- **Deterministic Execution:** Zero external crate dependencies, zero non-deterministic heuristics, single-pass linear-time lexical masking, reproducible witness synthesis, and byte-identical Markdown/JSON/text reports.
- **Mechanical Sympathy:** Enforces dual-architecture Sethi-Ullman register budgets (AVX2 `14` GPR / `16` YMM; AArch64 NEON `28` GPR / `32` V), cache-line locality, and loop-carried latency diagnostics across AMD Zen 1-5/EPYC and Intel Xeon microarchitectural profiles.

## Analysis Modes

- **Strict Kernel Mode (`--kernel-strict`):** Fail-closed static verifier enforcing zero `unsafe`, zero `.clamp(`, zero lint-suppression attributes, zero panics/unwraps, 7-bit ASCII, dual-architecture register-spill ceilings, and symbolic proofs over all $2^{64}$ inputs.
- **External Crate Audit Mode (`--audit-external --emit-poc`):** Rule-based static analyzer and intra-procedural semantic prover for general safe Rust (including `async fn` / `.await` / `.await?` suspension-point `&mut` havoc). Skips `tests/` and `#[cfg(test)]`/`#[cfg(kani)]` blocks while enforcing definite undefined-behavior rules (`ShiftOverflow`, `DivByZero`, `NegLitUsizeCast`, `UninitAccess`) and synthesizing compilable `#![forbid(unsafe_code)]` `#[test]` counterexamples for every reachable fault (`FAULT_OOB`, `FAULT_OVERFLOW`, `FAULT_SHIFT`, `FAULT_DIV0`, `FAULT_PANIC`, `FAULT_UAF`, `FAULT_UNINIT`, `FAULT_DOUBLE_FREE`).
- **Dependency DAG Audit Mode (`--deps`):** Pure-Rust `Cargo.toml` and `Cargo.lock` dependency-graph resolver with RFC 6234 SHA-256 `.crate` tarball verification, Kahn topological bottom-up auditing, and crate-scoped proof-certificate propagation.
- **Microarchitectural Performance Linter (`--perf`):** Static CFG and AST inspection flagging cache-line striding, serial bit-loops (`PERF-04`), and loop-carried `while`-chain latency bottlenecks (`PERF-05`).

## Module Architecture (`src/`, `20,765` LOC across `19` Files, `0` External Crates)

- `src/poll_mealy.rs` (`3,402` LOC) & `src/catalyze.rs` (`2,152` LOC): Finite-state `Future::poll` and crate-wide analysis drivers emitting zero-blank-cell Markdown/JSON/text reports (`--format md`).
- `src/rust_fe.rs` (`2,606` LOC) & `src/callgraph.rs` (`459` LOC): Zero-dependency recursive-descent Rust parser, SSA lowerer, and inter-procedural call-graph reachability analyzer supporting scalar types (`i8..i64`, `u8..u64`, `isize`, `usize`, `bool`), dynamic slices, fixed arrays, `Option<T>`/`Result<T, E>`, `async fn` / `.await?`, bounded loop unrolling, and `/// @domain` annotations.
- `src/abstract_eval.rs` (`2,548` LOC): Shadow-epoch memory prover (`AllocState` generation tracking for UAF, ABA, double-free, and uninitialized reads), relational DBM (`val(u) - val(v) <= c`) with incremental Floyd-Warshall closure, `i128` Extended-GCD CRT congruence intersection, strict `noalias` checking, and Sethi-Ullman register-budget verification.
- `src/perf_lint.rs` (`2,244` LOC): Microarchitectural static performance linter parameterized by AMD Zen 1-5/EPYC and Intel Skylake..Granite Rapids hardware tables.
- `src/dep_graph.rs` (`1,702` LOC): Zero-dependency `Cargo.toml` + `Cargo.lock` parser, pure-Rust RFC 6234 SHA-256 `.crate` archive verifier, Kahn topological sorter, and canonical crate-scoped proof-certificate filter.
- `src/lint_rs.rs` (`610` LOC): Single-pass lifetime-safe lexical masker and rule-based AST/token linter with enclosing-function `u128` shift-width inference, `.field`-scoped cross-file struct width lookup, balanced pre-shift `(expr as T)` cast parsing, and receiver-scoped `Vec::reserve(k)` + bounded write + `Vec::set_len(v.len() + n)` (`n <= k`) validation.
- `src/simd_fuzz.rs` (`518` LOC), `src/gauntlet.rs` (`329` LOC), `src/tri_oracle.rs` (`893` LOC), `src/bin/zero-check.rs` (`586` LOC): 8-lane concrete counterexample sampler, runnable `#[test]` PoC synthesizer, 11-check self-verification suite, and CLI driver.

## Verified Benchmarks & Mutual Closure Matrix (AMD Ryzen 9 3900X)

### 1. Path-Sensitive Branch / Call / Arena Suite vs `cargo +nightly miri test`

Evaluated on a 4-defect kernel module containing conditional use-after-free, conditional uninitialized read, overlapping `&mut`/`&` region aliasing, and inlined helper division-by-zero (`tests/blindcheck_test.rs`):

| Verifier | Exit Code (Defective Crate) | Wall Time | Coverage & Findings Across Input Space |
| :--- | :---: | :---: | :--- |
| `cargo +nightly miri test --offline` | `0` (Missed `4 / 4`) | `1,688.9 ms` | Single concrete trace per test; unexecuted branches unchecked |
| `zero-check --prove-fns --kernel-strict --require-totality` (Defective) | `1` (**Caught `4 / 4`**) | **`1.91 ms`** (`0.432 ms` core) | `ce=[221]` UAF, `ce=[255]` Uninit, `NoAliasViolation`, `ce=[4099]` Div0 |
| `zero-check --prove-fns --kernel-strict --require-totality` (Guarded) | `0` (**`ProvenSafe`**) | **`1.54 ms`** (`0.408 ms` core) | `proven=6 failed=0 skipped=0` across all branches, `match` arms, & calls |

### 2. Hardware Register-Spill & Cast-Wraparound Suite vs `rustc -D warnings`

| Tool | Exit Code | Wall Time | Faults Caught on Raw `.rs` Source |
| :--- | :---: | :---: | :--- |
| `rustc --crate-type lib -D warnings` | `0` (Missed `4 / 4`) | `~90 ms` | `0 / 4` |
| `zero-check --prove-fns --kernel-strict` (`avx2`) | `1` (**Caught `4 / 4`**) | **`0.389 ms`** | `ce=[777]` Div0, `ce=[255]` OOB, `ce=[-5]` negative `i64 as usize`, AVX2 spill `21/14` GPRs |
| `zero-check --prove-fns --kernel-strict --arch neon` | `1` (**Caught `3 / 3`; proved NEON**) | **`0.494 ms`** | Proves 20-live-value kernel fits AArch64 NEON (`21/28` GPR, `21/32` V) while flagging the 3 defects |

### 3. Mutual `2x2` Self-Verification Matrix (`zero-check <-> zero-cc`)

| Tool -> Target | Core / `M_obs` Permille | Lowering / Count Permille | Hot Blockers | Register Spills | Blank Markdown Cells |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `zero-check` -> `zero-check/src` | **`997`** | **`1000`** | `0` | `0` | `0` |
| `zero-check` -> `zero-cc/src` | **`994`** | **`1000`** | `0` | `0` | `0` |
| `zero-cc` -> `zero-check/src` | **`999`** | **`1000`** | `0` (`653` compiled) | `0` | `0` |
| `zero-cc` -> `zero-cc/src` | **`999`** | **`1000`** | `0` (`773` compiled) | `0` | `0` |

## CLI & Verification

```bash
# Build release CLI (never export RUSTFLAGS)
env -u RUSTFLAGS cargo build --release --offline

# Run full release verification suite (103/103 PASS across 13 test binaries)
env -u RUSTFLAGS cargo test --release --offline
env -u RUSTFLAGS cargo clippy --all-targets --offline -- -D warnings
ripwire --clones src && ripwire --lint --lint-ignore=naming src

# Strict self-verification with NTF1 contract
./target/release/zero-check --no-ledger --prove-fns --kernel-strict --ntf1 specs/zero_check.ntf1 src

# Audit an external crate or full Cargo.lock dependency DAG in Markdown
./target/release/zero-check --no-ledger --audit-external --emit-poc path/to/crate
./target/release/zero-check --deps --format md path/to/crate
```

## License

Licensed under the PolyForm Noncommercial License 1.0.0 ([LICENSE](LICENSE) and [NOTICE](NOTICE)). Commercial use requires a separate license from Blind Labs (https://blindlabs.ai).
Copyright 2026 Blind Labs (https://blindlabs.ai).

---

## Live Blind Labs Ecosystem

- **Blind Labs Platform:** [https://blindlabs.ai/](https://blindlabs.ai/) | [Drop-In Engine](https://blindlabs.ai/dropin/) | [Managed Hosting](https://blindlabs.ai/host/) | [Engineering Blog](https://blindlabs.ai/blog/)
- **BlindVPN (Powered by Zero-Dependency Rust):** [https://blindvpn.lol/](https://blindvpn.lol/) | [Guides & Benchmarks](https://blindvpn.lol/guides/) | [Linux VPN](https://blindvpn.lol/guides/linux-vpn/) | [Post-Quantum VPN](https://blindvpn.lol/guides/post-quantum-vpn/) | [WASM Lab](https://blindvpn.lol/lab)
