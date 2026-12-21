# Changelog

All notable changes to Keel (Core language, self-hosted compiler, runtime, and bundled `std`) are documented in this file.

## [Unreleased]

### Added
- LSP `textDocument/inlayHint`: inferred types for unannotated `let` bindings and return types (range-filtered, UTF-16/CRLF-safe, empty on parse/check failure).
- Opt-in `keel lint [--strict-sigs] [--fix] [--json]`: flags top-level/method `fn` without `-> T` with `file:line:col` diagnostics; `--fix` inserts only unambiguous inferred types, re-checks, and reverts on failure.
- `scripts/sync_package_manifests.py` and `.github/workflows/release-sync.yml` to sync Homebrew, Scoop and AUR manifests from `SHA256SUMS.txt` after each release.

## [1.0.0] - 2026-12-20

First stable public release of **Keel**, a GC-first, statically typed, immutable-by-default programming language built around five strictly orthogonal axes, a zero-OCaml self-hosted compiler targeting Native (LLVM) and WebAssembly, and 58 machine-checked Rocq/Iris/CompCert/VST proofs (`Admitted = 0`).

### Stable Contracts Locked at v1.0.0
- **5-Axis Orthogonal Core**:
  1. *Data & Scope*: Fixed-arity tuples, nominal immutable `record`/`enum`, restricted shared mutable `class` (`/ Mut`), and unified second-class `scoped` handles (`scoped mut T`, `scoped ByteSlice`, `scoped MutexGuard`, `scoped fn`) obeying the 3 Uniform Laws.
  2. *Capabilities*: Linear two-predicate chain `Data ⊂ Sendable ⊂ Any Type` (zero predicate creep).
  3. *Effects & Control*: Single effect row `/ {IO, Async, Mut, e}`, explicit `await`, `Result`/`Option`/`?`, LIFO `defer`, `panic`/`recover`, `use <-`, `|>`, `Bounce[T]` / `trampoline`.
  4. *Abstraction*: Package-internal inference with explicit `pub` contracts, contextual `opaque` nominal types (`[pub|internal] opaque record|class|enum`), generics `[T]`, nominal `interface` + explicit `witness` (`using:`), lexical `import extension`, and lexical `unsafe`.
  5. *Execution & Meta*: Bounded CTFE `const` (`10,000` steps / `64` frames) and single-lowering Semantic Verified SSA IR (`pub opaque enum Verified`).
- **Frozen Binary & Interop Contracts**:
  - `KEEL_NATIVE_ABI_VERSION 1` (`runtime/native/keel_rt.h`, `keel_cabi_v1` C11/C++17 shared & static library interop).
  - `KMI1` versioned binary IR module cache format and `KSIG1` two-tier frontend signature cache.
  - `Wasm_abi v3` WebAssembly 1.0 + typed ESM library export (`--emit-wasm-esm`).
  - Read-only out-of-core export contracts: `--dump-api-json` (`keel.api.v1`) and lossless `--dump-ir-json` (`keel.ir.v1`).
- **Bundled Standard Library (`std` 1.0.0)**:
  - `std.io`, `std.fs`, `std.cli`, `std.env`, `std.process`, `std.path`, `std.test`, `std.net`, and `std.http` (non-blocking OS reactor backed by `kqueue` on macOS, `epoll` on Linux, and native `IOCP` on Windows).
- **Formal Verification (`proofs/`)**:
  - **58 / 58 audited top-level theorems** (`Admitted = 0`, `coqchk` + `Print Assumptions` clean) across `FV-1` (5-Axis Core semantic type soundness & opacity erasure), `FV-2` (Iris CSL concurrency, `Mutex` poisoning, `Channel`, LIFO `async.scope` cancellation), `FV-3a` (abstract generational GC), `FV-3b` (deductive CompCert/VST C11 verification & refinement of all 9 functions in `runtime/native/keel_gc_core.c`), `FV-4` (SSA IR validator soundness + extracted oracle), and `cabi_check` (all 5 functions of strict-C11 `runtime/native/keel_cabi_check.c`).
- **Self-Hosted Tooling & Distribution**:
  - Zero-OCaml 3-stage deterministic bootstrap (`Stage 1 -> Stage 2 -> Stage 3`, byte-identical `stage2.ll == stage3.ll` across Windows x64, macOS arm64, and Linux x86_64).
  - Cargo-style CLI (`new`, `init`, `pkg`, `add`, `remove`, `lock`, `fetch`, `update`, `deps`, `override`, `cache gc`, `check`, `build`, `run`, `test`, `release-check`, `lsp`), DWARF 4 `-g` debug info, `KEEL_RT_PROFILE` profiler, and Z3-validated pure `/ {}` IR optimizer (`--opt`, `--verify-opt`).
  - Self-hosted `wasm32-wasip1` Browser Playground (`playground/`).
- **MIT License & Standalone Ecosystem Repositories**:
  - Added MIT `LICENSE` (`Copyright (c) 2026 Phil Lui <phillui37@gmail.com>`).
  - Core repository focuses strictly on the Keel language, compiler, runtime, formal proofs, Playground, and bundled `std`; companion projects live in dedicated public repositories:
    - [`keellang/keel-web`](https://github.com/keellang/keel-web) — Pure-Keel web framework & `web_api` example
    - [`keellang/keel-contract`](https://github.com/keellang/keel-contract) — Pure-Keel interface contract & Z3 `opaque` invariant verifier
    - [`keellang/keel-vscode`](https://github.com/keellang/keel-vscode) — VS Code / Cursor syntax highlighting & `keel lsp` extension
    - [`keellang/keel-benchmarks`](https://github.com/keellang/keel-benchmarks) — Cross-language 7-benchmark × 3-OS benchmark suite & report

### Summary of Pre-1.0 Milestones
- **v0.9 (P0–P3)**: Parallel Clang worker pool, lazy relocatable codegen, `KSIG1` early-cutoff summaries, `keel cache gc`, CTFE-gated `@keel_rt_tick` elision, inline scalar/Float64/div-rem/edge moves, `KeelFrame` slab pooling, bounded synchronous direct calls, Z3-verified closure devirtualization, guarded `fastcc` scalar companions, and callable function-field invocation (`INV-056`, `INV-057`).
- **v0.9a / v0.9b**: Full `FV-4` §2a closure, strict-C11 VST ingress perimeter `keel_cabi_check.{h,c}` (58/58 theorems), and additive `keel.api.v1` capability summaries + structured type ASTs (`INV-053`–`INV-055`).
- **v0.8 / v0.8b**: Security/network/runtime hardening (RFC 9110 HTTP parsing, IOCP teardown, bounded quotas, `O_NOFOLLOW` cache safety), Axis 4 contextual `opaque` nominal types, native `pub opaque enum Verified`, and `--dump-api-json` / `--dump-ir-json` (`INV-051`, `INV-052`).
- **v0.7 (M0–M6 & FV-3b)**: Complete compiler rewrite in Keel, zero-OCaml 3-stage deterministic bootstrap, self-hosted `wasm32-wasip1` Playground, OCaml-free test harness, and deductive VST C11 verification of `keel_gc_core.c` (`INV-037`–`INV-050`).
- **v0.6a / v0.6b / v0.6c**: Async OS reactor (`kqueue`/`epoll`/Windows `IOCP`), `std.net` & `std.http`, Z3 translation-validated pure `/ {}` IR optimizer, and expanded `/ IO` host builtins (`INV-034`–`INV-037`).
- **v0.5a / v0.5b / v0.5c**: DWARF 4 `-g`, GC-rooted panic traces, `KEEL_RT_PROFILE`, `keel_cabi_v1` C/C++/C#/Java/WASM ESM interop, macOS universal binaries, Cargo-style CLI, Git SSH/HTTPS deps, overrides, `keel test`, and `release-check` (`INV-029`–`INV-033`).
- **v0.4a–v0.4e**: Multi-file packages, `keel.toml`/`keel.lock`, workspace incremental LSP, bundled `std`, `pub import` re-exports, and `.kmi`/`.o` incremental caching (`INV-021`–`INV-028`).
- **Core v0.3 (Stages 0–6)**: 5-Axis Core language reset, single-lowering Verified IR, WASM 1.0 & Native LLVM backends, generational GC runtime, and first self-hosting fixed point (`INV-001`–`INV-020`).

### Deferred to Post-1.0 Roadmap
- ABI-evolving performance experiments (unboxed primitive arrays, inline bump-pointer stack arenas for `scoped` handles, multi-core disentangled parallelism) and additional backends (e.g., .NET CLR / JVM) are explicitly deferred beyond v1.0.0 to preserve `KEEL_NATIVE_ABI_VERSION 1` and all 58 formal proofs.
