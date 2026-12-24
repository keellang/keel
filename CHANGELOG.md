# Changelog

All notable changes to Keel (Core language, self-hosted compiler, runtime, and bundled `std`) are documented in this file.

## [1.3.0] - 2026-12-24

Minor feature & performance release (`keel 1.3.0`, bundled `std 1.3.0`) delivering the **Wave 5 cross-target compiler & runtime optimizer (`INV-087`)** plus **Phase 1 & Phase 2 zero-seed-churn build, cache, test, and CI acceleration**, while preserving Native ABI v2, `KMI1`, `Wasm_abi v3`, `keel_gc_core.{h,c}`, `keel_rt.h`, and all **59 / 59 machine-checked Rocq/Iris/CompCert/VST proofs** (`Admitted = 0`).

### Performance & Optimizer (`INV-087`, PRs `#44`–`#50`)
- **Shared SSA IR Pipeline (PRs `#46`, `#49`, `#50`)**:
  - Added `/ Mut` local optimization (`compiler/ir/ir_opt_mut.keel`), safe dominator LICM (`compiler/ir/ir_licm.keel`), canonical induction-variable `wrapping_add` & immutable `InBoundsHint` analysis (`compiler/ir/ir_ranges.keel`), and unbounded inductive SMT validation (`compiler/ir/ir_smt_induct.keel`).
  - Added scoped closure/helper inlining + scalar cell promotion (`compiler/ir/ir_inline.keel`) with cross-target managed-backend regression guards (`1d2b1d5`), and `Tuple`/`Option`/`List` `get`/`pop` SROA (`compiler/ir/ir_sroa.keel`).
- **Native LLVM & Tier 1 Runtime (PR `#48`, `keel-obj-v15`, refreshed 3-OS seeds `11e422a`)**:
  - Added constant tables (`compiler/llvm/llvm_const_tbl.keel`), dense switch-to-select, preflight `/ Mut` `fastcc` (`compiler/llvm/llvm_fast_mut.keel`), immortal string constants, `push_int_str`, cold panic/deopt attributes, and `alwaysinline_ir_limit = 90`.
  - Added wait-token/node freelists, QPC/high-resolution timer paths, empty-nursery `par_map` guard, and scalar `par_map` workers across `runtime/native/{keel_ops,keel_sched,keel_reactor,keel_gc}.c`.
  - Benchmark geomean across all 11 workloads (`keellang/keel-benchmarks` Wave 5, `174/174 OK`, 0 parity mismatches): **Keel Native `1.212×` vs Wave 4** (`1.265×` `C Clang -O3`, `01_scalar_hash`: `23.32 → 7.79 ms`, `08_cpu_parallel_simd`: `0.57 → 0.31 ms`).
- **CLR, WASM & JVM Backends (PRs `#44`, `#45`, `#47`)**:
  - **CLR (`clr_w5_opt.keel`, `KeelClrRt.cs`)**: cross-call `FastListI64`, dominator BCE/overflow proofs, direct enum tag switch, and zero-`ContinueWith` async I/O (`1.036×` vs Wave 4, `1.306×` `.NET 11 JIT`).
  - **WASM (`wasm_w5_opt.keel`, `keel_wasm_host.mjs`)**: loop outlining, pure diamond select, UTF-8/String Layer B, and specialized array loops under strict `Wasm_abi v3` (`1.081×` vs Wave 4, `1.642×` `Node V8 JS`; `05_nbody_f64`: `87.90 → 35.84 ms`).
  - **JVM (`jvm_w5_opt.keel`, `KeelRt.java`)**: const table flattening, inline mux, hoisted primitive lists, `parMapI64`/`parMapF64`, and timer heap (`0.999×` vs Wave 4, `2.703×` `Java 25 HotSpot JIT`).

### Build, Cache, Test & CI Acceleration (PRs `#43`, `#51`, `#52`)
- **Phase 1 (`QW-1`..`QW-7`, PR `#43`)**: Fused single-body seed `verify()` with `CHECK_CRC64` and bidirectional `runtime_snapshot` drift checks, Stage 1 `-O0` bootstrap default, parallel 3-target XZ seed compression, batched Windows `keel test` launcher with `@$rsp` quoting, skipped redundant Windows `.ArchHost` `clang -dumpmachine`, suppressed discarded EUF SAT `(get-model)`, added `proofs.yml` `.vo` cache, enforced all 34 unique FV-4 diff fixtures, and enabled Linux `ld.lld` + 100% CI core cap.
- **Phase 2A (`ARCH-2` + `ARCH-5`, PR `#51`)**: Added deterministic LPT byte-balanced parallel sharded LLVM IR compilation inside `bootstrap/bootstrap.py` (`--no-shard` / `--shards N`) preserving monolithic `seed-*.ll.xz` and `stage2.ll == stage3.ll` fixed-point convergence, plus verified cross-workflow Linux Stage 2 artifact reuse (`scripts/fetch_ci_stage2.py`, `checkout_tree_sha` pinning, hardened ZIP extraction) and `check_runtime_snapshot_drift` for external `--keel` in `proofs/fv4/run_diff.py`.
- **Phase 2B (`ARCH-1` + `ARCH-3`, PR `#52`)**:
  - Upgraded `KSIG1` → `KSIG2` (`keel-ksig-v2`) serializing minimal `CapDecls` and full `CallGraph` so witness-call modules hit cache without double-typechecking.
  - Added single-copy `bc.put_obj` (`atomic_rename_keep_src`) and an early keyed `bin_ref` fast-path (`KEEL_BIN_REF_V1`, bypassed under `--verify-cache`), cutting warm `compiler/` rebuilds from `38.79s` to `3.61s` (`10.75×`) and cold builds from `272.76s` to `155.41s` (`1.75×`) on Windows 16T.
  - Added cached `.ksig` per-file tests and unified single-binary `keel test` (strictly separating unit vs integration graphs with automatic per-file fallback), cutting Linux 4-vCPU CI `test_self_hosted.py` wall time from `404.91s` to `213.23s` (`1.90×`).

## [1.2.1] - 2026-12-24

Patch release (`keel 1.2.1`, bundled `std 1.2.1`) preserving Native ABI v2, `KMI1`, `Wasm_abi v3`, `runtime/native/`, and all **59 / 59 machine-checked Rocq/Iris/CompCert/VST proofs** (`Admitted = 0`).

- **Performance & Optimizer (`INV-086`):** Cross-block impure closure devirtualization uses `try_devirt_closure`, `devirt_impure_func`, targeted fixpoint `dce_dead_closures`, `has_scoped_mut_alias`, and `compact_slots_if_sparse` in `compiler/ir/ir_opt.keel`, mechanically re-sealed by `ir_validate.validate_program`. It removes indirect dispatch and dead closure allocations across branch boundaries, including `io.with_file_lock`, across Native, WebAssembly, JVM, and CLR while retaining `DeferPush`/`DeferRun`, escaping closures, phi/loop-carried closures, `.TScopedMut` alias invariants, dense SSA slot bounds, and `MutexOp("with_lock")`.
- **Fixed (`INV-086`):** Added a fail-closed `.TFn`/`.TScopedFn` exact argument/return signature guard in `compiler/llvm/llvm_unbox.keel` (`peephole_func`, 2,266 <= 2,500 LOC per `INV-003`) to prevent `TNever`/erased `TVar` slot mismatches from rewriting to `CallDirect`; bumped the incremental `.obj` cache key to `keel-obj-v14`; added `.SImport` `use <-` tail-span and impure cross-block devirtualization/signature-guard regressions.

## [1.2.0] - 2026-12-23

Major compiler, runtime, performance, and single-responsibility ecosystem release (`keel 1.2.0`, bundled `std 1.2.0`), preserving all **59 / 59 machine-checked Rocq/Iris/CompCert/VST proofs** (`Admitted = 0`).

### Added
- **Cargo-style Tools & External Plugins (`INV-085`)**:
  - External subcommand dispatch: `keel <cmd> [args...]` resolves `keel-<cmd>[.exe]` across `${KEEL_HOME:-~/.keel}/bin`, the running `keel` executable directory, and `PATH`, using true descriptor/handle inheritance (`KEEL_HOST_INHERIT_STDIO=1`) so interactive servers (`keel lsp`) stream without capture-pipe deadlocks or size caps, injecting resolved `KEEL`, `KEEL_VERSION`, `KEEL_STD_DIR`, and `KEEL_RUNTIME_DIR`, and forwarding exact exit codes.
  - `keel --list` lists built-in subcommands and discovered `keel-*` plugins.
  - `keel install (--path DIR | --git URL [--tag|--branch|--rev|--version] [--subdir P]) [--bin NAME] [--force] [-j N]` (with source locking, `--subdir` containment checks, symlink target rejection, and atomic binary replacement), `keel install --list`, and `keel uninstall <name>`.
- **Parallel Compilation (`INV-085`)**:
  - Explicit `-j N` / `--jobs N` across `keel build`, `keel run`, `keel test`, `keel install`, and legacy flag mode.
  - Real cross-OS logical CPU detection in `default_jobs()` (`KEEL_JOBS`, uncapped Windows `NUMBER_OF_PROCESSORS` up to 64, macOS `sysctl -n hw.ncpu`, Linux `nproc` + `/proc/cpuinfo` fallback).
  - Parallel native test execution in `keel test -j N` with deterministic sorted output.
  - Deterministic topological **DAG-wave parallel frontend & IR lowering** (`compute_dag_waves` + bounded cache-populating workers passing resolved Git/override graphs) guaranteeing byte-identical LLVM IR (`-j 1 == -j 4`, `stage2.ll == stage3.ll`).
- **`use <-` Syntax Hardening**:
  - Parser rejects unparenthesized trailing blocks on the RHS of `use <-` with `E_PARSE`; desugaring adds recursive pipe-aware `.ETrailing` defense-in-depth (`E_DESUGAR`) and accurate `stmt_span` reporting for non-expression tails (`let`, local `fn`, `defer`, `import`, `use`, empty).
- **Native ABI v2, SIMD, Multi-Core Parallelism & Wave 1–4 4-Target Optimizations (`INV-059`–`INV-084`)**:
  - **Native ABI v2 (`ADR-0001`, `INV-066`)**: inline bump-pointer nursery allocation and unboxed primitive numeric arrays (`List[Int]`, `List[Float]`, `MutList[Int]`, `MutList[Float]`).
  - **Portable 128-bit SIMD (`INV-065`)**: `U8x16`, `I32x4`, `I64x2`, `F64x2` types with native LLVM vector lowering and differential parity.
  - **Disentangled Multi-Core Parallelism (`INV-060`)**: lock-free per-worker nurseries for `par.map` and `par.reduce`.
  - **Scoped Stack Arena & `Record.build` (`INV-062`)**: bump-pointer stack arena Phase 1a for `scoped` handles.
  - **IR & Codegen Optimization**: opt-in acyclic e-graph pass (`--opt-egraph`, `INV-059`), Z3-verified `--opt-hints` (`INV-061`), intraprocedural FIP reuse (`--opt-reuse`, `INV-063`), **Wave 1A–1C + Wave 2** (`INV-070`–`INV-076`), and **Wave 3 + Wave 4** 4-target optimizations (`INV-077`–`INV-084`):
    - **Native (`INV-080`, `INV-083`)**: transactional inline-nursery `fastcc`, direct synchronous `@keel_unbox_<id>` calls, inline `KeelRtHdr.ticks_needed`, loop-local `MutList` disjoint TBAA, 1-shot `fastcc` minor-GC retry, per-`KeelRt` old-gen slab pool, `256 KiB` stress nursery default, Windows IOCP skip-on-success + freelist, zero-staging file I/O, and `keel-obj-v13`.
    - **JVM (`INV-077`, `INV-081`)**: JDK 21 LTS (`major 65`) / Android 14 (`API 34`) baseline, `LoopKernel` hoist fix, owned local `MutList` unwrap, `I64x2`/`F64x2` SIMD scalarization, `ForkJoinPool` `par.map`/`par.reduce`, and non-blocking NIO `SocketChannel`/`Selector` (unlocking benchmark workloads `10`/`11`).
    - **.NET CLR (`INV-078`, `INV-082`)**: modern .NET 10/11 CoreCLR/RyuJIT Roslyn toolchain, `aggressiveinlining`/safe `ldc.r8`/`CTBL`/`localloc`, owned `FastListI64`, `Vector128` SIMD + `Parallel.For`, `RandomAccess` file I/O, and `ValueTask` async sockets (unlocking benchmark workloads `10`/`11`).
    - **WebAssembly (`INV-079`, `INV-084`)**: WebAssembly 1.0 `i64.rotl`/`i64.rotr`, explicit-stack `runSyncVM`, MVP SIMD scalarization, dominator CFG stackifier, flat `E|`/`C|`/`SB` Layer B with fail-closed `schema_types`, nested `WeakRef` compaction safety, pooled `ByteBuilder`, `worker_threads` `par.map`, and sandboxed `node:net` (unlocking benchmark workloads `10`/`11` under strict `Wasm_abi.version = 3`).
  - **Experimental Backends**: direct JVM classfile/JAR + Android ART D8 backend (`--emit-jvm` / `--run-jvm`, `INV-067`, `INV-081`) and .NET CLR CIL backend (`--emit-clr` / `--run-clr`, `INV-068`, `INV-082`).
- **Release Automation**:
  - Added `.github/workflows/release.yml` building zero-OCaml deterministic 3-OS release archives (`x86_64-unknown-linux-gnu`, `aarch64-apple-darwin`, `x86_64-pc-windows-msvc`) with symlink-safe staging, job-scoped permissions, validated tags, and unified `SHA256SUMS.txt` feeding `.github/workflows/release-sync.yml` (`keellang/homebrew-tap`, `keellang/scoop-bucket`, `keellang/keel-aur`).

### Changed (Single-Responsibility Core & Ecosystem Extraction)
- Extracted non-core tooling out of `keellang/keel` into dedicated public repositories (each released at `v1.0.0`, installable via `keel install --git ...` or Homebrew/Scoop/AUR, and invoked seamlessly as `keel fmt`, `keel lsp`, `keel lint`):
  - [`keellang/keel-fmt`](https://github.com/keellang/keel-fmt) — Official canonical Keel formatter (`keel fmt`)
  - [`keellang/keel-lsp`](https://github.com/keellang/keel-lsp) — Standalone Language Server (`keel lsp` / `keel-lsp`) with `inlayHint` and `textDocument/formatting`
  - [`keellang/keel-lint`](https://github.com/keellang/keel-lint) — Standalone linter (`keel lint --strict-sigs [--fix] [--json]`)
  - [`keellang/keel-playground`](https://github.com/keellang/keel-playground) — Self-hosted `wasm32-wasip1` Browser Playground (removing the 8 MiB `.wasm` binary from core git)
- Promoted shared signature-site analysis (`check.sig_sites`) into `keel_compiler` so `keel-lsp` and `keel-lint` share one authoritative source of truth.
- Relicensed the Keel ecosystem from MIT to the **MIT + NO CLAUDE License (MITNC-1.0, `LicenseRef-MITNC-1.0`)**.
- Fixed Windows `--run-native` stdin inheritance (`INV-064`) and executable-relative runtime directory precedence (`INV-069`).

## [1.0.0] - 2026-12-20

First stable public release of **Keel**, a GC-first, statically typed, immutable-by-default programming language built around five strictly orthogonal axes, a zero-OCaml self-hosted compiler targeting Native (LLVM) and WebAssembly, and 58 machine-checked Rocq/Iris/CompCert/VST proofs (`Admitted = 0`).

### Stable Contracts Locked at v1.0.0
- **5-Axis Orthogonal Core**:
  1. *Data & Scope*: Fixed-arity tuples, nominal immutable `record`/`enum`, restricted shared mutable `class` (`/ Mut`), and unified second-class `scoped` handles (`scoped mut T`, `scoped ByteSlice`, `scoped MutexGuard`, `scoped fn`) obeying the 3 Uniform Laws.
  2. *Capabilities*: Linear two-predicate chain `Data ⊂ Sendable ⊂ Any Type` (zero predicate creep).
  3. *Effects & Control*: Single effect row `/ {IO, Async, Mut, e}`, explicit `await`, `Result`/`Option`/`?`, LIFO `defer`, `panic`/`recover`, `use <-`, `|>`, `Bounce[T]` / `trampoline`.
  4. *Abstraction*: Package-internal inference with explicit `pub` contracts, contextual `opaque` nominal types (`[pub|internal] opaque record|class|enum`), generics `[T]`, nominal `interface` + explicit `witness` (`using:`), lexical `import extension`, and lexical `unsafe`.
  5. *Execution & Meta*: Bounded CTFE `const` (`10,000` steps / `64` frames) and single-lowering Semantic Verified SSA IR (`pub opaque enum Verified`).
- **Bundled Standard Library (`std` 1.0.0)**: `std.io`, `std.fs`, `std.cli`, `std.env`, `std.process`, `std.path`, `std.test`, `std.net`, and `std.http` (`kqueue`/`epoll`/Windows `IOCP`).
- **Formal Verification (`proofs/`)**: **59 / 59 audited top-level theorems** (`Admitted = 0`, `coqchk` + `Print Assumptions` clean) across `FV-1`, `FV-2`, `FV-3a`, `FV-3b`, `FV-4`, and `cabi_check`.
- **Self-Hosted Tooling & MIT License**: Zero-OCaml 3-stage deterministic bootstrap (`stage2.ll == stage3.ll`), Cargo-style CLI, DWARF 4 `-g`, `KEEL_RT_PROFILE`, and Z3-validated IR optimizer.
