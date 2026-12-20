# Keel v0.7 Stage M3 Benchmarks (`B-2` || `FV-3a` + `FV-4`)

Observed apples-to-apples measurements on **Arch Linux WSL** (x86_64, `clang 23.1.7`, `lld 23.1.7`, `wasi-libc 1:0+703+1b72a152-1`, `wasmtime 51.0.1`, OCaml 5.5.2) compiling the full **79-module** self-hosted `compiler/` package on `feat/v07-m3-ir-llvm-fv3a-fv4`.

## 1. Stage 0 (OCaml) vs Self-Hosted Stage 2/3 (`compiler/`)

M3 Performance Budgets (per `docs/superpowers/specs/2026-12-15-v07-full-bootstrap-formal-verification-design.md` §5 M3):
- Wall time: **`<= 3.0x`** Stage 0 OCaml baseline
- Peak RSS (compiler process): **`<= 2.0x`** Stage 0 OCaml baseline

| Benchmark | Stage 0 OCaml | Stage 1 -> Stage 2 | Stage 2 -> Stage 3 | Ratio vs Stage 0 | Budget | Status |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `--emit-llvm --project compiler` (wall) | `4.46 s` | `12.71 s` | `12.95 s` | **`2.85x` / `2.90x`** | `<= 3.0x` | **PASS** (both Stage 2 & Stage 3 `< 3.0x`) |
| `--emit-llvm --project compiler` (peak RSS) | `284,932 KB` | `386,172 KB` | `385,704 KB` | **`1.36x` / `1.35x`** | `<= 2.0x` | **PASS** (`-184 MB` below 2x ceiling) |
| `--emit-native --project compiler` (`--no-cache`, wall) | `30.89 s` | `36.40 s` | `36.45 s` | **`1.18x` / `1.18x`** | `<= 3.0x` | **PASS** (`2.5x` faster than ceiling) |
| `--emit-native --project compiler` (compiler RSS / tree max RSS incl. `clang -O2`) | `243,876 KB` | `386.2 MB` compiler / `544,968 KB` tree (`clang -O2`) | `385.7 MB` compiler / `542,556 KB` tree (`clang -O2`) | `1.58x` compiler | `<= 2.0x` compiler | **PASS** (note: `/usr/bin/time %M` includes child `clang -O2` linking 48 MB IR + 14 C files in one invocation) |

### Optimization Progression (Self-Hosted `--emit-llvm --project compiler`)

| Stage | Wall Time | Peak RSS | Key Changes |
| --- | ---: | ---: | --- |
| Initial unoptimized B-2 (`55ba1a2`) | `30.06 s` | `532,480 KB` | Baseline self-hosted IR + Eval + LLVM |
| Pass 1: lazy BLAKE2b-256 digest + native `String` `<`/`<=` + 63-bit CFG bitsets | `17.40 s` | `553,148 KB` | Eliminated `6.5s` unused digest + `2.4s` byte-loop sort + `4.5s` CFG map copies |
| Pass 2: tuple `Annotations` keys + O(1) IR schema/const maps + streaming `Bytes.build` LLVM emit | `16.82 s` | `527,952 KB` | Eliminated `954 MB` `span_key`/`node_key` string churn + `150 MB` LLVM string list copies |
| Pass 3 (`6dbb1b6`): startup `const` lexer/parser tables + streaming module-by-module check->lower | `14.17 s` | `393,576 KB` | Eliminated `538 MB` lexer/parser allocations + dropped per-module `Catalog`/`Annotations`/`AST` after lowering |
| Pass 4: `types.subst_ty` empty-substitution fast path | **`12.71 s` / `12.95 s`** | **`385,704 KB`** | Skipped >1M identity type-tree traversals (`2.85x` / `2.90x <= 3.0x` wall, `1.35x <= 2.0x` RSS) |

## 2. Deterministic 3-Stage Bootstrap Fixed Point

- **Command**:
  - Stage 1 -> Stage 2 from `/tmp/m3-bench/dirA`: `stage1.bin --emit-llvm stage2.ll --project .../compiler`
  - Stage 2 -> Stage 3 from `/tmp/m3-bench/dirB`: `stage2.bin --emit-llvm stage3.ll --project .../compiler`
- **Byte size**: `48,158,705` bytes (`stage2.ll` == `stage3.ll`)
- **SHA-256**: `a211d696c15386cc7226d66f2ac3cab2cfbd391ee97517cb097318e607035782` (**byte-for-byte identical** across distinct working directories)

## 3. Early `wasm32-wasip1` Feasibility Probe

- **Toolchain**: `clang --target=wasm32-wasip1 --sysroot=/usr/share/wasi-sysroot` (`lld 23.1.7`, `wasi-libc`, `wasi-compiler-rt`) + `wasmtime 51.0.1`
- **Entrypoint**: `@__main_argc_argv(i32, ptr)` (parameterized in `compiler/llvm/llvm_abi.keel` `TargetConfig.Wasm32Wasi`)
- **Verified**:
  - `e2e_v03.keel` -> Stage 2 `--target wasm32-wasip1` -> `wasmtime` passes in normal mode, `KEEL_GC_STRESS=1`, and `-DKEEL_DEBUG_GC` `KEEL_GC_SHADOW_CHECK=1` (`value: "44"`, exact trace).
  - Full self-hosted `compiler/` -> Stage 2 `--target wasm32-wasip1` -> `wasmtime --dir=...` executes `--syntax-dump` with exact parity vs Stage 0 OCaml.
  - `runtime/native/keel_gc_core.{h,c}` required **zero edits** (`KeelObjHdr` 32-bit layout asserted via `_Static_assert` in `keel_rt_internal.h`).
