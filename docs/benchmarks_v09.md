# Stage v0.9 — 133-Module Compiler Performance & Storage Benchmarks

Measured on Windows x86_64 (`pwsh` 7.7.1, Python 3.15.3, Scoop LLVM `clang`) compiling the self-hosted compiler project (`--emit-native --no-opt --project compiler`), superseding the 79-module M3 baseline. All runs used isolated `KEEL_HOME` and `--build-cache` directories with `KEEL_BUILD_STATS_FILE` instrumentation.

## Summary Results

| Milestone / Change | Cold (`--build-cache`) | Warm (100% Cache Hit) | `--no-cache` Cold | `clang_probes` (Warm / `--no-cache`) |
| --- | ---: | ---: | ---: | ---: |
| **Baseline** (`origin/main` at `ba9140865`) | `389.80s` | `334.12s` | *(not bypassed)* | `1 / —` |
| **P0a** (fast `clang`/`keel` stamps, fast `.obj` size check, single `runtime_headers_digest` re-check, `--no-cache` bypass) | `267.81s` | `188.37s` | `47.99s` | `1 / 0` |
| **P0b** (zero-alloc scalar `blake256.keel`, exact match to `hashlib.blake2b(digest_size=32)`) | `253.02s` | `197.69s` | `49.13s` | `1 / 0` |
| **P0c** (`keel-obj-v2` content key removing 98 MB `u.up_ll` hashing) | `136.28s` | `85.74s` | `48.54s` | `1 / 0` |
| **P1** (parallel `clang` worker pool, lazy `llvm_reloc`, `glue`/`bins` cache, `KSIG1` two-tier `Early_cutoff`, single-file runtime reuse, shared `lib`+`bin` `keel check`) | `148.25s` *(incl. `put_bin` 18 MB hash)* | `58.37s` (`0` `clang` calls, `134` `sig_hits`) | `36.42s` | `1 / 0` |
| **P2** (CTFE-reachability-gated `@keel_rt_tick` elision + typed `Int`/`Bool` scalar inline lowering; `stage2.ll` `102.49 MB -> 79.48 MB` (`-22.5%`), `keel.exe` `18.56 MB -> 14.29 MB` (`-23.0%`), 10 MiB `blake256` `16.90s -> 4.42s` (`3.83×`)) | **`74.09s`** | **`29.20s`** (`0` `clang` calls, `134` `sig_hits`) | **`38.09s`** | `1 / 0` |
| **Net change vs Baseline (through P2)** | **`-315.71s` (`5.26×` faster)** | **`-304.92s` (`11.44×` faster)** | **`10.23×` faster vs baseline cold** | — |

## Exact Stats Captures

- **P0c Cold (`--build-cache`)**: `kmi_hits=0, kmi_misses=134, obj_hits=0, obj_misses=132, prelude_hit=false, rt_hits=0, rt_misses=9, clang_invocations=143, clang_probes=1, verify_retries=0` (`12.46 MB` `kmi/`, `19.79 MB` `objects/`, `0.31 MB` `runtime/`).
- **P0c Warm (`--build-cache`)**: `kmi_hits=134, kmi_misses=0, obj_hits=132, obj_misses=0, prelude_hit=true, rt_hits=9, rt_misses=0, clang_invocations=1, clang_probes=1, verify_retries=0`.
- **P1 Cold (`--build-cache`)**: `kmi_hits=0, kmi_misses=135, obj_hits=0, obj_misses=133, prelude_hit=false, rt_hits=0, rt_misses=10, clang_invocations=146, clang_probes=1, verify_retries=0, sig_hits=0, sig_misses=135, glue_hit=false, bin_hit=false`.
- **P1 Warm (`--build-cache`)**: `kmi_hits=135, kmi_misses=0, obj_hits=133, obj_misses=0, prelude_hit=true, rt_hits=10, rt_misses=0, clang_invocations=0, clang_probes=1, verify_retries=0, sig_hits=134, sig_misses=1, glue_hit=true, bin_hit=true`.
- **P2 Cold (`--build-cache`)**: `kmi_hits=0, kmi_misses=135, obj_hits=0, obj_misses=133, prelude_hit=false, rt_hits=0, rt_misses=10, clang_invocations=146, clang_probes=1, verify_retries=0, sig_hits=0, sig_misses=135, glue_hit=false, bin_hit=false`.
- **P2 Warm (`--build-cache`)**: `kmi_hits=135, kmi_misses=0, obj_hits=133, obj_misses=0, prelude_hit=true, rt_hits=10, rt_misses=0, clang_invocations=0, clang_probes=1, verify_retries=0, sig_hits=134, sig_misses=1, glue_hit=true, bin_hit=true`.
- **P2 `--no-cache`**: `kmi_hits=0, kmi_misses=135, obj_hits=0, obj_misses=133, prelude_hit=false, rt_hits=0, rt_misses=10, clang_invocations=145, clang_probes=0, verify_retries=0, sig_hits=0, sig_misses=135, glue_hit=false, bin_hit=false`.

## Microbenchmark & Artifact Size Summary (P0b -> P2)

- **10 MiB `compiler/support/blake256.keel`** (exact bit-for-bit match to Python `hashlib.blake2b(digest_size=32)`: `61615b3b27e9bda1ee57067bd640fe93bf3a575262cfb7f0765051c9ba934c14`): `16.90s` (`0.62 MB/s`) -> **`4.42s` (`2.37 MB/s`, `3.83×` faster)** with zero C runtime / ABI changes.
- **Self-hosted 133-module compiler LLVM IR (`stage2.ll`)**: `102,489,621 bytes` -> **`79,481,503 bytes` (`-23.01 MB`, `-22.5%`)**.
- **Self-hosted compiler binary (`keel.exe`)**: `18,561,024 bytes` -> **`14,289,920 bytes` (`-4.27 MB`, `-23.0%`)**.

## Remaining Bottleneck Identified (Informs P1/P2)

- Microbenchmarking `compiler/support/blake256.keel` on a `10 MiB` buffer measured `16.90s` (**`0.62 MB/s`**, matching Python `hashlib.blake2b(digest_size=32)` bit-for-bit: `51820e66dbeaeb741d5882b11a8993febed20b4c8b484f0132f17a90c1464f1a`).
- On `P0c` **Warm** (`85.74s`), the remaining **`~37.2s`** overhead above `--no-cache` (`48.54s`) is dominated by mandatory `.kmi` integrity checksum verification (`12.46 MB` in `ir_codec.decode`, `~20s` at `0.62 MB/s`) plus `module_kmi_key` / `runtime_headers_digest` / runtime `.c` hashing.
- On `P0c` **Cold** (`136.28s`), `bc.put_obj` hashes `19.79 MB` of `.obj` files (`~32s` at `0.62 MB/s`) so subsequent `--verify-cache` runs retain full BLAKE2b-256 verification.
- Preserving `.kmi` checksum integrity (`INV-027`) keeps those checks intact until native-C hashing or P2 (`@keel_rt_tick` elision / scalar inline lowering) eliminates the `0.62 MB/s` pure-Keel ceiling.

## Zero-ABI-Churn Scope Notes

- No changes were made to `runtime/native/`, `KEEL_NATIVE_ABI_VERSION 1`, `KMI1`, `Wasm_abi.version = 3`, `bootstrap/seeds/`, or `proofs/`.
- `keel cache gc [--max-mb N] [--dry-run] [--include-git] [--build-cache PATH]` removes `build/v1/tmp/` leftovers and enforces deterministic largest-first size caps without OS `mtime` (true `mtime` LRU/TTL awaits a future `runtime/native` host-op addition).
- `bootstrap/bootstrap.py` now checks `runtime_snapshot` drift against `runtime/native/keel_*.[ch]` with CRLF-to-LF normalization.

## Stage v0.9 P3 — Runtime & Codegen Execution Benchmarks (`INV-057`)

Measured on Windows x86_64 (`keel build --release --opt --verify-opt --no-cache`, identical benchmark source before and after P3, 100% 64-bit checksum parity, zero changes to `KEEL_NATIVE_ABI_VERSION 1`, `keel_rt.h`, `keel_gc_core.{h,c}`, `keel_cabi_check.{h,c}`, `KMI1`, `Wasm_abi.version = 3`, or `proofs/`):

| Workload | P2 Baseline (Median) | P3 Hardened (Median) | Speedup | Key P3 Drivers |
| --- | ---: | ---: | ---: | --- |
| `01_scalar_hash` (BLAKE2b-256) | `3738.49 ms` | **`782.82 ms`** | **`4.78×`** | Guarded `fastcc` unboxed scalar companions (`rotr64`, `pick_word`) + inline edges + frame pool + `2 MiB` nursery |
| `02_gc_trees_barriers` (Binary Trees + Barriers) | `1572.15 ms` | **`435.95 ms`** | **`3.61×`** | 6-bucket `KeelFrame` slab pool + bounded synchronous direct calls + `2 MiB`/`16 MiB` GC thresholds |
| `03_json_ast_utf8` (Parser + AST + UTF-8) | `152.84 ms` | **`102.73 ms`** | **`1.49×`** | Frame pool + synchronous direct calls + hoisted `byte_at`/`len` dispatch + inline edges |
| `04_async_concurrency` (Channels + Cancellation) | `8.85 ms` | **`8.07 ms`** | **`1.10×`** | Frame pool + self-cancel-safe bounded sync calls (`sync_call_depth < 32`, `< 192 KiB` C stack budget) |
