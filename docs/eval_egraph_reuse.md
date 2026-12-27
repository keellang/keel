# Evaluation of `--opt-egraph` (`INV-059`) and `--opt-reuse` (`INV-063`) on `3f4b244`

## Verdict

**Keep both `--opt-egraph` and `--opt-reuse` opt-in.** Neither flag provides a measurable net benefit on the sampled `keel-benchmarks` workloads, and evaluation on `main` (`3f4b244`) uncovered three concrete correctness / stability bugs (all reproduced and fixed in this branch):

1. **`--opt-egraph` exposed an LLVM `bbc` loop-cache miscompilation** in `compiler/llvm/llvm_emit_unbox.keel` (`01_scalar_hash`: wrong checksum `68820114caee217b` vs `5a608c385b7ae798` at both `-O0` and `-O2`, buffer truncated to ~875 KiB instead of 1 MiB).
2. **`--opt-reuse` had a `FreshJoin` `origin_slots` soundness bug** in `compiler/llvm/llvm_reuse.keel` (`certify_post_reuse` omitted transitive `origin_slots[src]`, causing `0xC0000005` / exit `3221225477` on iteration 1 when an outer-loop record flowed through an `if/else` join inside a loop).
3. **`--opt-reuse` crashed during compiler self-emit** (`keel --emit-llvm --project compiler --opt-reuse` failed after 68.8s with `E_PANIC: stack overflow` because recursive `dfs_rpo` + `.for_each` consumed two frames per CFG depth).

## Wiring Audit

- **`--opt-egraph` (`INV-059`)**: Implemented in `compiler/ir/ir_aegraph.keel` and called inside the `optimize_func` round loop in `compiler/ir/ir_opt.keel` (up to `max_rounds = 4`, plus post-inline/SROA rounds). Wired in `compiler/cli/cli_legacy.keel` and `compiler/build/incremental_build.keel`, **not** wired in `compiler/cli/cli_main.keel` (`cmd_build`, `cmd_run`, `cmd_test`); `incremental_build.keel` hardcodes `opt_egraph = false` in `test_batch_key` and `build_cached_test_graph`.
- **`--opt-reuse` (`INV-063`)**: Implemented in `compiler/llvm/llvm_reuse.keel` and invoked from `compiler/llvm/llvm_emit.keel` and `compiler/llvm/llvm_reloc.keel`. Wired in both `cli_legacy.keel` and `cli_main.keel`. Note one asymmetry: `llvm_emit.keel:1370` couples `opt_fdisp = opt_reuse && !has_dbg`, whereas `llvm_reloc.keel:242` already enables `opt_fdisp` for all `!debug` project builds (`p.lsp_tbaa`).

## Pre-Fix Empirical Measurements on `3f4b244` (Windows amd64, `-j 2`)

Benchmark names note: `04_graph_bfs` and `08_adt_eval` do not exist in `d:\projects\keel-benchmarks\keel` (actual directories are `04_async_concurrency` and `08_cpu_parallel_simd`). Sampled 11 workloads with `--emit-native --release --opt --no-cache -j 2` (2 clean compiles, 2 process runs per config, plus separate `KEEL_RT_GC_STATS=1` run):

| Workload | `base` compile / run / allocs | `egraph` compile / run / allocs | `reuse` compile / run / allocs | `both` compile / run / allocs | Checksum |
|---|---:|---:|---:|---:|---|
| `01_scalar_hash` | 2742ms / 10.038ms / 150 | 2855ms / 8.845ms / 150 | 2688ms / 9.887ms / 150 | 2695ms / 9.246ms / 150 | `egraph`/`both` **MISMATCH** |
| `02_gc_trees_barriers` | 1888ms / 53.932ms / 15,510,286 | 1891ms / 50.754ms / 15,510,286 | 1982ms / 48.343ms / 15,510,286 | 1892ms / 51.835ms / 15,510,286 | OK |
| `03_json_ast_utf8` | 2307ms / 18.129ms / 974,580 | 2478ms / 18.398ms / 974,580 | 2429ms / 19.720ms / 974,580 | 2348ms / 19.107ms / 974,580 | OK |
| `04_async_concurrency` | 2085ms / 3.039ms / 90,602 | 1969ms / 3.702ms / 90,602 | 1920ms / 2.438ms / 90,602 | 1952ms / 3.661ms / 90,602 | OK |
| `05_nbody_f64` | 1907ms / 33.381ms / 160 | 1942ms / 33.440ms / 160 | 1881ms / 33.568ms / 160 | 1971ms / 33.583ms / 160 | OK |
| `06_fannkuch_redux` | 1848ms / 12.894ms / 187 | 2021ms / 12.316ms / 187 | 1836ms / 13.551ms / 187 | 1885ms / 13.115ms / 187 | OK |
| `07_ds_dijkstra_sort` | 2304ms / 6.997ms / 735 | 2273ms / 6.934ms / 735 | 2207ms / 6.946ms / 735 | 2637ms / 6.873ms / 735 | OK |
| `12_gc_lifecycle` | 2399ms / 46.768ms / 531,280 | 2424ms / 43.982ms / 531,280 | 2267ms / 49.624ms / 531,280 | 2749ms / 46.144ms / 531,280 | OK |
| `13_table_churn` | 2267ms / 3.109ms / 88,810 | 2177ms / 3.153ms / 88,810 | 2339ms / 2.778ms / 88,810 | 2333ms / 3.089ms / 88,810 | OK |
| `15_loop_matrix` | 2303ms / 1.421ms / 230 | 2196ms / 0.832ms / 230 | 2112ms / 1.160ms / 230 | 2133ms / 1.270ms / 230 | OK |
| `17_dispatch_cleanup` | 2105ms / 1.025ms / 801 | 2024ms / 1.086ms / 801 | 2015ms / 0.850ms / 801 | 2343ms / 0.931ms / 801 | OK |

### Key Observations

- **0 `young_allocs` reduction** and **0 `keel.fip_reuse.{copy,variant}` sites** across all 11 sampled benchmarks (`--emit-llvm --opt` verified `c=0, v=0` for every workload). These workloads build trees/JSON/graphs via recursion, `MutList`/`MutMap`, or `class` field mutation rather than intraprocedural `Record.copy(...)` chains or `Enum` tag-transition rebuilds.
- **Compiler `--emit-llvm` (unoptimized IR, default bootstrap mode)**:
  - Pre-fix `base`: `85.1s`, `481,467,069 B` (`470,182 KiB`).
  - Pre-fix `--opt-reuse`: failed at `68.8s` with `E_PANIC: stack overflow` (`llvm_reuse.dfs_rpo` -> `add_unique_int` -> `ir_rules.append`).
  - Post-fix `base`: `86.7s`, `470,422 KiB`.
  - Post-fix `--opt-reuse`: `90.2s` (**+3.5s / +4.0%**), `470,457 KiB`, **0** `ReuseCopy` sites and **7** `ReuseVariant` sites (`Option.{None,Some}`, `Result.{Ok,Err}`) across the entire compiler.
- **Compiler `--emit-llvm --opt`**: pre-existing `E_PANIC: stack overflow` in `ir/ir_opt_mut.keel:843` (`dfs`, ~65s) affects `base`, `egraph`, `reuse`, and `both` equally, so `--opt-egraph` compile time on `compiler/` itself could not be measured directly.
- **Differential corpus (12 positive cases)**: `base`, `egraph`, `reuse`, and `both` all passed `12/12` normal and `12/12` under `KEEL_GC_STRESS=1` (with `KEEL_GC_NURSERY_BYTES=65536`).
- **Pre-fix `01_scalar_hash` root cause**: `--run-eval` agreed between `base` and `egraph` (`BUFSUM=2acd6a3849e62a60`, `H0=d81ec5bc6e3db1c7`) and `--verify-opt` exited `0`, confirming `ir_aegraph` preserved IR semantics. However, `ir_aegraph` deduplicated `literal 8()` between the second `push_byte` and `i = i + 8` inside `make_buffer`; `try_emit_push_byte_batch` saw that literal escape after `last_end` and aborted batching at byte 0. Fallback `emit_unbox_instr` updated heap `bb->used` without calling `emit_bbc_reload`, so bytes 1..7 batched with stale `%bbc.u = 0`, overwriting bytes 0..6 (`old_live_bytes` dropped from `1,057,888 B` to `926,832 B`, i.e., ~7/8 of 1 MiB) and losing 8-byte `store i64` fusion.

## Minimal Bugfixes Implemented

1. **`compiler/llvm/llvm_emit_unbox.keel`**: After `emit_unbox_instr` handles an unbatched `BuilderOp("push_byte")` targeting `info.bslot` inside a `bbc` loop, call `emit_bbc_reload(e, info.hdr, info.bslot)` so `%bbc.{bf,c,u,up}` stay consistent on both fast and slow/realloc paths.
2. **`compiler/llvm/llvm_reuse.keel`**:
   - Convert `dfs_rpo` to an explicit iterative stack (preserving postorder), eliminating stack overflow on large compiler CFGs.
   - Extend `certify_post_reuse(src, blk)` to check `live_out[blk]` and `CFG \ {def_block[orig]}` reachability for every transitive `orig` in `origin_slots[src]`, preventing reuse/clearing of outer-loop allocations passed through `if/else` `FreshJoin` blocks.
3. **Regression tests**:
   - `tests/self_hosted/src/aegraph_test.keel`: `test_aegraph_bbc_unbatched_push_byte_parity`
   - `tests/self_hosted/src/fip_reuse_test.keel`: `test_reuse_rejects_outer_loop_join_origin`

## Post-Fix Verification (`keel_stage1.exe`, `-j 2`)

- `scripts/lint_guards.py`: `1061 checks, 0 errors, 8 advisory warnings`
- Bootstrap fixed point across distinct CWDs (`cwd_a` vs `cwd b`): `stage1.ll == stage2.ll == b316651c87363338` (`470,422 KiB`)
- `compiler --emit-llvm --opt-reuse`: OK (`90.2s`, `470,457 KiB`, `0` copy + `7` variant reuse sites)
- `01_scalar_hash` (`--release --opt --no-cache -j 2`): all 4 configs produce `CHECKSUM=5a608c385b7ae798` (`base=10.506ms`, `egraph=9.898ms`, `reuse=7.700ms`, `both=10.501ms`)
- `repro_reuse_loop2.keel` (`--opt-reuse`): `rc=0`, `VAL=41` (normal and `KEEL_GC_STRESS=1`)
- `tests/differential/export_corpus.py --verify --jobs 2`: `32/32` passed, `0` failed
- `tests/self_hosted` (default, `-j 2`): `179 passed; 0 failed; 0 filtered out` (`220.4s` warm cache)
- `tests/self_hosted` (`--opt-reuse`, `-j 2`): `179 passed; 0 failed; 0 filtered out` (`438.0s` cold cache)

## Follow-Up Fixes Implemented & Measured (This Branch)

1. **`try_emit_push_byte_batch` rematerializable `.Lit(_)` escapes** (`compiler/llvm/llvm_emit_unbox.keel`): allow `.Lit(_)` definitions inside `[start, last_end)` to escape `last_end`, materializing them via `emit_unbox_lit` before the batch branch so both fast and slow paths initialize `%slots` and unboxed registers/allocas.
   - Restores `; keel.push_byte_batch count=8` (`pbb_count8=1, pbb_count7=0`) in `01_scalar_hash` under `--opt-egraph`, with all 4 configs matching `CHECKSUM=5a608c385b7ae798` (`base=9.463ms`, `egraph=7.426ms`, `reuse=8.956ms`, `both=9.827ms`).
   - Added `; keel.push_byte_batch count=8` assertion in `tests/self_hosted/src/aegraph_test.keel`.
2. **Iterative CFG/dominator walks across `compiler/ir/`** — eliminates 512-frame `E_PANIC: stack overflow` during `--emit-llvm --opt --project compiler` and `keel test --opt-egraph --project tests/self_hosted`:
   - `compiler/ir/ir_opt_mut.keel` (`dfs`, `reach`, `visit_dom_mut`)
   - `compiler/ir/ir_licm.keel` (`dfs`, `reach`)
   - `compiler/ir/ir_ranges.keel` (`dfs`)
   - `compiler/ir/ir_opt.keel` (`dfs`, `reach`, `visit_dom`)
   - `compiler/ir/ir_aegraph.keel` (`visit`)
   - `compiler/ir/ir_sroa.keel` (`dfs_reach`, `dfs_post`)
   - `compiler/ir/ir_inline.keel` (`dfs_post`)
3. **`llvm_reuse.analyze_func` fast-exit** (`compiler/llvm/llvm_reuse.keel`): pre-scan for `.Copy` / `.Variant` before building CFG/handler/dominator/escape/liveness structures (preserving `st_funcs_analyzed = 1`).
   - Cut unoptimized `compiler --emit-llvm --opt-reuse` overhead from **`+3.5s` (`+4.0%`, `86.7s -> 90.2s`)** down to **`+0.4s` (`+0.5%`, `78.5s -> 78.9s`)**.
4. **CLI & `opt_fdisp` wiring**:
   - `compiler/llvm/llvm_emit.keel`: keep `opt_fdisp = opt_reuse && !has_dbg` (decoupling broke archived-seed `bootstrap-linux-x64` convergence `stage2.ll != stage3.ll`, which commits `6f0797a`/`f661487` intentionally guard against; documented inline).
   - Wired `--opt-egraph` into `cli_main.keel` (`cmd_build`, `cmd_run`, `cmd_test`), `cli_test.keel`, and `incremental_build.keel` (`test_batch_key_with_egraph`, `build_cached_test_graph_with_egraph`; `2459/2500 LOC`).

### Post-Follow-Up Measurements & Verification (`-j 2`)

- `python scripts/lint_guards.py`: `1061 checks, 0 errors, 8 advisory warnings`
- Fixed point across distinct CWDs (`cwd_a` vs `cwd b`): `stage1.ll == stage2.ll == a463ab657d53f41f` (`471,650 KiB`, pre-`opt_fdisp` revert; final commit verified by archived-seed `bootstrap-linux-x64` CI)
- `compiler --emit-llvm` (optimized IR, first full completion on `compiler/`):
  - `--opt`: `125.4s`, `513,156 KiB` (`sha16=9521aeb5c16d5201`)
  - `--opt --opt-egraph`: `133.9s` (**`+8.5s` / `+6.8%`**), `511,587 KiB` (**`-1,569 KiB` / `-0.31%`**)
  - `--opt --opt-reuse`: `134.1s` (**`+8.7s` / `+6.9%`**), `513,121 KiB` (`-35 KiB`), **`4` copy + `464` variant** reuse sites (vs `0` copy + `7` variant unoptimized)
- `keel run --release --opt-egraph --no-cache -j 2 --project 01_scalar_hash`: `rc=0`, `CHECKSUM=5a608c385b7ae798`
- `tests/differential/export_corpus.py --verify --jobs 2`: `32/32` passed, `0` failed
- `tests/self_hosted` (`-j 2`):
  - default: `179 passed; 0 failed; 0 filtered out` (`361.3s`)
  - `--opt-egraph`: `179 passed; 0 failed; 0 filtered out` (`380.5s`)
  - `--opt-reuse`: `179 passed; 0 failed; 0 filtered out` (`384.9s`)

### Remaining Notes Before Considering Default-On

- Keep both flags opt-in: all 11 sampled `keel-benchmarks` workloads still show `0` `young_allocs` reduction / `0` FIP reuse sites, though optimized compiler IR itself unlocks `4` copy + `464` variant sites (`--opt-reuse`) and `-1,569 KiB` IR (`--opt-egraph`).
- Next step if pursuing default-on: benchmark an optimized self-hosted compiler binary built with `--opt-reuse` and/or `--opt-egraph` (end-to-end compile throughput & GC stats), and consider running `ir_aegraph` only once per function to cut its `+6.8%` compile-time tax.
