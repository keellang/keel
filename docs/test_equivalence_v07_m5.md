# Stage v0.7 M5 / Pre-M6 — OCaml-Free Test & Guardrail Equivalence Matrix

This document records the coverage mapping from the legacy Dune/OCaml test suites (`test/dune` + `test/lsp/dune`), native C runtime tests (`runtime/native/test_*.c`), and Rocq FV-4 oracle to the OCaml-free self-hosted verification harness (`tests/self_hosted/` + `tests/differential/corpus.json` + `scripts/test_self_hosted.py` + `proofs/Makefile`).

The OCaml-free harness runs with **zero OCaml and zero Dune**:
```sh
KEEL_REQUIRE_Z3=1 python3 scripts/test_self_hosted.py --keel <stage2_or_stage3_keel_binary>
```

## Permanent P0 Guardrail Closure (Pre-M6 Archive Gate)

| Guardrail Family | Legacy OCaml Owner | OCaml-Free Permanent Owner |
|---|---|---|
| Layer boundaries (`INV-002`), LOC ceiling (`INV-003`), lexical `import module` scanner, 11 retired v0.2 tokens, pure `compiler/pkg/` boundary, version alignment, `bootstrap/assemble.py --check`, Playground zero-`js_of_ocaml` & zero host-path leak | `test/test_lint.ml` | `scripts/test_self_hosted.py` (`lint_and_invariants`, 2,454+ checks) |
| Frozen normalized `runtime/native/keel_rt.h` BLAKE2b-256 (`6a625fb1...`), `KEEL_NATIVE_ABI_VERSION 1`, 55 C↔LLVM ABI signatures, warning-clean C11 + C++17 `extern "C"`, POSIX `nm -g` runtime symbol surface | `test/test_abi_v05.ml` | `scripts/test_self_hosted.py` (`native_c_runtime_abi_gc`, 81 checks) |
| Frozen 9-symbol `runtime/native/keel_gc_core.{h,c}` boundary (`proofs/TCB.md §2`), `#include` allowlist, no variadics, strict C11 (`-std=c11 -pedantic-errors -Wall -Wextra -Werror`), `nm -g` exact 9 globals | `test/test_abi_v05.ml:199-253` | `scripts/test_self_hosted.py` (`native_c_runtime_abi_gc`) + `proofs/Makefile` (`check-clight`) |
| `KMI1` 827-byte golden fixture, bit-exact roundtrip, span rebinding, checksum/truncation corruption + all 6 rechecksummed semantic negative tags (`KMI2`, v2, trailing byte, schema/type/opcode tag 255) | `test/test_abi_v05.ml:514-654` | `scripts/test_self_hosted.py` (`native_c_runtime_abi_gc`) + `tests/self_hosted/src/compiler_unit_test.keel` (`test_kmi1_golden_roundtrip_and_rejections`, `test_kmi1_semantic_rejections`) |
| `Wasm_abi` v3 (`version = 3`, `scratch_slots = 8`, `meta_ptr = 32`, exact 7 `keel_rt` imports & 4 exports), `runtime/keel_wasm_host.mjs == playground/keel_wasm_host.mjs`, patched v9 rejection in both `Wasm_vm` and Node V8 | `test/test_abi_v05.ml:672-749` | `tests/self_hosted/src/compiler_unit_test.keel` (`test_wasm_abi_v3_contract`) + `scripts/test_self_hosted.py` (`five_way_differential_parity`) |
| `-DKEEL_DEBUG_GC` + `KEEL_GC_STRESS=1` + `KEEL_GC_SHADOW_CHECK=1` with `KEEL_RT_GC_STATS=1` counter verification (`minor_gcs > 0` and `shadow_checks == minor_gcs + major_gcs`) | `test/test_llvm_diff_v03.ml` | `scripts/test_self_hosted.py` (`native_c_runtime_abi_gc`, `cli_pkg_opt_interop_host`) |
| Pure `/ {}` `Ir_opt` simplification vs `--no-opt`, `--opt`/`--no-opt` parity, flag conflict rejection, mandatory live Z3 `--verify-opt` (`>= 2` UNSAT proofs) + deliberate unsound-rewrite SAT falsification under `KEEL_REQUIRE_Z3=1` | `test/test_opt_v06b.ml` | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) + `tests/self_hosted/src/compiler_unit_test.keel` (`test_ir_opt_and_z3_soundness`) |
| FV-4 extracted Rocq `Ir_validate` oracle freshness + standalone 16-check oracle suite (valid + `fn_slot_count` + all 14 forged malformed-IR cases with exact diagnostic reasons) + self-hosted 14-case `ir_validate` forged negative matrix | `test/test_fv4_oracle_v07.ml` | `proofs/Makefile` (`check-extract`, `check-oracle` via `proofs/fv4/check_oracle_standalone.ml`, 16/16 checks) + `tests/self_hosted/src/compiler_unit_test.keel` (`test_ir_validate_forged_negatives`) |
| Retained Stage 0 OCaml differential corpus (canonical eval/native fixtures, 5-axis negative diagnostics, KMI golden/slot checks) | Stage 0 OCaml `test/*.ml` | `tests/differential/corpus.json` + `tests/differential/export_corpus.py --verify` (`differential_corpus`, 32/32 checks) + reproducible Stage 0 oracle at `bootstrap/archive/` |
| Linked 3-stage deterministic self-host fixed point (`stage2.ll == stage3.ll` across distinct cwds including space in path, linking the compared `stage2.ll` directly) | `test/test_bootstrap_v03.ml`, `test/bootstrap_stages.ml` | `scripts/test_self_hosted.py` (`bootstrap_fixed_point`) + `bootstrap/bootstrap.py` |
| Playground `wasm32-wasip1` 9 examples, REPL, all 6 `dumpPhase` contents (`__keel_meta_ptr`, `@keel_module`/`@keel_rt_main`), CLI args, streams, host OS isolation, VS Code JSON syntax | `.github/workflows/ci.yml:124-148` | `scripts/test_self_hosted.py` (`playground_wasm32_wasip1`, 35 checks) |

## Suite Equivalence Table

| # | Legacy OCaml / Dune Suite | Domain | OCaml-Free Equivalent |
|---|---|---|---|
| 1 | `test_support_v03` | BLAKE256, `Diag`, `Symbol`, `Query_db` incremental cutoff, `Wasm_bin` | `tests/self_hosted/src/compiler_unit_test.keel` (`test_blake256_and_symbol`, `test_query_db_early_cutoff`, `test_wasm_bin_roundtrip`) |
| 2 | `test_syntax_v03` | Lexer, UTF-8/rune, Parser, Desugar, AST dump, syntax JSON export | `tests/self_hosted/src/compiler_unit_test.keel` (`test_syntax_utf8_and_desugar`) + `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`, `playground_wasm32_wasip1`, `differential_corpus`) |
| 3 | `test_check_v03` | 5-axis type/effect/scoped/`Sendable`/`Data` checker & diagnostics | `tests/self_hosted/src/compiler_unit_test.keel` (`test_five_axis_typechecker_laws`) + `tests/differential/corpus.json` |
| 4 | `test_type_oracle` | Soundness / negative typing laws (`E_EFFECT`, `E_CAPTURE`, `E_TYPE`, `E_SCOPE_*`, `E_SENDABLE`) | `tests/self_hosted/src/compiler_unit_test.keel` (`test_five_axis_typechecker_laws`) + `tests/differential/corpus.json` |
| 5 | `test_pkg_v04` | SemVer, `keel.toml` manifest, lockfile v1, module graph | `tests/self_hosted/src/compiler_unit_test.keel` (`test_semver_and_overrides_and_lockfile`) + `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) |
| 6 | `test_pkg_v05c` | Local path overrides, library packages, test target discovery | `tests/self_hosted/src/compiler_unit_test.keel` + `scripts/test_self_hosted.py` (`workspace_lsp_and_gc_soak`, `cli_pkg_opt_interop_host`) |
| 7 | `test_pkg_git_v04` | Git dependency fetch, lockfile, `.keel/overrides.toml` | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`, `workspace_lsp_and_gc_soak`) |
| 8 | `test_modules_v04` | Multi-module namespaces, `pub import` visibility, `E_TEST_SIGNATURE` | `tests/self_hosted/src/compiler_unit_test.keel` + `scripts/test_self_hosted.py` (`workspace_lsp_and_gc_soak`, `differential_corpus`) |
| 9 | `test_lint` | Layer boundaries (`INV-002`), LOC ceiling (`INV-003`), lexical imports, 11 retired tokens, pure pkg boundary, version alignment, single-owner `Verified`/`Sealed`, host shim & docs sync | `scripts/test_self_hosted.py` (`lint_and_invariants`, 2,454+ checks) |
| 10 | `test_ir_eval_v03` | Verified IR interpreter (`Ir_eval`), async/channels/scoped/recover | `tests/self_hosted/src/compiler_unit_test.keel` (`test_ir_eval_and_wasm_vm_parity`) + `scripts/test_self_hosted.py` (`five_way_differential_parity`, `differential_corpus`) |
| 11 | `test_wasm_diff_v03` | WASM 1.0 backend + `Wasm_vm` + Node V8 differential parity | `scripts/test_self_hosted.py` (`five_way_differential_parity`) + `tests/self_hosted/src/compiler_unit_test.keel` |
| 12 | `test_llvm_diff_v03` | Native LLVM codegen + runtime parity + `-DKEEL_DEBUG_GC` stress/shadow counters | `scripts/test_self_hosted.py` (`five_way_differential_parity`, `cli_pkg_opt_interop_host`, `differential_corpus`) |
| 13 | `test_bootstrap_v03` | Self-hosted bootstrap & linked deterministic LLVM IR fixed point across distinct cwds | `scripts/test_self_hosted.py` (`bootstrap_fixed_point`) + `bootstrap/bootstrap.py` |
| 14 | `test_cli_v04` | Legacy CLI (`--dump-*`, `--emit-*`, `--run-*`) | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) |
| 15 | `test_cli_v05c` | Cargo-style CLI (`new`, `check`, `build`, `run`, `test`, `--wasm`, `--eval`, `release-check`) | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) |
| 16 | `test_incremental_v04` | Incremental `.kmi`/`.o` build cache (`--build-cache`) | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) |
| 17 | `test_abi_v05` | Frozen `keel_rt.h` BLAKE2b-256, 55 C↔LLVM sigs, 9-symbol `keel_gc_core.{h,c}` strict-C11/`nm -g`, C++17 `extern "C"`, `KMI1` golden + 6 semantic negatives, `Wasm_abi` v3 + v9 rejection | `scripts/test_self_hosted.py` (`native_c_runtime_abi_gc`, `five_way_differential_parity`) + `tests/self_hosted/src/compiler_unit_test.keel` (`test_kmi1_*`, `test_wasm_abi_v3_contract`) |
| 18 | `test_debug_prof_v05` | DWARF `-g` native builds & debug info | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) |
| 19 | `test_interop_v05` | `keel_cabi_v1` (`--emit-static`/`--emit-header` + C11 host) & `--emit-wasm-esm` + Node ESM | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) |
| 20 | `test_net_v06a` | TCP/HTTP/JSON/Router (`packages/keel_web` test suite) | `scripts/test_self_hosted.py` (`keel_unit_and_pkg_tests`: `keel test --project packages/keel_web`) |
| 21 | `test_opt_v06b` | Verified IR optimizer (`--opt`, `--no-opt`, conflict rejection, mandatory Z3 `--verify-opt`) | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`) |
| 22 | `test_host_v06c` | Binary stdio & host OS builtins + Playground `wasm32-wasip1` compilation | `scripts/test_self_hosted.py` (`cli_pkg_opt_interop_host`, `playground_wasm32_wasip1`) |
| 23 | `test_lsp_v03` | Single-file LSP (`Lsp_pos` UTF-16, `Lsp_json`, `Lsp_db` `EarlyCutoff`, lifecycle) | `tests/self_hosted/src/compiler_unit_test.keel` (`test_lsp_*`) + `scripts/test_self_hosted.py` (`workspace_lsp_and_gc_soak`) |
| 24 | `test_lsp_workspace_v04` | Workspace LSP (`rootUri`, cross-file def/hover, chained `pub import`, overlays, `.keel/overrides.toml` hot-swap, `KEEL_GC_STRESS=1` soak) | `scripts/test_self_hosted.py` (`workspace_lsp_and_gc_soak`) |
| 25 | `test_fv4_oracle_v07` | Rocq-extracted `Ir_validate` oracle & forged malformed-IR negative matrix | `proofs/Makefile` (`check-extract`, `check-oracle`) + `tests/self_hosted/src/compiler_unit_test.keel` (`test_ir_validate_forged_negatives`) |
| 26 | `test_compiler_b1_v07` / `b2` / `b3` / `b4` | Multi-stage bootstrap, 3-stage fixed point (`stage2.ll == stage3.ll`), Playground, LSP, differential corpus | `scripts/test_self_hosted.py` (`bootstrap_fixed_point`, `five_way_differential_parity`, `playground_wasm32_wasip1`, `workspace_lsp_and_gc_soak`, `differential_corpus`) |
| 27 | `runtime/native/test_abi_v05.c` | Native C ABI layout & struct contract (`-Wall -Wextra -Werror`) | `scripts/test_self_hosted.py` (`native_c_runtime_abi_gc`) |
| 28 | `runtime/native/test_gc_smoke.c` | Old-gen/young-gen GC smoke (normal, `KEEL_GC_STRESS=1`, and `-DKEEL_DEBUG_GC` + `KEEL_GC_SHADOW_CHECK=1`) | `scripts/test_self_hosted.py` (`native_c_runtime_abi_gc`) |
