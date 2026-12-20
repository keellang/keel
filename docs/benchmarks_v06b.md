# Keel v0.6b OCaml Milestone Baseline (`v0.6b-ocaml-milestone`)

Recorded during Stage M0 prior to any v0.6c / v0.7 changes.

## Environment & Commit

- **Milestone Tag**: `v0.6b-ocaml-milestone`
- **Commit**: `e4010698a0a2c8912474604bb26a8ab7075ad555` (`main`)
- **Runner**: Arch Linux WSL2 (`x86_64`)
- **Toolchain**:
  - OCaml `5.5.0`, Dune `3.25.0`, `js_of_ocaml 6.5.0`
  - Clang / LLVM `23.1.7`
  - Node.js `26.15.0` (`KEEL_REQUIRE_NODE=1`)
  - Z3 `4.16.0` (`KEEL_REQUIRE_Z3=1`)
  - Native Clang required (`KEEL_REQUIRE_CLANG=1`)

## Build, Self-Compile & Fixed-Point Metrics

| Measurement | Command | Exit | Wall Time | User / Sys | Peak RSS | Artifact Size |
| --- | --- | --- | --- | --- | --- | --- |
| Manifest check | `python3 bootstrap/assemble.py --check` | `0` | `0.13 s` | `0.02 s / 0.02 s` | `16,108 KB` | `265,365 B` (`bootstrap/keel_stage1.keel`) |
| Cold full build | `dune build --pkg=disabled --build-dir=/tmp/keel-build @all` | `0` | `3.93 s` | `20.65 s / 9.02 s` | `63,664 KB` | — |
| Full test suite | `dune runtest --pkg=disabled --build-dir=/tmp/keel-build --no-buffer --force` | `0` | `38.50 s` | `165.40 s / 20.76 s` | `224,148 KB` | — |
| Stage 0 emit LLVM (`stage1`) | `main.exe --emit-llvm /tmp/m0_stage1.ll --file bootstrap/keel_stage1.keel` | `0` | `0.57 s` | `0.54 s / 0.02 s` | `72,656 KB` | `11,393,225 B` |
| Stage 0 emit native (`stage1`) | `main.exe --emit-native /tmp/m0_stage1.bin --file bootstrap/keel_stage1.keel` | `0` | `7.37 s` | `7.05 s / 0.21 s` | `216,592 KB` | — |
| Stage 1 -> Stage 2 (`stage2.ll`) | `/tmp/m0_stage1.bin` (`source.keel` -> `output.ll`) | `0` | `1.28 s` | `1.15 s / 0.13 s` | `207,388 KB` | `11,419,381 B` |

- **Stage 6 Fixed-Point (`stage2.ll == stage3.ll`)**:
  - Byte size: `11,419,381` bytes
  - BLAKE256: `6181d0745a29609310b0e24d82b3217cc70c0052490d7db4b55d6704e92c0d77`

## Per-Suite Baseline Pass Counts (`dune runtest --no-buffer --force`)

| Suite | Observed Result |
| --- | --- |
| `test_support_v03` | `18 checks passed` |
| `test_syntax_v03` | `83 checks passed` |
| `test_check_v03` | `169 checks passed` |
| `test_type_oracle` | `371 checks passed` |
| `test_lsp_v03` | `1278 checks passed` |
| `test_pkg_v05c` | `100/100 passed` |
| `test_pkg_v04` | `passed` |
| `test_ir_eval_v03` | `154 checks passed, 0 failed` |
| `test_lint` | `2004 checks passed` |
| `test_modules_v04` | `353 checks passed` |
| `test_lsp_workspace_v04` | `87 checks passed` |
| `test_pkg_git_v04` | `passed` |
| `test_abi_v05` | `309 checks passed` |
| `test_cli_v05c` | `65 passed` |
| `test_wasm_diff_v03` | `85 checks passed (85 ran on V8)` |
| `test_opt_v06b` | `67 checks passed (z3_proven=47, z3_skipped=52)` |
| `test_interop_v05` | `86 checks passed` (`dotnet` / `javac` absent in WSL) |
| `test_llvm_diff_v03` | `85 checks passed (85 ran native via Clang/LLVM)` |
| `test_incremental_v04` | `89 checks passed` |
| `test_bootstrap_v03` | `18 checks passed` (fixed-point `stage2.ll=11419381` bytes, `e2e` + `dogfood` verified) |
| `test_net_v06a` | `41 checks passed` |
| `test_debug_prof_v05` | `72 checks passed` (`lldb` absent in WSL) |
| `test_cli_v04` | `116 checks passed` |

## M3 Self-Compile Performance Budget (Derived from M0)

Per `docs/superpowers/specs/2026-12-15-v07-full-bootstrap-formal-verification-design.md` §5 M3:
- Stage 2 self-compilation peak RSS ceiling (`<= 2x` OCaml baseline): `<= 433,184 KB` (vs `216,592 KB` Stage 0 `--emit-native` / `<= 145,312 KB` vs `72,656 KB` Stage 0 `--emit-llvm`)
- Stage 2 self-compilation wall time ceiling (`<= 3x` OCaml baseline): `<= 22.11 s` (vs `7.37 s` Stage 0 `--emit-native` / `<= 1.71 s` vs `0.57 s` Stage 0 `--emit-llvm`)
