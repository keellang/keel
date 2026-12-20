#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
tmp_dir="$(mktemp -d)"
trap 'rm -rf "$tmp_dir"' EXIT

# Self-hosted wasm32-wasip1 Playground build (zero OCaml / js_of_ocaml dependency).
# Requires:
#   - KEEL_BIN: path to a Keel compiler binary (defaults to `keel` on PATH)
#   - KEEL_CLANG / WASI_SYSROOT (or WASI_SDK_PATH pointing to a wasi-sdk installation)
KEEL_BIN="${KEEL_BIN:-keel}"
if [[ -n "${WASI_SDK_PATH:-}" ]]; then
  export KEEL_CLANG="${KEEL_CLANG:-$WASI_SDK_PATH/bin/clang}"
  export WASI_SYSROOT="${WASI_SYSROOT:-$WASI_SDK_PATH/share/wasi-sysroot}"
fi
if [[ -z "${WASI_SYSROOT:-}" ]]; then
  for cand in "$HOME/.cache/keel"/wasi-sdk-*; do
    if [[ -d "$cand/share/wasi-sysroot" && -x "$cand/bin/clang" ]]; then
      export KEEL_CLANG="${KEEL_CLANG:-$cand/bin/clang}"
      export WASI_SYSROOT="$cand/share/wasi-sysroot"
      break
    fi
  done
fi
if [[ -z "${WASI_SYSROOT:-}" ]]; then
  echo "error: WASI_SYSROOT (or WASI_SDK_PATH) is required to build playground/keel_compiler.wasm" >&2
  exit 1
fi

export KEEL_STD_DIR="${KEEL_STD_DIR:-$PWD/std}"
export KEEL_RUNTIME_DIR="${KEEL_RUNTIME_DIR:-$PWD/runtime/native}"

"$KEEL_BIN" --target wasm32-wasip1 --emit-llvm "$tmp_dir/playground.ll" --project playground/compiler

runtime_c=()
for f in runtime/native/*.c; do
  base="$(basename "$f")"
  case "$base" in
    test_*|keel_cabi.c) continue ;;
  esac
  runtime_c+=("$f")
done

"${KEEL_CLANG:-clang}" \
  --target=wasm32-wasip1 \
  --sysroot="$WASI_SYSROOT" \
  -std=c11 -Os \
  -ffile-prefix-map="$PWD=." \
  -Wno-override-module -Wno-unused-command-line-argument \
  -Wl,--strip-all \
  -I runtime/native \
  "$tmp_dir/playground.ll" "${runtime_c[@]}" \
  -o "$tmp_dir/keel_compiler.wasm" -lm

python3 - "$tmp_dir/keel_compiler.wasm" <<'PY'
import re, sys
data = open(sys.argv[1], "rb").read()
leaks = sorted(set(
    m.decode("ascii", "replace")
    for m in re.findall(rb"(?:/(?:Users|home|mnt|srv|root|opt|var|tmp)/|[A-Za-z]:[/\\])[A-Za-z0-9_./\\-]+\.keel", data)
))
if leaks:
    sys.stderr.write(f"error: playground WASM leaks {len(leaks)} absolute .keel path(s), e.g. {leaks[0]}\n")
    sys.exit(1)
PY

cp "$tmp_dir/keel_compiler.wasm" playground/keel_compiler.wasm
if ! cmp -s runtime/keel_wasm_host.mjs playground/keel_wasm_host.mjs; then
  cp runtime/keel_wasm_host.mjs playground/keel_wasm_host.mjs
fi
echo "built self-hosted wasm32-wasip1 playground/keel_compiler.wasm ($(wc -c < playground/keel_compiler.wasm | tr -d ' ') bytes)"
