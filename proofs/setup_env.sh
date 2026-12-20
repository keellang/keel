#!/usr/bin/env bash
set -euo pipefail

PROOFS_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WITH_LSP=0
JOBS=""

usage() {
  cat <<'EOF'
Usage: proofs/setup_env.sh [OPTIONS]

Provision a sandboxed local opam switch at proofs/_opam with the pinned
Rocq 9.1.1 + Iris 4.5.0 + CompCert 3.17 + VST 3.2beta toolchain matching
.github/workflows/proofs.yml.

Options:
  --with-lsp, --vsrocq   Also install vsrocq-language-server (2.5.1) for
                         viewing/editing .v proofs in VS Code / VSCodium.
  -j, --jobs N           Number of parallel opam build jobs (default: CPU count).
  -h, --help             Show this help message.
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --with-lsp|--vsrocq)
      WITH_LSP=1
      shift
      ;;
    -j|--jobs)
      if [[ $# -lt 2 ]]; then
        echo "error: $1 requires an argument" >&2
        exit 2
      fi
      JOBS="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "error: unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if ! command -v opam >/dev/null 2>&1; then
  echo "error: opam not found on PATH; install opam first." >&2
  exit 1
fi

if [[ -z "$JOBS" ]]; then
  if command -v nproc >/dev/null 2>&1; then
    JOBS="$(nproc)"
  elif command -v sysctl >/dev/null 2>&1; then
    JOBS="$(sysctl -n hw.ncpu)"
  else
    JOBS=4
  fi
fi

# Register rocq-released without enabling it on global switches.
if ! opam repo list --all --short | grep -qx "rocq-released"; then
  opam repo add --dont-select rocq-released https://rocq-prover.org/opam/released
fi

# Create the sandboxed local switch at proofs/_opam if it does not exist yet.
if [[ ! -d "$PROOFS_DIR/_opam" ]]; then
  opam switch create "$PROOFS_DIR" ocaml-base-compiler.4.14.2 \
    --repos=default,rocq-released \
    --no-install \
    --yes \
    --jobs="$JOBS"
else
  # Ensure rocq-released is active on the existing proofs/_opam switch.
  if ! opam repo list --switch="$PROOFS_DIR" --short | grep -qx "rocq-released"; then
    opam repo add --switch="$PROOFS_DIR" rocq-released https://rocq-prover.org/opam/released
  fi
fi

PACKAGES=(
  rocq-core.9.1.1
  coq.9.1.1
  rocq-stdlib.9.0.0
  rocq-iris.4.5.0
  coq-compcert.3.17
  rocq-vst.3.2beta
)

if [[ "$WITH_LSP" -eq 1 ]]; then
  PACKAGES+=(vsrocq-language-server.2.5.1)
fi

opam install --switch="$PROOFS_DIR" --yes --jobs="$JOBS" "${PACKAGES[@]}"

cat <<EOF

[keel-fv] Sandboxed Rocq switch is ready at: $PROOFS_DIR/_opam
Run proof verification with:
  opam exec --switch=./proofs -- make -C proofs verify
Or activate in your shell:
  eval "\$(opam env --switch="$PROOFS_DIR")"
EOF
