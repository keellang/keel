#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."

for tool in ocamlc ocamlopt dune clang python3 z3 node git; do
    command -v "$tool" >/dev/null || { echo "Missing tool: $tool" >&2; exit 1; }
done

check_version() {
    local actual
    actual=$("$1" "$2")
    if [[ "$actual" != "$3" ]]; then
        echo "Expected $1 $3, found $actual" >&2
        exit 1
    fi
}
check_version ocamlc -version 5.4.1
check_version ocamlopt -version 5.4.1
check_version dune --version 3.25.0

dune build @all
python3 bootstrap/assemble.py --check
python3 tests/differential/export_corpus.py --verify --keel _build/default/bin/main.exe
