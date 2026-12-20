#!/usr/bin/env bash
set -euo pipefail

# Audit every top-level theorem in proofs/theorems.v using Print Assumptions
# and fail if any unapproved axiom or admitted constant appears.

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
# Derive the audited theorem list directly from proofs/theorems.v so new ledger
# entries cannot be silently omitted (independent of line breaks).
THEOREMS_RAW="$(python3 - "$SCRIPT_DIR/theorems.v" <<'PY'
import re, sys
with open(sys.argv[1], "r", encoding="utf-8") as f:
    text = f.read()
# Strip (* ... *) comments (including nested comments) and quoted string literals
# before splitting top-level Vernacular sentences.
out, depth, in_str, i, n = [], 0, False, 0, len(text)
while i < n:
    if in_str:
        if text[i] == '"':
            if i + 1 < n and text[i + 1] == '"':
                i += 2
            else:
                in_str = False
                out.append(" ")
                i += 1
        else:
            i += 1
    elif i + 1 < n and text[i:i+2] == "(*":
        depth += 1; i += 2
    elif depth > 0 and i + 1 < n and text[i:i+2] == "*)":
        depth -= 1; i += 2
    elif depth == 0:
        if text[i] == '"':
            in_str = True
            i += 1
        else:
            out.append(text[i]); i += 1
    else:
        i += 1
if depth != 0 or in_str:
    print("ERROR: Unterminated comment or string in proofs/theorems.v", file=sys.stderr)
    sys.exit(1)
clean = "".join(out)
decl_re = re.compile(
    r"^(?:(?:Local|Global|Program|Polymorphic|Monomorphic)\s+)*"
    r"(?:Definition|Theorem|Lemma|Corollary|Proposition|Fact|Remark|Example)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)(?![A-Za-z0-9_'])"
)
directive_re = re.compile(r"^(?:From\b|Require\b|Import\b|Export\b|Open\s+Scope\b|Set\b|Unset\b)")
names = []
for raw_stmt in re.split(r"\.(?=\s|$)", clean):
    stmt = raw_stmt.strip()
    if not stmt:
        continue
    if directive_re.match(stmt):
        continue
    m = decl_re.match(stmt)
    if not m:
        print(f"ERROR: Unsupported top-level Vernacular statement in proofs/theorems.v: {stmt[:80]!r}", file=sys.stderr)
        sys.exit(1)
    names.append(m.group(1))
if not names:
    print("ERROR: No top-level theorems found in proofs/theorems.v", file=sys.stderr)
    sys.exit(1)
if len(names) != len(set(names)):
    print("ERROR: Duplicate theorem names in proofs/theorems.v", file=sys.stderr)
    sys.exit(1)
for name in names:
    print(name)
PY
)"
THEOREMS=()
while IFS= read -r name; do
  [[ -n "$name" ]] && THEOREMS+=("$name")
done <<< "$THEOREMS_RAW"
if [[ "${#THEOREMS[@]}" -eq 0 ]]; then
  echo "ERROR: Empty theorem list derived from proofs/theorems.v" >&2
  exit 1
fi

TMP_V="$(mktemp /tmp/keel_check_assumptions_XXXXXX.v)"
trap 'rm -f "$TMP_V"' EXIT

{
  echo "From KeelProofs Require Import theorems."
  for t in "${THEOREMS[@]}"; do
    echo "Print Assumptions $t."
  done
} > "$TMP_V"

OUT="$(cd "$SCRIPT_DIR" && coqtop -batch -exclude-dir _opam -Q . KeelProofs -l "$TMP_V" 2>&1)"
echo "$OUT"

python3 - "$SCRIPT_DIR/approved_axioms.txt" "$OUT" "${#THEOREMS[@]}" <<'PY'
import re, sys

approved_path, out, expected_sections = sys.argv[1], sys.argv[2], int(sys.argv[3])
approved = set()
with open(approved_path, "r", encoding="utf-8") as f:
    for line in f:
        s = line.strip()
        if s and not s.startswith("#"):
            approved.add(s)

found = set()
sections = 0
in_axioms = False
for raw in out.splitlines():
    s = raw.strip()
    if not s:
        continue
    if s.startswith("File ") or s.startswith("Warning:") or s.startswith("["):
        continue
    if s == "Axioms:":
        sections += 1
        in_axioms = True
        continue
    if s == "Closed under the global context":
        sections += 1
        in_axioms = False
        continue
    if not in_axioms or raw[0].isspace():
        continue
    m = re.match(r"^(\S+)\s*:", raw)
    if not m:
        print(f"ERROR: Unparseable axiom line in Print Assumptions output: {raw!r}", file=sys.stderr)
        sys.exit(1)
    found.add(m.group(1))

if sections != expected_sections:
    print(f"ERROR: Expected {expected_sections} Print Assumptions sections, saw {sections}", file=sys.stderr)
    sys.exit(1)

unapproved = sorted(found - approved)
print(f"\n[keel-fv] Audited {sections} theorems and {len(found)} distinct axioms: {sorted(found)}")
if unapproved:
    print("ERROR: Unapproved axioms detected:", file=sys.stderr)
    for a in unapproved:
        print(f"  - {a}", file=sys.stderr)
    sys.exit(1)
print("[keel-fv] Print Assumptions audit PASSED (0 unapproved axioms).")
PY
