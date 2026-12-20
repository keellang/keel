# Stage 0 differential corpus

`corpus.json` stores UTF-8 source and observations from the archived OCaml
compiler. Run from the repository root. Replay uses the embedded sources.

```sh
python3 tests/differential/export_corpus.py --verify --keel target/bootstrap/keel
```

Use `target/bootstrap/keel.exe` on Windows. The verifier probes for
`--run-eval` and selects the compiler's evaluation mode automatically.
Success prints JSON with `"passed": 32`, `"failed": 0` and exits 0.
On failure, inspect `failures` or `error` and the nonzero exit status.

## Schema version 1

The root object has `schema_version: 1` and three data fields.

| Field | Comparison |
| --- | --- |
| `canonical_eval` | 12 ordered cases with `name`, `source`, exact text `stdout` and `exit` (0). |
| `negative_diagnostics` | 17 ordered cases with `name`, `source`, diagnostic `code` and `exit` (1). Stderr must start with the code followed by a colon. |
| `kmi_golden` | KMI1 `hex`, `bytes` (827), `blake2b_256` and `fixtures`. Stage 0 reads the golden fixture. Self-hosted replay checks `--kmi-roundtrip`. |

Each of `fixtures.e2e_v03` and `fixtures.dogfood_v03` adds one check for
ordered LLVM function `slot_counts` and `ir_validation` (`ok` and the
BLAKE2b-256 `digest` of `--dump-ir` text). Self-hosted replay also compares
`--validate-ir` with that result. The KMI comparison adds the final check.

## Re-export from the archive

Use the [Stage 0 checkout](../../bootstrap/archive/README.md) with its original
`test/fixtures`. Write a candidate separately for comparison. Omitting
`--out` overwrites the checked-in corpus.

```sh
python3 tests/differential/export_corpus.py --export --oracle _build/default/bin/main.exe --out candidate.json
python3 tests/differential/export_corpus.py --verify --keel _build/default/bin/main.exe --corpus candidate.json
cmp tests/differential/corpus.json candidate.json
```
