# keel_csv

Pure-Keel RFC 4180 CSV and TSV parser and writer.

## Features

- RFC 4180 compliant parsing and serialization (`parse`, `parse_with`, `write`, `write_with`)
- Built-in CSV (`default_config()`) and TSV (`tsv_config()`) presets
- Header-keyed record decoding (`parse_records`, `parse_records_with`)
- Full handling of quoted fields, escaped quotes (`""`), embedded commas/tabs, and embedded `\n` / `\r\n` newlines
- Optional trimming of unquoted fields (`trim_unquoted`)
- Strict diagnostics with line numbers for unclosed quotes, stray quotes in unquoted fields, trailing characters after closing quotes, and column mismatches

## Usage

```keel
import package keel_csv as csv

let rows = csv.parse("name,city\n\"Ada, Lovelace\",London\n")?
let records = csv.parse_records("name,role\nAda,engineer\nGrace,admiral\n")?
let tsv = csv.parse_with("a\tb\n1\t2\n", csv.tsv_config())?
let out = csv.write(rows)
```
