# keel_toml

Pure-Keel TOML 1.0 parser, typed value model, and deterministic canonical serializer.

## Features

- `TomlValue` enum: `Str`, `Int`, `Float`, `Bool`, `Array(List[TomlValue])`, `Table(Map[String, TomlValue])`
- Typed accessors (both methods and module-level functions): `as_str`, `as_int`, `as_float`, `as_bool`, `as_array`, `as_table`, `get`, `get_path`
- Full TOML 1.0 parsing:
  - `#` comments, bare and quoted keys (`"..."` / `'...'`), dotted keys (`a.b.c = 1`)
  - `[table]` headers, `[[array_of_tables]]`, and nested subtables/arrays of tables
  - Inline tables (`{ a = 1, b = "x" }`) and multiline arrays with trailing commas and comments
  - Basic strings with full TOML escape support (`\b`, `\t`, `\n`, `\f`, `\r`, `\"`, `\\`, `\uXXXX`, `\UXXXXXXXX`), literal strings (`'...'`), and multiline strings (`"""..."""` with line-ending backslash trimming and `'''...'''`)
  - Decimal, hex (`0x`), octal (`0o`), and binary (`0b`) 64-bit signed integers with `_` separators, IEEE-754 floats (`inf`/`-inf`/`nan`/exponents), and booleans
  - Strict duplicate-key, table-redefinition, inline-table-immutability, and syntax error diagnostics with line numbers
- Canonical deterministic sorted-key TOML serializer (`stringify`)

## Usage

```keel
import package keel_toml as toml

let doc = toml.parse("[package]\nname = \"demo\"\nversion = \"0.1.0\"\n")?
let name = match doc.get_path(["package", "name"]) {
  .Some(v) => v.as_str(),
  .None => .None
}
let canonical = toml.stringify(doc)
```
