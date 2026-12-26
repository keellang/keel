# `keel_json`

Pure Keel strict RFC 8259 JSON parser, DOM value model, RFC 6901 JSON Pointer evaluator, and deterministic compact/pretty serializer.

## Modules

- `lib`: Public facade & re-exports (`parse`, `parse_with_max_depth`, `stringify`, `stringify_strict`, `stringify_pretty`, `stringify_pretty_strict`, value builders, and `pub import` of `parser` and `writer`).
- `parser`: `Json` enum with typed accessors (`is_null`, `as_bool`, `as_int`, `as_float`, `as_number`, `as_str`, `as_arr`, `as_obj`, `get`, `at`, `pointer`) and strict RFC 8259 parser (UTF-16 surrogate pair decoding, lone surrogate rejection, control-char rejection, leading-zero rejection, trailing-comma/garbage rejection, and nesting depth guard defaulting to 128).
- `writer`: Compact and pretty-print RFC 8259 serializers with deterministic lexicographically sorted object keys, strict control-character escaping, and clean handling of non-finite floats (`"null"` in `stringify`/`stringify_pretty`, `.Err` in `stringify_strict`/`stringify_pretty_strict`).

## Usage

```keel
import package keel_json as json

let doc = json.parse("{\"user\":{\"name\":\"Ada\",\"scores\":[10,20]}}")?
let name = doc.pointer("/user/name") // .Some(.Str("Ada"))
let compact = json.stringify(doc)
let pretty = json.stringify_pretty(doc, 2)
```

## Verification

```sh
keel test --project packages/keel_json
```
