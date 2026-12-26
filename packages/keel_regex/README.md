# `keel_regex`

Pure Keel regular expression engine implementing a clean RE2 / Rust `regex` subset with **guaranteed O(N × M) linear-time, ReDoS-free matching** via a Thompson NFA compiler and lockstep PikeVM simulator.

## Features

- **Linear-time guarantee**: Lockstep PikeVM simulation over Thompson NFA bytecode visits each NFA state at most once per input rune — immune to catastrophic backtracking (e.g., `a?^25 a^25`, `(a+)+b`).
- **Leftmost-first semantics**: Greedy (`*`, `+`, `?`, `{m,n}`) and non-greedy (`*?`, `+?`, `??`, `{m,n}?`) quantifiers with exact leftmost-first priority.
- **Unicode-aware**: Full UTF-8 decoding with code-point ranges (`[α-ω]`) and exact UTF-8 byte offsets in `Match`.
- **Syntax**:
  - Literals and escapes: `\.`, `\*`, `\+`, `\?`, `\(`, `\)`, `\[`, `\]`, `\{`, `\}`, `\\`, `\|`, `\^`, `\$`, `\n`, `\r`, `\t`, `\f`, `\v`, `\0`
  - Shorthand classes (outside and inside `[...]`): `\d`, `\D`, `\w`, `\W`, `\s`, `\S`
  - Wildcard `.` (any rune except `\n`), alternation `a|b`, concatenation
  - Capturing `(...)` and non-capturing `(?:...)` groups
  - Character classes `[abc]`, `[a-z0-9_]`, negated `[^abc]`
  - Anchors `^`, `$`, `\b`, `\B`
- **Pure API (`/ {}`)**: All compilation and matching functions are effect-free.

## Public API

```keel
import package keel_regex module lib as regex

let re = regex.compile("(\\d{4})-(\\d{2})-(\\d{2})")?
let ok = regex.is_match(re, "2026-12-26")
let m  = regex.find(re, "date: 2026-12-26")           // Option[Match]
let ms = regex.find_all(re, "2025-01-01, 2026-12-26") // List[Match]
let cs = regex.captures(re, "2026-12-26")             // Option[Captures]
let s1 = regex.replace(re, "2026-12-26", "$2/$3/$1")  // "12/26/2026"
let s2 = regex.replace_all(re, "2025-01-01 2026-12-26", "[$0]")
let ps = regex.split(regex.compile("\\s*,\\s*")?, "a, b, c")
let q  = regex.escape("a.b+c*")                       // "a\\.b\\+c\\*"
```

`replace` and `replace_all` support `$0` (full match), `$1`..`$n` / `${n}` (capture groups), and `$$` (literal `$`).

## Architecture

- `src/parser.keel`: UTF-8 decoder, regex AST, and recursive-descent parser with detailed syntax error diagnostics.
- `src/vm.keel`: Thompson NFA bytecode compiler and PikeVM lockstep simulator.
- `src/lib.keel`: Public `Regex`, `Match`, `Captures`, search, capture, replacement, split, and escape API.
- `src/regex_test.keel`: Unit and ReDoS regression test suite.
