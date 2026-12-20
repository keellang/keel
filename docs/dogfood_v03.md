# Stage 4 · Minilang compiler gate

Minilang compiles a source module from UTF-8 text to structured control instructions. Each instruction retains its expression operands for a tree evaluator. The driver exercises recursion, loops, shadowing, records, match expressions, syntax recovery and diagnostics. All 28 assertions and the six trace entries agree across the native and Playground pipelines. [Fixture](../test/fixtures/dogfood_v03.keel) · [Permanent gate](../test/test_wasm_diff_v03.ml)

## Measurements

| Measurement | Observed result |
| --- | ---: |
| Fixture length, including blank lines | 1,316 LOC |
| Keel lexer output, including layout newlines and EOF | 17,363 tokens |
| Verified IR, measured as UTF-8 CLI dump | 243,023 bytes in 7,958 lines |
| WASM binary, including source metadata | 499,106 bytes |
| Non-tail traversal of 320 nested binary expressions | 641 nodes |

Sizes use the source name `dogfood_v03.keel`, as in the differential suite. The CLI flags are `--dump-tokens`, `--dump-ir` and `--emit-wasm`. These are local observations on macOS arm64 with OCaml 5.4.1 and Node 26.15.0.

| Compiler and runtime | Return | Trace |
| --- | ---: | --- |
| Native compiler, IR Eval | 28 | All six entries below |
| Native compiler, OCaml Wasm_vm | 28 | Same |
| Native compiler, Node/V8 | 28 | Same |
| Playground JS compiler, playground/keel_wasm_host.mjs on Node/V8 | 28 | Same |

```text
lexer, parser and execution
constant folding
resolution, diagnostics and batch
vm cleanup
CJK spans and carets
320-level traversal
```

With the same source name, the Playground compiler emitted a byte-for-byte identical binary. CI requires Node for the three-way suite and independently compiles the fixture with the shipped JS bundle. [Workflow](../.github/workflows/ci.yml)

## Compiler bug found and fixed

The original Playground compiler exhausted Node’s default stack in tokenization, before the parser saw the module. Repeating `"x"/* inner */ ` 12,000 times isolates the failure in the token dump. Token and comment scanners previously continued directly into the next scanner invocation. The lexer now returns each scanning step to one self-tail loop. The rebuilt bundle produces exactly 12,001 tokens including EOF on Node’s default stack. The syntax suite checks the count and final byte offset. The Playground CI run exercises the JS stack on the full fixture. [Lexer](../lib/syntax/lexer.ml#L121) · [Focused regression](../test/test_syntax_v03.ml#L240)

## Evidence from the five axes

| Axis | Where it mattered |
| --- | --- |
| Data and scope | The lexer passes its scoped token builder through literal scanners. The parser owns shared position and recovery state. The fixture checks that folding a constant branch with a shadowing declaration preserves its child scope. [Lexer](../test/fixtures/dogfood_v03.keel#L144) · [Parser](../test/fixtures/dogfood_v03.keel#L314) · [Scope test](../test/fixtures/dogfood_v03.keel#L1290) |
| Capabilities | A batch contains two valid modules and one with errors. Both sides of `par.map` carry recursive immutable ASTs and diagnostics. The result also carries optional compiled code. A spawned producer updates a mutex-protected count and sends module names in order. [Batch driver](../test/fixtures/dogfood_v03.keel#L1194) |
| Effects and control | Byte slices stay inside continuations. The VM charges fuel for statements and expression visits. Exhausting fuel in an empty loop runs a deferred cleanup and returns the expected failure through `recover`. [Renderer](../test/fixtures/dogfood_v03.keel#L213) · [Execution](../test/fixtures/dogfood_v03.keel#L1085) · [Recovery test](../test/fixtures/dogfood_v03.keel#L1254) |
| Explicit evidence and extensions | The parser extends source ranges through the previous token. The generic renderer accepts explicit witnesses for types, expressions and statements. The driver checks the folded body against `{ return 14; }`. [SourceRanges](../test/fixtures/dogfood_v03.keel#L4) · [Pretty](../test/fixtures/dogfood_v03.keel#L927) |
| Execution and CTFE | A constant set builds the keyword table. A non-tail visitor evaluates both children of a 320-level tree. All three runtimes return the exact node count under their default call-depth policies. [Keywords](../test/fixtures/dogfood_v03.keel#L30) · [Visitor and tree construction](../test/fixtures/dogfood_v03.keel#L1123) |

## Stage 4b proposals — approved & implemented

1. **Container reads.** The resolver reads its scope tables directly, and the VM uses `MutMap.contains` and `get` to locate and read bindings. The same pure queries work on scoped builders. List lookup returns an option for any signed index. [Resolver](../test/fixtures/dogfood_v03.keel#L593) · [VM frames](../test/fixtures/dogfood_v03.keel#L1019)
2. **Rune spans.** The diagnostic formatter takes each display cell’s byte range from `String.rune_spans()`. It still groups combining marks and emoji sequences and expands tabs according to the display column. [Cell measurement](../test/fixtures/dogfood_v03.keel#L192) · [Formatter tests](../test/fixtures/dogfood_v03.keel#L1275)
3. **String joining.** Diagnostic lines and pretty-printed fields, arguments, and statements use `List[String].join(sep)`. [Pretty printer](../test/fixtures/dogfood_v03.keel#L933)
4. **Parallel compilation.** Parsing and name resolution finish before the batch driver passes immutable checked modules to `par.map` for folding and code emission. [Front end](../test/fixtures/dogfood_v03.keel#L1158) · [Concurrency primitives](spec.md#concurrency-primitives)

## Verification

`bash playground/build.sh`, `dune build @all && dune runtest --no-buffer --force` (1,120 checks across all 6 suites, including 65 three-way checks with Node/V8), Playground V8 execution of `dogfood_v03.keel` (499,106 bytes, return 28, all 6 expected traces), and `arch_dsm.py check .` (maximum fan-out 7, zero SCCs, zero upper-triangle edges) all passed.
