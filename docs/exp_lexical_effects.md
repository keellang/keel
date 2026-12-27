# Experiment #4: Lexical Effect Handlers & WasmFX (`exp/lexical-effects-wasmfx`)

> **Status**: Experimental MVP prototype on isolated branch `exp/lexical-effects-wasmfx`.
> **References**:
> - *Lexical Effect Handlers, Directly* (Ma, Ge, Lee, Zhang, OOPSLA 2024)
> - *Continuing WebAssembly with Effect Handlers (WasmFX)* (Phipps-Costin et al., OOPSLA 2023)

## 1. Design Goals & 5-Axis Core Compliance

This experiment explores user-defined lexically scoped effect handlers (mockable capabilities / `IO`, structured cancellation / abortive handlers, and one-shot resumable generators) with minimal, orthogonal compiler changes and **zero** violations of Keel's invariants:

| Constraint | Status |
| --- | --- |
| Capability predicates (`{Data, Sendable}`) | **Unchanged** (budget remains 2; no new predicate) |
| 3 Uniform Laws of `scoped` | **Preserved & reused** (capabilities use `ScopedView.SVEffCap`) |
| `INV-002` (compiler layer allowlist) | **Unchanged** (no new `compiler/` directories) |
| `INV-003` (per-file LOC <= 2,500) | **Preserved** |
| `INV-004` (no retired v0.2 tokens) | **Preserved** |
| `INV-007` / `INV-014` / `INV-052` (`pub opaque enum Verified`) | **Unchanged** |
| `runtime/native/*.[ch]` & `bootstrap/seeds/*` (`LG-009`) | **Unchanged** (0 bytes modified; frozen `keel_rt.h` intact) |
| `Wasm_abi.version = 3` (7 imports / 4 exports, Wasm 1.0 MVP) | **Unchanged** |
| `KEEL_NATIVE_ABI_VERSION 2` & existing `KMI1` wire bytes | **Unchanged** |

No new reserved keywords are added: `effect` and `handle` are **contextual** (mirroring `opaque` in Stage v0.8b), so existing identifiers named `effect` or `handle` across `compiler/`, `std/`, and user code remain valid.

## 2. Surface Syntax

```ebnf
effectDecl = [ "pub" | "internal" ] "effect" id [ typeParams ] "{" gap { fnSigDecl gap } "}" ;
fnSigDecl  = "fn" id [ typeParams ] "(" list(param) ")" "->" type ;

paramType  = ...
           | "scoped" qualType [ effectRow ] ;   // capability parameter (defaults to / {})

handleExpr = "handle" qualType "with" "{" gap { handlerArm [ "," ] gap } "}"
             "{" [ id "=>" ] stmts "}" ;
handlerArm = "fn"  id "(" list(id) ")" "=>" expr   // tail-resumptive direct capability
           | "ctl" id "(" list(id) ")" "=>" expr ; // control arm (abortive or resumable)
```

Calling an effect operation uses ordinary method syntax (`cap.op(args...)`), matching *Lexical Effect Handlers, Directly*: performing an effect invokes a method on the explicit lexical capability binding.

### Arm Semantics

1. **`fn op(p1, ..., pn) => expr`** — **Direct tail-resumptive capability**:
   - Arity equals `op`'s parameter count `n`.
   - `expr` has type `OpRet` (returns directly to the `cap.op(...)` caller).
   - Zero continuation allocation; compiles to a `TScopedFn` closure.
2. **`ctl op(p1, ..., pn) => expr`** — **Abortive control arm** (e.g., structured cancellation):
   - Arity equals `n` (omits continuation parameter `k`).
   - `expr` has type `R` (the result type of the `handle` expression).
   - Unwinds straight to the matching lexical `handle` frame, executing all intervening `defer` blocks in LIFO order.
3. **`ctl op(p1, ..., pn, k) => expr`** — **One-shot resumable control arm** (e.g., generators):
   - Arity equals `n + 1`.
   - `k` is bound as `scoped fn(OpRet) -> R / eff_body` (second-class per Law 1, sync-only per Law 3, dynamically checked one-shot: double invocation panics with `"continuation already resumed"`).
   - `expr` has type `R`.
   - If `k` is dropped without being called, the suspended body frames unwind in LIFO order, running all registered `defer` cleanups.

### Examples

```keel
effect Console {
  fn read_line() -> String
  fn print(msg: String) -> Unit
}

effect Cancel[E] {
  fn cancel(err: E) -> Never
}

effect Yield[T] {
  fn yield(x: T) -> Unit
}

// 1. Mockable IO capability (pure / {}, even CTFE-eligible with scoped mut builder)
fn run_greeting(c: scoped Console) -> String / {} {
  let name = c.read_line()
  c.print("hi ${name}")
  name
}

// 2. Structured cancellation / abortive handler (LIFO defers, lexical tunneling)
fn parse_pos(c: scoped Cancel[String], n: Int) -> Int / {} {
  defer { trace("cleanup") }
  if n <= 0 { c.cancel("non-positive") }
  n
}

// 3. One-shot resumable generator (tail-resumptive fast path OR post-order/transform)
let sum = handle Yield[Int] with {
  ctl yield(x, k) => x + k(unit)
} { y =>
  y.yield(10)
  y.yield(20)
  y.yield(30)
  1
} // 61
```

## 3. Checker: Lexical Capability Passing & `scoped` / `Async` Interaction

An effect capability type `scoped Eff[Args] / E` lowers to a new variant of `check.types.ScopedView`:

```keel
ScopedView.SVEffCap(name: String, args: List[Ty], effs: EffRow)
```

- **Law 1 (Non-Escape)**: Because `SVEffCap` is a `ScopedView`, capabilities cannot be returned, stored in records/enums/tuples/lists/maps/classes, instantiate generic `[T]`, or be captured by escaping closures (`fn` / `=>`). Likewise, `k` in `ctl op(..., k)` is a `PScopedFn` and cannot escape its handler arm.
- **Law 2 (Exclusivity)**: Like `ByteSlice`, effect capabilities are read-only views (safe to pass or capture across `scoped fn` callbacks in the same lexical scope).
- **Law 3 (Synchronous-Only) & `Async` Interaction**: `SVEffCap` obeys existing `scoped` epoch tracking, forbidding any capability from remaining live across `await` or an effect-polymorphic call that may suspend (`E_SCOPED_ASYNC`). Note an important consequence: for a capability declared `scoped Eff / e` (`[e: Effect]`), `e` conservatively may suspend, so multi-call helpers use concrete rows (`scoped Eff` for `/ {}` or `scoped Eff / Mut`), while polymorphic helpers perform a single `e` operation. Handler arms may not perform `Async` (`E_EFFECT`), keeping effect handler delimitation strictly orthogonal to cooperative `Async` task scheduling.
- **Effect Soundness**:
  - `scoped Eff[Args]` defaults to `/ {}`; `scoped Eff[Args] / E` declares an explicit capability effect row (including effect-polymorphic `[e: Effect]`).
  - Calling `cap.op(...)` adds `cap`'s effect row `E` to the enclosing function's inferred effect row.
  - Inside `handle`, each arm's body effects are checked for absence of `Async` and propagated to the enclosing context; the inferred handler row `E_h` (union of all arm effects) must satisfy `E_h ⊆ E_cap` wherever `cap` is passed.
- **Completeness & Generativity**:
  - Every operation declared in `effect` must be handled exactly once (missing, duplicate, and unknown arms fail with `E_EXHAUSTIVE` / `E_DUPLICATE` / `E_FIELD`).
  - Non-effect types in `handle` fail with `E_TYPE`.
  - Nested `handle` blocks for the same effect type introduce **distinct** lexical capabilities (`c1` vs `c2`); performing `c1.op(...)` inside `c2`'s scope tunnels directly to `c1`'s handler without dynamic shadowing.

## 4. IR Lowering (3-Tier Strategy)

No new `IrTy` variant is required. Each `SVEffCap` binding or parameter flattens deterministically into `m` `TScopedFn` slots (one per operation in declaration order). Functions receiving `scoped Eff` are completely independent of how callers handle the effect.

### Tier 1: Direct Lexical Capability Passing (`fn` arms & tail-resumptive `ctl` arms)
- When a `ctl op(p..., k) => body` arm uses `k` **only** as a single tail call `k(v)` (not captured or otherwise referenced), it automatically takes the tail-resumptive fast path (Ma et al. 2024, §4.2) and lowers identically to `fn op(p...) => { ...; v }`.
- Emits only `ClosureMake` (`TScopedFn`) and `CallIndirect`.
- **Zero continuation capture, zero overhead, CTFE-eligible.**
- Works on **all** backends: IR Eval, Native/LLVM, WASM (`Wasm_vm` + Node V8), JVM, CLR.

### Tier 2: Abortive / Structured Cancellation Lowering (`ctl` without `k`)
- Used when no arm is non-tail-resumptive, and at least one arm is abortive (`ctl op(p...) => expr`).
- Allocates a fresh per-handler local `TCell[Option[(Int, ...)]]` (actually per-arm `TCell[Option[TupleOrVal]]`) inside the `handle` frame and installs `RecoverEnter`.
- Performing an abortive op stores the arm's arguments into that *exact* handler's `TCell` and raises `Panic("\u{0}__keel_eff_abort__")`.
- On unwind:
  - All intervening `defer` blocks run in LIFO order.
  - Non-matching `handle` blocks see their own `TCell` is `.None` and re-raise (exact lexical tunneling across nested same-effect handlers and recursion, pure `/ {}` with zero global state).
  - Unrelated user panics pass through untouched.
  - User `recover` blocks check for the internal abort sentinel when `eff_abort` is active and re-raise it so lexical abort cannot be swallowed accidentally.
- Works on **all** backends: IR Eval, Native/LLVM, WASM (`Wasm_vm` + Node V8), JVM, CLR.
- **Prototype caveat**: A production non-experimental version should replace the reserved NUL-prefixed sentinel with a dedicated frame-unwind tag so user `panic("\u{0}__keel_eff_abort__")` cannot collide.

### Tier 3: One-Shot Delimited Continuations (Non-Tail-Resumptive `ctl`)
- Adds two minimal SSA opcodes (leaving `EffResume` unnecessary because continuations reuse `CallIndirect`):
  - `EffPrompt(ops: Int)`: args `[body_fn, h_0, ..., h_{m-1}]`, where `body_fn: TScopedFn([TInt], R, effs)` receives a fresh runtime monotonic `prompt_tag: Int`. Installs a lexical prompt guard carrying `(prompt_tag, handlers)` and runs `body_fn(prompt_tag)`.
  - `EffPerform(op_idx: Int)`: args `[prompt_tag, arg_0, ..., arg_{a-1}]`, returns `OpRet`. Walks the active frame stack for the matching `prompt_tag`, slices all frames above it into a one-shot callable continuation `VCont(frames, used=false, prompt_tag)`, and invokes `h_{op_idx}(args..., cont)` on the prompt frame.
- Resuming `k(v)` via `CallIndirect`:
  - Checks `!cont.used` (panics `"continuation already resumed"` on second call), sets `cont.used = true`.
  - Re-installs the prompt guard `(prompt_tag, handlers)` on the resuming handler frame so subsequent performs inside the resumed body re-trap cleanly, pushes `cont.frames`, and delivers `v` as the result of `EffPerform`.
- Dropping an unresumed `cont` when the handler arm returns:
  - Unwinds `cont.frames` in LIFO order, executing all registered `defer` cleanups.
- Any function containing `EffPrompt` / `EffPerform` is treated conservatively as an optimization barrier by `ir_opt` / `ir_inline` / `ir_aegraph` / `ir_smt` / `ir_sroa` / `ir_licm` / `ir_opt_mut`.
- `KMI1` appends additive opcode tags for `EffPrompt` and `EffPerform` without altering existing tags.

## 5. Backend Execution Strategy & WasmFX Mapping

| Backend | Tier 1 (`fn` / tail `ctl`) | Tier 2 (abortive `ctl`) | Tier 3 (non-tail one-shot `ctl`) |
| --- | --- | --- | --- |
| **IR Eval** (`eval_machine.keel`) | Supported (+ CTFE) | Supported | **Supported** (frame splicing) |
| **WASM** (`wasm_runtime.keel` + `keel_wasm_host.mjs`) | Supported | Supported | **Supported** (WasmFX-modeled frame splicing inside `Wasm_abi v3`) |
| **Native/LLVM** (`llvm_emit.keel`) | Supported | Supported | Explicit compile error (preserves untouched `runtime/native/`) |
| **JVM / CLR** | Supported | Supported | Explicit compile error |

### Mapping to Native WasmFX (Phipps-Costin et al., OOPSLA 2023)

Inside `Wasm_abi.version = 3`, each Keel function is already compiled to a step function over a reified heap `Frame` (`pc`, `slots`, `guards`). Splicing those frames directly realizes WasmFX semantics without changing Wasm imports/exports or requiring experimental proposal flags:

| Keel IR / Host Operation | WasmFX Proposal Instruction |
| --- | --- |
| `EffPrompt` (`body_fn`, `handlers`) | `cont.new $ct` + `resume $ct (on $tag $h)` |
| `EffPerform(op_idx)` (`prompt_tag`, `args...`) | `suspend $tag` |
| `CallIndirect` on `VCont` | `resume $ct (on $tag $h)` |
| Dropping unresumed `VCont` (LIFO `defer`) | `resume_throw $ct $unwind` |
| Per-handler unique `prompt_tag` | Generative tag instance per `handle` |

A future native **LLVM** Tier 3 backend (`runtime/native/keel_eff.c`) can follow the exact same algorithm by splicing the singly linked `KeelFrame` chain on `rt->current_task->top` into a GC-rooted `KEEL_OBJ_CONT` object, leaving `keel_rt.h`, `keel_gc_core.{h,c}`, and `keel_cabi_check.{h,c}` untouched (requiring a coordinated `bootstrap/seeds/runtime_snapshot/` refresh outside this experimental branch).

## 6. Known Limitations of This Prototype

1. Native/LLVM, JVM, and CLR reject Tier 3 (non-tail-resumptive `ctl`) at compile time rather than modifying `runtime/native/` or breaking `LG-009` seed sync.
2. Tier 2 abortive tunneling relies on a reserved NUL-prefixed panic sentinel (`"\u{0}__keel_eff_abort__"`).
3. Continuations are strictly **one-shot** (matching WasmFX and OCaml 5); multi-shot handlers (`k(true) + k(false)`) panic on the second resume.
4. Effect declarations work in single-file mode and within individual modules (including `--emit-native` and `keel test`); cross-package `pub effect` `KSIG` persistence is deferred until the surface syntax leaves `[EXP]`.
5. Generic `effect` operations with per-operation type parameters (beyond effect-level `[T]`) are deferred.
