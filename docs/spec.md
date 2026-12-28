# Language Specification · Keel v1.2 (5-Axis Core)

This document specifies **Keel v1.2** (evolved from Core v0.3), a GC-first, statically typed, immutable-by-default programming language designed around five strictly orthogonal axes. Every core feature occupies one axis with zero overlapping mechanisms and uniform composition laws across all types.

See [docs/roadmap.md](roadmap.md) for staged implementation milestones and the v0.2.2 cherry-pick inventory, and [docs/invariants.md](invariants.md) for enforced architectural and complexity guards.

---

## 1. Orthogonality Laws & Core Axes

Every construct in Keel Core satisfies three invariants:

1. **One Mechanism per Axis (Zero Overlap).** No two core features solve the same problem.
2. **Total / Uniform Rules (Zero Container Asymmetry).** Every type rule applies uniformly across tuples and all `record`, `enum`, `List`, `Option`, `Result`, and `class` declarations.
3. **Minimal Axis Count (5 Axes).** Higher-level ergonomics and metaprogramming layer *above* Core without introducing new capability predicates or semantic exceptions.

| Axis | Single Responsibility | Core Primitives |
| --- | --- | --- |
| **1. Data & Scope** | Values vs shared identity vs stack-scoped exclusive access | Tuples, `record`, `enum`, `class`, `scoped` (`scoped mut T`, `ByteSlice`, `MutexGuard`, `scoped fn`) |
| **2. Capabilities** | Deep immutability & cross-task safety | Linear chain: `Data ⊂ Sendable ⊂ Any Type` |
| **3. Effects & Control** | Observable side effects, explicit suspension, errors, cleanup, continuation | `/ {IO, Async, Mut, e}`, `await`, `Result`/`Option`/`?`, `defer`, `panic`/`recover`, `use <-`, `\|>` |
| **4. Abstraction** | Modules, static polymorphism, explicit dispatch, trust boundaries | `pub`/`internal`, `[T]`, `interface`, `witness` (`using:`), `import extension`, `unsafe` |
| **5. Execution & Meta** | Pure compile-time values & single-lowering IR execution | Bounded `const` (CTFE), Semantic Verified IR → `{IR Eval, WASM, Native/LLVM}` |

---

## 2. Axis 1: Data, Mutability & Scoped Capabilities

### 2.1 First-Class Types (Uniform Storability)

Every first-class type can be stored freely in any tuple element, `record`, `enum`, `Option`, `Result`, `List`, `Map` value slot, or `class` field, returned from any function, and captured by any closure.

- **Primitives (`Data`)**: `Unit`, `Bool`, `Int` (signed 64-bit, checked overflow, `checked_*`/`wrapping_*`/`saturating_*`), `Float` (IEEE 754 64-bit), `Rune` (32-bit Unicode scalar `0x0..0x10FFFF` excluding surrogates), `String` (strictly validated immutable UTF-8), `Bytes` (raw immutable byte sequence), `Range` (`a..b`, `a..<b`), `Failure` (`primary: String`, `suppressed: List[String]`), `Never` (uninhabited bottom type with no values; `Data` and `Sendable` without inherent `Eq`/`Hashable`/`Show`; covariant subtype of every first-class type, including through `Option`, `Result`, tuples, and function returns; produced by `panic`, `return`, `break`, `continue`, and non-breaking `loop`).
- `String.rune_spans() -> List[(Rune, Int, Int)] / {}` returns one tuple per Unicode scalar, in order. The two integers are the zero-based, inclusive start and exclusive stop in UTF-8 bytes. An empty string yields an empty list.
- **Anonymous tuples** are immutable, ordered products of two or more first-class types. The type `(Int, String)` admits values such as `(42, "answer")`. Arity is part of the type. Projection starts at zero (`pair.0`), checks bounds statically, and chains (`nested.0.1`). Empty parentheses denote `Unit` and parentheses around one type or expression group it.
- **Nominal `record`** (immutable product type): shallowly immutable after construction or `build` exit. Positional construction `Config("localhost", 80)`, field read `c.port`, and non-empty functional update `c.copy(port = 443)`.
- **Nominal `enum`** (immutable algebraic sum type): zero-argument variants are values (`.None`, `Expr.Empty`); payload variants are callable constructors (`.Lit(1)`, `Expr.Lit`).
- **Immutable Collections**:
  - `List[T]` — indexed sequence for any first-class `T`. Its `get(index: Int) -> Option[T]` returns `.Some(element)` for `0 <= index < len` and `.None` otherwise. On `List[String]`, `join(sep: String) -> String / {}` places the separator between adjacent elements. An empty list yields `""` and a singleton yields its element.
  - `Set[K]` — insertion-ordered set for `K: Data` with inherent `Eq + Hashable`.
  - `Map[K, V]` — insertion-ordered map for `K: Data` (inherent `Eq + Hashable`) and any first-class `V`. Its `entries()` method returns `List[(K, V)]` in insertion order.
- **Restricted `class`** (shared mutable reference type, final, non-inheriting):
  - Fields are immutable unless marked `mut`.
  - Writing any `mut` field **always** requires `/ Mut`.
  - Identity equality uses `ref_eq(a, b) -> Bool` (never `==`).
  - `class` is thread-confined (neither `Data` nor `Sendable`).
  - Shared mutable collections `MutList[T]`, `MutSet[K]`, `MutMap[K, V]` behave identically to `class` (`/ Mut` writes, `ref_eq`, `.snapshot()` to immutable value, fail-fast iteration guard).

Immutable collections, their thread-confined mutable counterparts, and their `scoped mut` builders support the same pure queries (`/ {}`). Lists support `get(index)`. Sets support `contains(key) -> Bool`. Maps support `get(key) -> Option[V]`, `contains(key) -> Bool`, and `entries() -> List[(K, V)]`. The entries list preserves the pairs and insertion order at the time of the call.

### 2.2 Second-Class `scoped` Handles

Keel Core unifies local mutable builders, borrowed views, and non-escaping callbacks under one mechanism: **`scoped`**:

1. **`scoped mut T`** — exclusive mutable builder for an immutable value type `T` (`record`, `List[E]`, `Set[K]`, `Map[K, V]`, `Bytes`), created by a `build` scope and frozen in O(1) to `T` upon block exit:
   - `Config.build(base) { b => b.port = 8080 }`
   - `List[Int].build { b => b.push(1); b.push(2) }`
   - `Bytes.build { b => b.push_string("KL"); b.push_byte(1) }`
2. **`scoped` views** — `scoped ByteSlice` (from `bytes.with_slice(range)` or `buf.with_slice(range)`), `scoped MutexGuard[S]` (from `lock.with_lock`), and `scoped HashState` (passed to `Hashable.hash`).
3. **`scoped fn(T1, ...) -> R [/ E]`** — non-escaping callback parameter allowed to capture `scoped` handles and lexical `let mut` bindings.

### 2.3 The Three Uniform Laws of `scoped`

1. **Non-Escape Law.** A `scoped` handle may appear **only** as a local binding introduced by a `build`/`with_*` scope or as a function parameter (`b: scoped mut Bytes`). It cannot be returned, stored in any first-class aggregate (tuple, `record`, `enum`, `Option`, `Result`, `List`, `Map`, `class`), instantiate a generic type parameter `[T]`, or be captured by an escaping callable (`fn` or `=>`).
2. **Exclusivity Law (Single Active Use).** While a `scoped mut` binding `b` is active in a call (`f(b, ...)`, `b.with_slice { ... }`, `b.for_each { ... }`), `b` cannot be simultaneously passed as another argument or captured by any callback argument in that same call. Read-only `scoped` views (`ByteSlice`) may be shared freely within their lexical scope.
3. **Synchronous-Only Law.** No `scoped` binding (nor any `let mut` captured by a `scoped fn`) may remain live across an `await` or an effect-polymorphic call whose effect variable may suspend.

Mutating a `scoped mut T` builder or a lexical `let mut` variable does **not** require ambient `/ Mut`: Law 1 forbids the builder from escaping its `build` block and Law 2 forbids external aliases, so the mutation stays strictly private to the call stack and keeps the enclosing function pure (`/ {}`) and CTFE-eligible.

---

## 3. Axis 2: Capability Lattice & Concurrency

Keel Core has **two** capability predicates forming a strict linear chain: `Data ⊂ Sendable ⊂ Any Type`.

| Type | `Data` | `Sendable` |
| --- | --- | --- |
| Primitives (`Unit`, `Bool`, `Int`, `Float`, `Rune`, `String`, `Bytes`, `Range`, `Failure`, `Never`) | Yes | Yes |
| tuple / `record` / `enum` / `Option` / `Result` / `List` | Yes iff all field/element types are `Data` | Yes iff all field/element types are `Sendable` |
| `Set[K]` (`K: Data` always) | Yes | Yes |
| `Map[K, V]` (`K: Data` always) | Yes iff `V: Data` | Yes iff `V: Sendable` |
| `Atomic[Int\|Bool]`, `Mutex[S: Sendable]`, `Channel[T: Sendable]`, `Task[T: Sendable]` | No | Yes |
| `Sendable fn(A...) -> R [/ E]` (captures only `Sendable`) | No | Yes |
| `class`, `MutList`, `MutSet`, `MutMap`, plain `fn(...)` | No | No |
| `scoped ...` | N/A (not first-class) | N/A (not first-class) |

- Every `Data` type is automatically `Sendable`.
- Generic type parameters `[T]` default to Any Type; bounds are `[T: Sendable]` or `[T: Data]`.
- Internal functions infer `Data`/`Sendable` obligations; `pub` declarations and `interface` methods declare them explicitly.

### Concurrency Primitives

- **`Atomic[Int]` / `Atomic[Bool]`**: `SeqCst` atomic operations (`.load()`, `.store(v)` `/ Mut`, `.compare_exchange(...)` `/ Mut`, `.fetch_add(d)` `/ Mut`).
- **`Mutex[S]` (`S: Sendable`)**: owning lock with `.with_lock { g => ... }` passing `g: scoped MutexGuard[S]` (`.get() -> S`, `.set(v: S)`). Panic inside `.with_lock` poisons the lock; locks cannot span `await` (Law 3).
- **`Channel[T]` (`T: Sendable`)**: async message channel (`.send(v)` `/ Async`, `.recv() -> Option[T]` `/ Async`, `.close()` `/ Mut`).
- **`Task[T]` (`T: Sendable`)**: created by `async.spawn { ... }` (captures only `Sendable`, returns `Task[T]` `/ Async`). Supports `.join() -> Result[T, Failure] / Async` and `.cancel()`. Structured concurrency via `async.scope { s => ... }` cancels and drains child tasks in LIFO order on exit or panic.
- **Deterministic Data Parallelism (`par`)**:
  - `par.map(xs: List[T], f: Sendable fn(T) -> R / {}) -> List[R] / {}` where `T: Data, R: Data`.
  - `par.reduce(xs: List[T], op: Sendable fn(T, T) -> T / {}) -> Option[T] / {}` where `T: Data` (canonical binary-tree bracket `split_at(len / 2)`).
  - For a compiler pipeline, parse and resolve each module sequentially with local `/ Mut` state. Pass immutable `Data` ASTs and diagnostics to `par.map`, where a pure callback can fold the AST and emit code for each module.

---

## 4. Axis 3: Effects, Errors & Structured Control Flow

### 4.1 Single Effect System & Explicit `await`

- Effects form a finite row `/ E` where `E ⊆ {IO, Async, Mut} ∪ {effect vars}`.
- Package-internal (`internal`) functions infer their effect row; `pub` declarations and `interface` methods declare an explicit upper bound (`/ {}` for pure).
- **Semantics of `/ {}` (pure effect row)**: `/ {}` excludes `IO`, `Async`, and shared `Mut` writes (while permitting local `let mut` bindings and `scoped mut` builders that do not escape). It does **not** guarantee independence from mutable `class` or mutable-container inputs (reading a mutable field or container is `/ {}`; see `INV-011`), termination, or panic-freedom; Core intentionally excludes `Panic` and `Total` effect tags. Determinism for `const` CTFE and data-parallel `par.map` / `par.reduce` is enforced orthogonally by combining `/ {}` with `Data` / `Sendable` capability constraints (which exclude mutable `class` and mutable-container inputs) and bounded CTFE budgets (§3, §6).
- Effect polymorphism uses `[e: Effect]` binders; callback subtyping allows a smaller effect row where a larger row is expected.
- Creating a closure `() => trace("x")` is pure (`/ {}`); invoking it accounts for `/ IO`.
- **Explicit `await` for `/ Async`**: `/ Async` functions return plain `T` (never `Future`/`Promise` wrappers). Every expression whose resolved effect row concretely contains `Async` **must** be marked with `await expr` (one `await` covers its sub-expression; `await` on a non-`Async` expression is a compile error). Inside `[e: Effect]` combinators, `e` does not require `await` when `Async` is not concretely present, while Law 3 still conservatively forbids holding any `scoped` handle across an `e`-effectful call.

Host file and stream operations require `/ IO`:

- `io.read_file(path: String) -> Result[String, String] / IO` reads the entire file as strict UTF-8, preserving all bytes including a BOM and line endings. Errors are `"missing"` for a nonexistent file, `"denied"` for a permission failure, `"invalid UTF-8"` for malformed text, and `"io error"` for other I/O failures.
- `io.write_file(path: String, text: String) -> Result[Unit, String] / IO` creates or truncates the file and writes the exact UTF-8 bytes. It returns `.Ok(unit)`, `.Err("denied")`, or `.Err("io error")`.
- `io.println(msg: String) -> Result[Unit, String] / IO` and `io.eprintln(msg: String) -> Result[Unit, String] / IO` write exact UTF-8 bytes followed by one LF byte (`0x0A`) to `stdout` / `stderr` and flush, returning `.Ok(unit)` or `.Err("io error")`. Differential/JSON harnesses and the browser Playground capture ordered `["stdout" | "stderr", text]` output events separately from `trace`.
- `io.read_stdin() -> Result[String, String] / IO` reads remaining standard input to EOF as strict UTF-8, preserving BOM and CRLF/LF bytes; subsequent calls after EOF return `.Ok("")`, invalid UTF-8 returns `.Err("invalid UTF-8")`, and unavailable hosts return `.Err("io error")`.
- `io.get_env(name: String) -> Result[Option[String], String] / IO` reads a single host environment variable without mutating state (distinguishing unset `.Ok(.None)` from empty `.Ok(.Some(""))`, hiding reserved `KEEL_RT_*` variables, and returning `.Err("invalid UTF-8")` for non-UTF-8 values); `io.current_dir() -> Result[String, String] / IO` returns the current working directory.
- `io.read_dir(path: String) -> Result[List[String], String] / IO` lists directory basenames excluding `.` and `..`, sorted lexicographically by UTF-8 bytes; `io.create_dir(path)` creates a single directory; `io.remove_dir(path)` removes an empty directory; `io.remove_file(path)` removes a single file or symlink; `io.rename(src, dst)` performs a same-filesystem rename; `io.metadata(path) -> Result[(String, Int), String] / IO` queries `lstat` (without following symlinks) returning `(kind, byte_size)` where `kind` is `"file"`, `"dir"`, `"symlink"`, or `"other"`. All return canonical error tags (`"missing"`, `"denied"`, `"exists"`, `"not a directory"`, `"not empty"`, `"invalid UTF-8"`, `"io error"`).
- `io.run(program: String, args: List[String]) -> Result[(Int, Bytes, Bytes), String] / IO` executes `program` synchronously without invoking a shell (`argv`-only), with closed `stdin`, a child environment excluding reserved `KEEL_RT_*` variables, and raw `Bytes` capture of `stdout`/`stderr` capped at 16 MiB per stream (exceeding the cap returns `.Err("io error")`). Non-zero exit codes return `.Ok((code, stdout, stderr))`; spawn failures return `.Err("missing" | "denied" | "io error")`.
- Binary/atomic file, process metadata, full subprocess control, framed binary stdio, and scoped advisory lock operations (v0.6c):
  - `io.read_file_bytes(path: String) -> Result[Bytes, String] / IO`, `io.write_file_bytes(path: String, data: Bytes) -> Result[Unit, String] / IO`, `io.create_file_excl(path: String, data: Bytes) -> Result[Unit, String] / IO` (atomic `O_CREAT | O_EXCL` / `CREATE_NEW`, returning `.Err("exists")` on collision), and `io.realpath(path: String) -> Result[String, String] / IO`.
  - `io.executable_path() -> Result[String, String] / IO`, `io.platform() -> (String, String) / IO` (`("linux"|"macos"|"windows", "x86_64"|"arm64"|"wasm32")`), `io.pid() -> Int / IO`, `io.monotonic_ns() -> Int / IO`, and `io.all_env() -> Result[List[(String, String)], String] / IO` (excluding `KEEL_RT_*`, sorted by key UTF-8 bytes).
  - `io.run_with(program: String, args: List[String], stdin: Bytes, env_overrides: List[(String, Option[String])], cwd: Option[String], timeout_ms: Int) -> Result[(Int, Bytes, Bytes), String] / IO` (shell-free, `KEEL_RT_*` stripped, multiplexed stdin/stdout/stderr with 16 MiB per-stream cap, process-tree termination returning `.Err("timeout")` when `timeout_ms > 0` expires).
  - `io.read_stdin_line() -> Result[Option[String], String] / IO` (binary mode up to `\n`, stripping `\r\n` or `\n`, `.Ok(.None)` on clean EOF, `.Err("invalid UTF-8")` on malformed UTF-8), `io.read_stdin_bytes(count: Int) -> Result[Bytes, String] / IO` (exact binary byte count or shorter on EOF, shared byte buffer with `read_stdin_line`, negative count -> `.Err("io error")`), and `io.write_stdout_bytes(data: Bytes) -> Result[Unit, String] / IO` (binary write + immediate flush).
  - `io.with_file_lock[T, e: Effect](path: String, body: scoped fn() -> T / e) -> Result[T, String] / {IO, e}` acquires an exclusive advisory lock (`flock(2)` on POSIX, `LockFileEx` on Windows), lowers via `defer` so normal exit, `?`, and panics deterministically unlock without exposing raw descriptors, and statically forbids `await`/suspending effects inside `body` (`scoped` Law 3, `E_SCOPED_ASYNC`).

Hosts without filesystem or OS process access, including the browser Playground, return `.Err("io error")` for file, directory, environment, and process operations.

Non-blocking async networking and monotonic timers are strictly separated from blocking `/ IO` under the `net.*` namespace:

- Suspendable operations (`net.tcp_listen`, `net.tcp_accept`, `net.tcp_connect`, `net.tcp_read`, `net.tcp_write`, `net.sleep_ms`) carry `/ {IO, Async}`, require explicit `await` (`E_MISSING_AWAIT`), are forbidden inside synchronous `defer` / `Mutex.with_lock` scopes (`E_SCOPED_ASYNC`) and `const` CTFE, operate on generation-tagged opaque handles (never raw OS file descriptors), and back onto native OS reactors (`kqueue` on macOS/BSD, `epoll` on Linux, `IOCP` on Windows) and `Unix.select` + kernel monotonic clocks in IR Eval.
- Synchronous non-blocking socket lifecycle controls (`net.close`, `net.shutdown_write`, `net.local_addr`, `net.peer_addr`, `net.tcp_set_nodelay`) carry `/ IO` so cleanup works deterministically inside `defer { ... }` blocks on normal exit, `?`, panic, and `Async` cancellation.
- WASM/browser hosts return `.Err("unsupported")` cleanly for all `net.*` operations without modifying WASM ABI v3. Bundled `std` re-exports `std.net` (`TcpListener`, `TcpStream`, `sleep_ms`) and `std.http` (HTTP/1.1 parser/serializer, worker-pool keep-alive server, async client).

### 4.2 Errors & Deterministic Cleanup

- **Expected failure**: pure `Option[T]` and `Result[T, E]`. Postfix `?` unwraps or returns early to the nearest lexical `fn` or closure (`if`/`match`/plain `{}` are transparent).
- **Unrecoverable failure**: `panic(msg)` returns `Never` and unwinds; `recover { body }` returns `Result[T, Failure]`.
- **LIFO cleanup**: `defer { ... }` registers a synchronous cleanup block in the current lexical frame (function, closure, block, or loop iteration). Registered `defer`s run once in LIFO order on normal exit, `?`, `return`, `break`, `continue`, `panic`, or `Async` cancellation. Secondary panics inside `defer` append to `Failure.suppressed`.

### 4.3 Control Flow, Captures & Continuation

- **Bindings & loops**: `let x = e`, `let mut x = e` (`x = rhs`), `while cond { ... }`, `loop { ... }`, `break [expr]`, `continue`, `return [expr]`.
- An inferred function result combines all reachable explicit `return expr` types with the type of normal fallthrough (impossible-arm `return`s and `?` remain compatibility-checked against the inferred result without widening it). A bare `return`, an empty block, or a block ending in a declaration contributes `Unit`. All non-`Never` results must agree. A body that only diverges yields `Never`.
- **Tuple patterns** bind immutable components with `let (key, value) = pair`. A binding pattern must cover every value of the initializer’s type. In a match, unguarded arms must together cover every combination of components.
- **Branching & match**: `if cond { ... } else { ... }`, exhaustive `match scrutinee { pat [if guard] => expr }`. Exhaustiveness (in both `match` and `let` patterns) is structural over inhabited values: `Never`, products (tuples or accessible `record`s) with an uninhabited component, and sums (`Result` or accessible `enum`s) whose variants all have an uninhabited payload are uninhabited; constructors with an uninhabited payload (such as `.Err(_)` on `Result[T, Never]` or `.Some(_)` on `Option[Never]`) may be omitted without `E_EXHAUSTIVE`, and explicitly written impossible arms are excluded from reachable joins and guard tracking while still being typechecked. Cycles alone cannot establish emptiness (self-referential types without an empty base remain conservatively inhabited, while independent empty components propagate through cycles within a conservative finite-state solver budget), and generic type parameters `[T]`, `Any`, and `opaque` nominals outside their defining module are conservatively treated as inhabited. An exhaustive empty `match v {}` on an uninhabited value yields `Never`; only `Never` itself is a bottom subtype (nominal uninhabited types such as `enum Void {}` do not implicitly coerce to arbitrary types—use `match v {}`). Soundness of structural uninhabitedness, the `Never`-only bottom boundary, Maranget exhaustiveness, opacity encapsulation, impossible-arm unreachability, and suspending-guard disjoint epochs is mechanized in `proofs/fv1/never_exhaustiveness.v`.
- **Local functions & unified capture law**: block-scoped `fn name[...](...) -> R { ... }` supports mutual recursion among sibling local `fn`s; anonymous closures use `(x, y) => expr` or trailing blocks `{ x => ... }`. **Both** local `fn` and escaping lambdas obey one capture law:
  - May capture any immutable first-class `let` binding (mutating a captured `class` propagates `/ Mut`; `Sendable fn` restricts captures to `Sendable`).
  - Forbidden from capturing `let mut` bindings or `scoped` handles (only `scoped fn` parameters may capture those, subject to Laws 2 & 3).
- **Single continuation form (`use <-`)**: `use x <- f(a); rest` desugars purely to `f(a) { x => rest }`. Paired with trailing blocks and left-to-right piping `a |> f(b)`.
- The prelude enum `Bounce[T]` has cases `Done(value: T)` and `More(step: fn() -> Bounce[T] / {})`. The pure function `trampoline[T](initial: Bounce[T]) -> T / {}` calls one step per iteration until it reaches `Done`. Mutually recursive functions can return a thunk for the next call and use constant call depth. The plain closure in `More` excludes both capabilities for every first-class `T`.
- **Recursion & stack policy**: direct and mutual recursion are supported (expanding polymorphic recursion—cycles growing any type parameter inside a constructor or higher-order type—is rejected; finite non-expanding type-changing calls such as parameter permutation or closed specialization are supported and consume a new frame); direct self-tail calls with frame-compatible arguments and without active `defer`/`recover`/`scoped` guards lower to O(1) stack loops; non-tail stack exhaustion panics deterministically with `"stack overflow"` under a runtime/sandbox depth policy rather than a fixed 256-frame semantic limit.

---

## 5. Axis 4: Modules, Polymorphism & Explicit Evidence

- **Packages, `pub import` re-exports & visibility**: `package name version "1.0.0"`, optional `module path.sub`, header `import` and `pub import` declarations. Default visibility is `internal`; cross-package items require `pub` with explicit types, capability bounds, effects, and `unsafe` obligations. Nominal identity is `(package, version, module, name)`. Header-only `pub import module ... [as alias]` and `pub import package ... [module ...] [as alias]` forward the target module's public surface as a qualified submodule namespace transitively (`std.fs.read_dir`, `a.b.c.Type`) while preserving original canonical `Symbol.symbol_key` identity and keeping `internal` items private (`E_PRIVATE`); `pub import extension` and block-scoped `pub import` are rejected (`E_PARSE`), and alias or declaration collisions fail (`E_DUPLICATE`).
- **Package manifests, Git dependencies, `keel.lock` & multi-file modules**: Each package root has a `keel.toml` with `[package]` `name` and `version`, optional dotted `entry` (default `"main"`), `lib` (default `"lib"`), and `src_dir` (default `"src"`), plus `[dependencies]` tables specifying exactly one source: local `{ path = "..." }`, compiler-bundled `{ builtin = "std" }` (resolved deterministically from `KEEL_STD_DIR` or toolchain-relative `std/keel.toml`, with no implicit imports or CWD search), or Git `{ git = "https://...", (rev|tag|branch|version) = "...", [subdir = "..."] }` (HTTPS-only in production; SemVer 2.0.0 ranges `^`, `~`, `>=`/`<=`/`>`/`<`/`=` with comma intersections and strict prerelease opt-in). Deterministic highest-compatible-first backtracking selects at most one version per canonical `(normalized_url, subdir)` source (`E_DEP_CONFLICT` on incompatibility, `E_DEP_AMBIGUOUS_TAG` on colliding release tags) and pins the complete transitive DAG in canonical `keel.lock` (`format = 1`, `BLAKE256` `manifest_digest` and `content_digest`). Remote Git trees materialize directly from Git objects (no checkout hooks/filters, rejecting symlinks, submodules, escaping paths, and case collisions) into `${KEEL_HOME:-~/.keel}/cache/git/`. Pure path/builtin workspaces require no lockfile; Git workspaces use explicit `keel --project PATH --lock|--fetch|--update` and read-only `--locked`/`--offline`/`--frozen` builds. Within a package, `module a.b` maps 1-to-1 to `<src_dir>/a/b.keel`. Dependency paths resolve relative to the declaring package (remote path dependencies are contained inside their repository tree); the complete manifest dependency graph must be acyclic (`E_IMPORT_CYCLE`) and distinct package roots cannot claim the same `(name, version)` (`E_DUP_PACKAGE`). Compilation loads the dependency-first module closure reachable from `entry` (executables) or `lib` (`import package dep`), including imports nested in statement blocks. `internal` items are visible across modules in the same package and rejected across packages (`E_PRIVATE`); `pub` signatures cannot leak `internal` types (`E_PRIVATE`), while transitive `pub` nominal metadata travels in `pub_sig` so downstream consumers can infer, pass, and call inherent `pub` methods without re-importing the defining package. Every declaration lowers to a canonical `Symbol.symbol_key ~package ~version ~path ~local` via per-module `Ir_link` sealing, with CTFE `const` initialization ordered deterministically in topological module order and source declaration order within each module.
- A package-internal or local function may omit `-> R`. Every `pub` function, interface method, witness method, and function declaring its own type or effect parameters requires `-> R`. A method on a generic owner can use its owner’s bound parameters in its inferred result. Calls and function-value references can resolve forward declarations. Every recursive result dependency cycle needs an explicit result on at least one member. For example, `fn a() -> Int = b()` allows `fn b() = a()`.
- **Contextual `opaque` nominal types (`[pub|internal] opaque record|class|enum`)**: `opaque` is a contextual modifier valid solely before `record`, `class`, or `enum` (preserving ordinary identifiers such as `fn opaque`). Outside the defining module (including sibling modules in the same package and downstream packages), all representation-accessing operations fail with `E_OPAQUE`: construction, qualified and bare `.Variant` construction, first-class enum variant constructors, `Record.build`, field read/write, `.copy(...)`, `match`/`let` and nested constructor destructuring, and uninhabited-type assumptions (`E_EXHAUSTIVE`). Non-representation operations—naming the type, calling `pub` inherent/extension/witness methods, wildcard/variable matches, `ref_eq` on `opaque class`, and Option A uniform `Data`/`Sendable` derivation plus structural `==`/`!=` (via compiler-private `SigNominal` metadata; explicit inherent `Eq + Hashable` still required for `Set`/`Map`)—remain uniform. `opaque` is a pure source-level access gate that erases identically to the underlying nominal type (proved in `proofs/fv1/`).
- **Nominal `interface` (0..N type params)**:
  - At most one inherent conformance per interface per nominal type (`Self -> iface_args`).
  - Standalone `witness W[T] : I[A] for S` selected explicitly via `using:`.
  - Constraints use `using w: I[A] for S` (shorthand `using w: I[S]` for 0-arg interfaces), `where`, and `constraint` aliases. Omitted evidence resolves lexical or inherent conformance; ambiguity fails `E_AMBIGUOUS`.
- **Lexical extensions**: `extension Bundle[T] for Type { ... }` is inactive until explicitly imported via `import extension Bundle.*` or `import extension Bundle.member`.
- **Equality & hashing**:
  - `==` / `!=` is non-overridable structural value equality on all `Data` types (IEEE 754 for `Float`).
  - `Eq` and `Hashable` (`hash(self, state: scoped HashState) -> Unit / {}`) are prelude interfaces; `Float` intentionally omits inherent `Eq`/`Hashable`.
  - `Set[K]` and `Map[K, V]` always use canonical inherent `Eq + Hashable` on `K: Data` so value equality depends purely on entries.
- **Trust boundary (`unsafe`)**: strictly lexical `unsafe { ... }` authorizes direct calls to `unsafe fn` / unsafe interface requirements without relaxing any type, effect, capability, exclusivity, or `scoped` check. Unsafe callables cannot be passed as first-class values without an explicit safe wrapper.

The prelude interface `Show` requires `fn show(self) -> String / {}`. Interpolation resolves this requirement using the same inherent conformance or lexical witness as a generic `using s: Show[T]` parameter. Built-in implementations return the string itself, decimal `Int`, the same IEEE-754 representation as `Float.to_string()`, lowercase `Bool`, the single UTF-8 scalar for `Rune`, or `"unit"`. Both `Bool` and `Rune` also expose pure `to_string()` methods.

### 5.3 Anonymous Tuple Equality and Dispatch

Two values of the same tuple type support `==` and `!=` exactly when every element type supports structural equality. A tuple has inherent `Eq + Hashable` exactly when every element has both. For example, `(Int, Float)` supports equality, while `(Int, String)` also qualifies as a collection key. Tuple types have no width subtyping, named members, or `.copy(...)` updates. A tuple cannot be the target of a witness or extension.

---

## 6. Axis 5: Execution, CTFE & Post-Core Layering

- **Bounded CTFE `const`**: `[pub] const NAME [: Type] = expr` evaluates pure (`/ {}`) `Data` expressions under a 10,000-step budget and a 64-frame call-depth budget per initializer. Pure `build` blocks are permitted. An uncaught panic or exhausted budget produces `E_CTFE`.
- **Single-Lowering Semantic Pipeline**:
  `Source -> Lexer -> Parser -> Desugar (use <-, |>) -> Checker -> Semantic Verified IR (.kir) -> [Verified Pure / {} IR Optimizer (Ir_opt -> Ir_validate.verify)] -> {IR Eval / CTFE, WASM, Native/LLVM}`.
- **Self-hosted compiler commands (`compiler/`)**. The self-hosted binary built from `compiler/` supports `--syntax-dump`, `--check-single`, `--check-project`, `--batch`, `--dump-ir`, `--dump-ir-json`, `--dump-api-json`, `--validate-ir`, `--kmi-roundtrip`, `--kmi-validate-bytes`, `--run-eval [--json] (--file PATH | --project DIR) [--entry NAME] [--max-call-depth N]`, `--emit-jvm OUT.jar | --run-jvm`, `--emit-clr OUT.exe | --run-clr`, `-j N | --jobs N`, and `--emit-llvm OUT.ll | --emit-native OUT [--runtime-dir DIR]` with `--target native|wasm32-wasip1` (emitting `@main` for 64-bit native and `target triple = "wasm32-wasip1"` + `@__main_argc_argv` for WASI). Validation returns JSON with `ok` and either a lowercase BLAKE2b-256 digest of the canonical UTF-8 dump (LF endings) or an error. Stage 0 uses the same canonical text and its own legacy `Digest.string` hash.
- **Read-only JSON export contract (`keel.api.v1`, `keel.ir.v1`) & KMI1 inspection**. `--dump-api-json` exports deterministic `keel.api.v1` JSON combining `public_api` (derived from `PubSig` + `Sig_fingerprint` v2 digests, redacting fields/cases of `opaque` nominals while exposing strictly additive `is_data`, `is_sendable`, `structural_eq`, and canonical `identity` summaries plus structured `type_ast`/`ret_ast`/`target_ast`/`subject_ast`/`args_ast` trees alongside formatted display strings; external structural `==`/`!=` on `opaque` nominals retains Option A uniformity), checked-AST `unsafe_inventory` (`unsafe_fn_decl`/`unsafe_block`/`unsafe_call`) and resolved `call_graph` (flagging `unknown_reachability` on indirect/witness calls) snapshotted on `CheckedModule`, exhaustive `owner_sites` (`Construct`/`Variant`/`Copy`/`BuilderFreeze`/`FieldSet`) from pre-opt linked `Verified` IR, per-function pre/post-opt canonical IR BLAKE2b-256 `impl_digests`, and `opt_verification` records (populated when `--verify-opt` runs). Out-of-core package `packages/keel_contract` consumes `keel.api.v1` and lossless `keel.ir.v1` (`--dump-ir-json`, explicitly tagged `"ir_status": "verified"` for verified `--file`/`--project` programs and `"ir_status": "unchecked"` for raw `--kmi PATH` inspection) to enforce `.pyi`/`.mli`-style interface/dirty-boundary contracts and Z3-backed `opaque` legal-representation invariants without adding compiler layers or Core/`std` syntax. `--kmi-roundtrip PATH` accepts binary or hexadecimal input and prints the re-encoded hex; `--kmi-validate-bytes HEX_OR_FILE` checks the decoded fragment as a library with no injected prelude. JSON encodes integer literals as decimal strings, floats as hexadecimal IEEE-754 bits and bytes as hexadecimal strings.
- **Verified Pure `/ {}` IR Optimizations (`Ir_opt` & `Ir_smt`)**: Intraprocedural SSA optimizations apply strictly to pure functions (`effects = []`, `eff_params = []`, `declared = None | Some []`) and always re-seal through `Ir_validate.verify`, preserving bit-exact `Int64` and IEEE-754 `Float64` (`-0.0`, `NaN`) values alongside exact panic conditions, canonical tags, and source spans (`at`). Non-debug compilation enables pure IR optimization by default (`-g`/`--debug` and `--dump-ir` default to unoptimized IR; `--opt`, `--no-opt`, and Z3 SMT-LIB2 translation validation `--verify-opt` provide explicit control; the opt-in `--opt-egraph` adds an acyclic e-graph pass over pure SSA DAGs, see `INV-059`). `.kmi` fragments remain unoptimized so `KMI1` wire compatibility is untouched while incremental `.o` keys isolate optimized vs unoptimized machine code.
- **WASM execution** uses one standard WASM 1.0 step function per verified IR function. Each step accepts an `i32` frame handle and returns an `i32` status (0 done, 1 suspended, 2 panicked). The host reads module metadata from linear memory, initializes constants under the CTFE limits, then runs the entry function. Both hosts preserve the reference evaluator’s value formatting, trace order and failure locations.
- **Native/LLVM AOT execution** compiles each verified IR function into an opaque-pointer LLVM IR function (`@keel_fn_<id>` in monolithic mode or `dso_local` `@keel_step_<H>` with per-module immutable relocation vectors `@keel_reloc_<H>` and freshly generated `link_glue.ll` in incremental project builds) with static module tables (`@keel_module`), inline scalar/branch/tail-loop lowering, and direct calls into a C11 generational-GC runtime (`runtime/native/`: bump-pointer nursery, Cheney copying minor GC, write-barrier remembered set, old-gen mark-sweep, exact frame/task root scanning, and deterministic cooperative async scheduler). Opt-in `-g`/`--debug` emits LLVM DWARF 4 `FullDebug` line/file/subprogram metadata (`!dbg`, default `-O0`, debug-isolated cache keys, and Darwin `dsymutil` `.dSYM` bundles) with zero default/release IR drift. Project native builds (`--project` with `--emit-native` or `--run-native`) use a content-addressed `.kmi`/`.o`/runtime `.o` cache under `${KEEL_BUILD_CACHE:-${KEEL_HOME:-~/.keel}/cache/build/v1}` by default (controllable via `--build-cache PATH`, `--no-cache`, `KEEL_BUILD_CACHE=0`, and strictly read-only under `--frozen`) while always running full project checking and whole-program IR verification. Compiled native binaries preserve exact value formatting, trace order, CTFE limits, and panic/suppressed locations across all engines (`IR Eval == Wasm_vm == V8 == Monolithic Native == Incremental Native`).
- **Executable entrypoint (`main`) & runtime harness isolation**:
  - Permitted executable signatures are `fn main() -> R / E` and `fn main(args: List[String]) -> R / E` (non-generic, no `using` parameters, `E ⊆ {IO, Async, Mut}` with no unresolved effect variables; invalid signatures fail `E_MAIN_SIG`).
  - `args` contains only user CLI arguments (`argv[1..argc-1]`, excluding `argv[0]`) across all four engines (`IR Eval`, `Wasm_vm`, `V8`, `Native/LLVM`). The native C runtime strictly validates `argv[1..argc-1]` as UTF-8 before constructing `List[String]` (printing a diagnostic to `stderr` and exiting `2` on invalid UTF-8).
  - In CLI / executable modes (`--project`, `--emit-native`), `R` must be `Unit` (exit `0`), `Int` (`0` exits `0`, non-zero exits `b = code & 0xFF; if b = 0 then 1 else b` while JSON/eval preserves full 64-bit `Int`), or `Result[Unit, String]` (`.Ok(())` exits `0`; `.Err(msg)` writes `msg ^ "\n"` to `stderr` and exits `1` without a panic trace). Uncaught `panic` prints formatted `Failure` (with bounded Keel call-stack backtrace unless `KEEL_RT_BACKTRACE=0`) to `stderr` and exits `1`. Value/expression/Playground modes (`-e`, `--file` without `--emit-native`) preserve arbitrary first-class return types `R`.
  - Native runtime options live strictly in reserved `KEEL_RT_*` environment variables (`KEEL_RT_JSON`, `KEEL_RT_GC_STATS`, `KEEL_RT_ENTRY`, `KEEL_RT_MAX_CALL_DEPTH`, `KEEL_RT_BACKTRACE`, `KEEL_RT_PROFILE`, `KEEL_RT_PROFILE_FORMAT`, `KEEL_RT_PROFILE_METRIC`, `KEEL_RT_PROFILE_MAX_EVENTS`) so user CLI flags (`--json`, `--entry`, etc.) never collide with runtime options. Optional GC policy controls live in `KEEL_GC_POLICY=generational|arena` (default `generational`) and `KEEL_GC_ARENA_MAX_BYTES` (soft cap for opt-in monotonic bump-chunk arena; `KEEL_GC_STRESS=1` always forces generational GC). `KEEL_RT_PROFILE=<path|-|fd:N>` records low-overhead Chrome Trace JSON, Brendan Gregg folded stacks (nanoseconds or allocation bytes/objects), or `keel.profile.v1` JSON summaries including disjoint minor/major GC pauses and peak heap stats. CLI `--project PATH` and `-- <args...>` passthrough work identically across IR eval, `--run-wasm`, and `--run-native`.
- **Cross-Platform Library Interop (`keel_cabi_v1`, Fat Binaries & WASM ESM)**:
  - Library compilation resolves the library root (`lib` in `keel.toml` for `--project`, or single file for `--file`/`-e`) without requiring `fn main()`, and exports eligible monomorphic, non-`unsafe` root `pub fn` declarations whose parameters are FFI scalars/buffers (`Bool`, `Int`, `Float`, `Rune`, `String`, `Bytes`) and whose returns are `Unit`, FFI scalars/buffers, or `Result[T, String]` (`compiler/ir/ir_export.keel`).
  - `--emit-shared PATH`, `--emit-static PATH`, and `--emit-header PATH` (standalone or paired, with `--c-prefix PREFIX`) emit `keel_cabi_v1` shared/static libraries and self-contained C11/C++17 headers with zero struct-by-value parameters/returns, distinct per-library opaque handles (`<prefix>_instance *`) checked by magic + module provenance, library-owned CRT heap freeing (`<prefix>_bytes_free`), `-fvisibility=hidden` zero-leak symbol isolation on Mach-O (`@rpath`) / ELF (`DT_SONAME`), and COFF DLL export/import macros + import libraries (MSVC `/IMPLIB:` / MinGW `--out-implib`). On macOS, `--arch arm64|x86_64|universal` emits single-arch slices or `lipo`-combined universal fat binaries/libraries (with `.dSYM` under `-g`).
  - `--emit-wasm-esm PATH` emits a WASM ABI v3 binary alongside `keel_wasm_host.mjs`, a typed Node/Browser ES module wrapper (`.mjs`/`.js`) using manifest-snapshotted `createKeelInstance`, and strict TypeScript declarations (`.d.mts`/`.d.ts`).
- **Standalone Developer Tool Plugins (`keel fmt`, `keel lsp`, `keel lint`)**: Since Keel v1.2.0, the formatter, Language Server, and linter live in standalone repositories (`keellang/keel-fmt`, `keellang/keel-lsp`, `keellang/keel-lint`), sharing `check.sig_sites` from `keel_compiler`. `keel <cmd> [args...]` dispatches to `keel-<cmd>[.exe]` with inherited stdio (`KEEL_HOST_INHERIT_STDIO=1`) and resolved `KEEL_STD_DIR`/`KEEL_RUNTIME_DIR`. Install via `keel install --git <url> [--tag TAG]`, list via `keel --list`, and remove via `keel uninstall <name>`.
- **Post-Core Extensions** (layered above Core without adding capability predicates or violating the 3 Laws of `scoped`):
  - **Implemented**: dynamic erasure (`Any`, `tryCast`, `TypeInfo` — specified below); hygienic compile-time metaprogramming (`macro`, `quote`); platform FFI (`extern "C"`); conditional compilation `#[cfg(...)]` + repeatable `--cfg` (`always`, `never`, bare flags incl. `test`/`release`/`debug`, `os`, `arch`, `target`, `feature`, `all`/`any`/`not`) and `#[derive(Eq, Hashable, Show, Lenses)]` (`Eq`/`Hashable`/`Show` on `record`/`enum`, `Lenses` on `record`); List/Map comprehension sugar (`[expr for pat in iter [if cond]...]` and `{ key: val for pat in iter [if cond]... }`, contextual `for`/`in`, pure frontend desugaring); bundled `std.{str,fmt,math,rand,time,codec,algo,url,optics,lazy}`; pure-Keel `packages/{keel_crypto,keel_json,keel_toml,keel_csv,keel_regex}`; managed backends (JVM, CLR); developer/agent tooling (`keel-lsp` `inlayHint`, `keel-lint --strict-sigs [--fix]`); and Rocq/Iris/CompCert/VST formal proofs (65 exported theorems).

### Post-Core Dynamic Erasure (`Any`, `TypeInfo`, `tryCast`)

Strictly layered above the 5-Axis Core with zero new capability predicates, zero runtime C ABI changes, zero `keel_gc_core.{h,c}` / `proofs/` changes, and full parity across `IR Eval`, `Native/LLVM`, `WASM`, `JVM`, and `CLR`:

- **Types**:
  - `Any` is a reserved built-in first-class erased type holding a value paired with its runtime `TypeInfo`. It is **neither `Data` nor `Sendable`**, does not support structural `==`/`!=`, `Eq`, `Hashable`, or `Show`, and cannot appear in `const` CTFE, `Set`/`Map` keys, `par.map`/`par.reduce`, `Atomic`, `Mutex`, `Channel`, `Task`, or `Sendable fn` / `async.spawn` captures. Any tuple, `record`, `enum`, `Option`, `Result`, `List`, or `Map` value containing `Any` automatically loses `Data` and `Sendable` via standard structural capability derivation.
  - `TypeInfo` is a prelude record `record TypeInfo(id: Int, name: String) : Eq, Hashable, Show` (`Data`, `Sendable`, `Eq`, `Hashable`, `Show`). `name` is the canonical UTF-8 type descriptor: primitive names (`"Int"`, `"Float"`, `"String"`, `"Any"`, ...), generic built-ins (`"List[Int]"`, `"Map[String, Int]"`), tuples preserving arity and element order (`"(Int, String)"`), full canonical `Symbol.symbol_key` identity for nominals (including `opaque` nominals, without revealing fields or variants), and function types including `Sendable`, parameter modes, return type, and normalized effect row. `id` is the deterministic signed 64-bit prefix of `BLAKE2b-256(name)`.
- **Operations (all pure `/ {}`, unshadowed-checked after local/module bindings)**:
  - `any(x: T) -> Any / {}`: explicitly boxes a first-class value of ground type `T` (no implicit coercion from `T` to `Any`). If `T` is already `Any`, it is an identity preserving the original dynamic `TypeInfo`.
  - `type_info(x: Any) -> TypeInfo / {}` and `x.type_info() -> TypeInfo / {}`: return the dynamic `TypeInfo` carried by `x`.
  - `type_of[T]() -> TypeInfo / {}`: returns the canonical `TypeInfo` for ground type `T` (lowers to constant `TypeInfo(id, name)`).
  - `tryCast[T](x: Any) -> Option[T] / {}`: checks **both** `info.id == expected_id && info.name == expected_name` (collision-free even under theoretical 64-bit hash collision) and returns `.Some(payload)` on exact canonical type identity match or `.None` otherwise. `tryCast[Any](x)` returns `.Some(x)`.
- **Static Rules (`scoped`, generics, `opaque`)**:
  - **3 Laws of `scoped`**: `scoped mut T`, `scoped ByteSlice`, `scoped MutexGuard[S]`, `scoped HashState`, `scoped AsyncScope`, and `scoped fn(...)` are rejected by `any(...)`, `Any` bindings, `type_of[...]()`, and `tryCast[...](...)` (`E_SCOPED` / `E_PARSE`).
  - **Generics (erased without implicit witnesses)**: `any(x)`, `tryCast[T](x)`, and `type_of[T]()` require a ground type with zero uninstantiated type parameters `TVar` (`E_TYPE`). Concrete generic instantiations (`List[Int]`, `Box[String]`, `Map[String, Option[Int]]`) are fully supported and distinguished.
  - **`opaque` encapsulation**: `TypeInfo` reveals only canonical `(id, name)` (never fields, constructors, or variants). Outside the defining module, `tryCast[Secret](x)` returns `Option[Secret]` while retaining full `E_OPAQUE` restrictions on representation access.
- **Lowering & Verification**: Lowers to additive `IrTy.TAny` (`KMI1` tag `35`) and opcodes `AnyBox(id, name)` (`51`), `AnyTypeInfo` (`52`), and `AnyCast(id, name)` (`53`), represented uniformly across all five backends as a 2-tuple `(TypeInfo, payload)`. `ir_instruction.keel` validates that `AnyBox`/`AnyCast` metadata matches `canonical_ir_type_info` on ground storable non-`Any` types, preventing forged `KMI1` type confusion.

The [Stage 4 dogfood report](dogfood_v03.md) records execution evidence for recursive traversal, scoped builders and data-parallel compilation.

---

## 7. Surface Grammar (LL(2) + Pratt)

### Literal forms

- Decimal floats accept an exponent after integer or fractional digits, as in `1e-6`, `1E3`, `1.5e+2`, and `1_000e-3`. Each digit group permits single underscores between digits. A leading decimal point and integer suffixes are invalid.
- Raw strings open with `r`, zero or more hashes, and a double quote. The closing quote carries exactly the opening hash count. The contents preserve newlines, backslashes, and `${...}` as literal UTF-8 text.
- Triple-quoted strings open with `"""` followed immediately by LF or CRLF. The closing `"""` occupies its own line. Its leading spaces and tabs form the exact prefix required on each nonblank content line. Strip that prefix, collapse whitespace-only lines to empty lines, and join the remaining lines with LF. The opening and final delimiter newlines are omitted.
- Ordinary and triple-quoted strings decode `\n`, `\t`, `\r`, `\0`, `\"`, `\\`, `\$`, and `\u{...}`. Each `${expr}` evaluates one expression and calls its pure `Show.show` implementation before the next part. The resulting strings concatenate in source order. A dollar without an opening brace is literal. An interpolated string is an expression, while a string without interpolation can also appear in a pattern or version header. Adjacent strings require an explicit separator or operation.
- Byte literals such as `b"\x00\xFFKL"` have type `Bytes`. They accept printable ASCII, the escapes `\n`, `\t`, `\r`, `\0`, `\"`, `\\`, and exactly two hex digits after `\x`. Every byte from 0 through 255 is representable. Raw newlines and non-ASCII characters are invalid.

```ebnf
file           = gap [ "package" id [ "version" string ] gap ] [ "module" modPath gap ]
                 { headerImport gap } { topItem gap } EOF ;
topItem        = { attr gap } ( [ vis ] ( decl | macroDecl ) | externDecl | macroCall ) ;
vis            = "pub" | "internal" ;
nl             = { "\n" } ;
attr           = "#" "[" ( "cfg" "(" cfgPred ")" | "derive" "(" nonempty(deriveTrait) ")" ) "]" ;
deriveTrait    = "Eq" | "Hashable" | "Show" | "Lenses" ; (* #[derive] targets record/enum; Lenses is record-only *)
cfgPred        = ( "all" | "any" ) "(" list(cfgPred) ")" | "not" "(" cfgPred ")"
               | ( "os" | "arch" | "target" | "feature" ) "=" string
               | "always" | "never" | "true" | "false" | id ;
headerImport   = [ "pub" ] "import" "module" modPath [ "as" id ]
               | [ "pub" ] "import" "package" id [ "version" string ] [ "module" modPath ] [ "as" id ]
               | "import" "extension" qualified "." ( "*" | id ) ;
importDecl     = "import" "module" modPath [ "as" id ]
               | "import" "package" id [ "version" string ] [ "module" modPath ] [ "as" id ]
               | "import" "extension" qualified "." ( "*" | id ) ;
decl           = fnDecl | constDecl | recordDecl | classDecl | enumDecl
               | ifaceDecl | witnessDecl | extDecl | constraintDecl ;
externDecl     = [ vis ] "extern" '"C"' externFn
               | "extern" '"C"' "{" gap { [ vis ] externFn gap } "}" ;
externFn       = [ "unsafe" ] "fn" id [ typeParams ] "(" list(param) ")" result ;
macroDecl      = "macro" id "(" macroParams ")" nl ( [ "=" nl ] quoteBlock | "{" gap quoteBlock gap "}" ) ;
macroParams    = [ ".." id [ "," ] | id { "," id } [ "," ".." id ] [ "," ] ] ;
quoteBlock     = "quote" "{" { "$" [ ".." ] id | token } "}" ;
macroCall      = qualified "!" "(" [ macroArg { "," macroArg } [ "," ] ] ")" ;
macroArg       = { token } ; (* balanced token sequence not containing top-level "," or ")" *)
(* Note: macroCall expands pre-parse over token streams, so invocations are valid in top-level, method, statement, and expression positions. *)

constDecl      = "const" id [ ":" type ] "=" expr ;
fnDecl         = [ "unsafe" ] "fn" id [ typeParams ] "(" list(param) ")" result body ;
recordDecl     = [ "opaque" ] "record" id [ typeParams ] "(" list(field) ")" [ conforms ] [ methods ] ;
classDecl      = [ "opaque" ] "class" id [ typeParams ] "(" list(classField) ")" [ conforms ] [ methods ] ;
classField     = [ "mut" ] id ":" type ;
enumDecl       = [ "opaque" ] "enum" id [ typeParams ] [ conforms ] "{" gap { caseDecl [ "," ] gap } { method gap } "}" ;
caseDecl       = id [ "(" list(field) ")" ] ;
ifaceDecl      = "interface" id [ typeParams ] "{" gap { [ vis ] [ "unsafe" ] "fn" id sig gap } "}" ;
witnessDecl    = "witness" id [ typeParams ] ":" ifaceRef "for" type [ whereClause ] methods ;
extDecl        = "extension" id [ typeParams ] "for" type "{" gap { method gap } "}" ;
constraintDecl = "constraint" id "[" id "]" "=" req { "+" req } ;

typeParams     = "[" nonempty(typeParam) "]" ;
typeParam      = id [ ":" ( "Data" | "Sendable" | "Effect" ) ] ;
param          = id ":" paramType | "using" id ":" req ;
paramType      = type | "scoped" [ "mut" ] type | "scoped" fnType ;
result         = [ "->" type ] [ whereClause ] [ effectRow ] ;
whereClause    = "where" nonempty(id ":" req) ;
req            = ifaceRef "for" type | qualified "[" type "]" ;
effectRow      = "/" ( id | "{" list(id) "}" ) ;
type           = qualified [ "[" nonempty(type) "]" ] | "(" ")" | "(" type ")" | "(" type "," nonempty(type) ")"
               | [ "Sendable" ] fnType ;
fnType         = "fn" "(" list(paramType) ")" "->" type [ effectRow ] ;
conforms       = ":" nonempty(ifaceRef) ;
ifaceRef       = qualified [ "[" nonempty(type) "]" ] ;
methods        = "{" gap { ( method | macroCall ) gap } "}" ;
method         = [ vis ] [ "unsafe" ] "fn" id sig body ;
sig            = [ typeParams ] "(" "self" [ "," nonempty(param) ] ")" result ;
body           = block | "=" expr ;

block          = "{" gap [ stmt { sep gap stmt } gap ] "}" ;
stmt           = "let" [ "mut" ] id [ ":" type ] "=" expr
               | "let" tuplePattern [ ":" type ] "=" expr
               | fnDecl | importDecl | "defer" block
               | "use" id "<-" expr | expr ;
expr           = binary(1) [ "=" expr ] ;
binary(k)      = prefix { op(p) binary(p + 1) } ;
prefix         = ( "-" | "!" | "~" | "await" ) prefix | atom { suffix } ;
suffix         = "(" list(arg) ")" | "[" nonempty(type) "]" | "[" expr "]"
               | "?" | "." int | "." id | "." "copy" "(" nonempty(id "=" expr) ")" | trailingBlk ;
arg            = expr | "using" ":" id [ "[" nonempty(type) "]" ] ;
trailingBlk    = "{" gap [ nonempty(id) "=>" ] statements "}" ;
atom           = int | float | string | interpolatedString | bytes | rune | "true" | "false" | "unit" | "(" ")" | id
               | "(" expr ")" | "(" expr "," nonempty(expr) ")" | block | "unsafe" block | lambda
               | "[" list(expr) "]" | listComp | mapComp | macroCall
               | "." id [ "(" list(expr) ")" ] | ifExpr | whileExpr | loopExpr
               | "break" [ expr ] | "continue" | "return" [ expr ] | matchExpr | "recover" block ;
listComp       = "[" nl expr nl compClause { nl compClause } nl "]" ;
mapComp        = "{" nl expr ":" nl expr nl compClause { nl compClause } nl "}" ;
compClause     = "for" pattern "in" expr { nl "if" expr } ;
lambda         = ( id | "(" list(id) ")" ) "=>" expr ;
matchExpr      = "match" expr "{" gap { pattern [ "if" binary(1) ] "=>" expr [ "," ] gap } "}" ;
tuplePattern   = "(" pattern "," nonempty(pattern) ")" ;
pattern        = tuplePattern | "_" | id | literal | ( "." | id "." ) id [ "(" list(pattern) ")" ] | id "(" list(pattern) ")" ;
```

**Operator Precedence (low to high)**: `|>` < `||` < `&&` < `== !=` < `.. ..<` < `< <= > >=` < `|` < `^` < `&` < `+ -` < `* / %` < `<< >> >>>`.

## 8. Package & Developer Tooling (Stage v0.5c)

Core language semantics are unchanged; the package layer adds a Cargo-style CLI surface:

- **Subcommands**: `keel new NAME [--lib|--bin]`, `keel init`, `keel pkg set KEY=VALUE`, `keel pkg info`, `keel add/remove <dep>` (`--dev`), `keel lock`, `keel fetch`, `keel update [PKG]`, `keel deps`/`tree`, `keel override add/remove/list/clear`, `keel cache gc`, `keel check` (`--lib`/`--bin`/`--tests`/`--all`), `keel build` (`-j N`/`--jobs N`), `keel run` (`-j N`/`--jobs N`), `keel test` (`-j N`/`--jobs N`), `keel install (--path DIR | --git URL)` / `keel uninstall <name>` / `keel --list`, external plugin dispatch `keel <cmd>` (e.g. standalone `keel fmt`, `keel lsp`, `keel lint --strict-sigs [--fix] [--json]`), and `keel release-check`. Dev subcommands discover the enclosing `keel.toml` upward and auto-sync `keel.lock` unless `--locked` or `--frozen` is passed; legacy `--project`/`--file`/`-e`/`--lsp` flags remain supported (`--lsp` dispatches to `keel-lsp`).
- **Git dependencies**: HTTPS plus SSH transports (`ssh://[user@]host[:port]/path` and SCP-style `user@host:path`, canonicalized to one identity, `BatchMode=yes`, protocols restricted to `https:ssh[:file]`).
- **Dev dependencies & tests**: `[dev-dependencies]` are root-only, never transitive; `src/lib.keel`/`src/main.keel` may not import them, while `src/**/*_test.keel` (white-box, internal access) and `tests/**/*_test.keel` (black-box, `pub`-only against the root package) may. `keel test` accepts `test_*` functions with no parameters/generics/`unsafe`, concrete `{IO, Async, Mut}` effects, and `Unit` or `Result[Unit, String]` results, enforcing the same `E_TEST_SIGNATURE` diagnostics in `keel check --tests` and the workspace LSP.
- **Local overrides**: `<workspace>/.keel/overrides.toml` maps dependency names to local checkouts (`[overrides]` + `name = { path = "../checkout" }`) without touching `keel.toml` or `keel.lock`. Overrides are isolated (rejected under `--locked`/`--frozen`/`keel release-check`) and hot-swapped by the workspace LSP with zero Git invocations.
- **Testing helpers & release**: `std.test` (`assert`, `assert_eq`, `assert_eq_show`, `fail`, ...) is re-exported from `std`, and `keel release-check [--tag vX.Y.Z]` verifies manifest, lock sync, public lib surface, test suite, Git cleanliness, and tag/version agreement.