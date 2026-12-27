# Experiment #6: `exp/capturing-scoped` — Minimal Capture-Set / Reachability Prototype

**Status**: Experimental prototype (isolated in `compiler/check/capture_scoped.keel`; zero changes to `docs/spec.md`, Core syntax, `ir/`, `llvm/`, `wasm/`, `jvm/`, `clr/`, `sig_codec`, `bootstrap/seeds/`, or `proofs/`).

## 1. Motivation & Design Goals

Keel's 5-Axis Core currently enforces the **Three Uniform Laws of `scoped`** ([docs/spec.md](spec.md)):

1. **Non-Escape Law**: a `scoped` handle (`scoped mut T`, `scoped ByteSlice`, `scoped MutexGuard[S]`, `scoped HashState`, `scoped fn`) can only appear as a local scope binding or function parameter — it cannot be returned, stored in first-class aggregates, instantiate `[T]`, or be captured by escaping callables.
2. **Exclusivity Law**: an active `scoped mut` binding cannot be aliased within the same call. Read-only `scoped` views (`ByteSlice`) may be freely shared within their lexical scope.
3. **Synchronous-Only Law**: no `scoped` binding (or `let mut` captured by a `scoped fn`) may remain live across an `await` or effect-polymorphic suspending call.

This prevents dangling references without Rust-style lifetimes (`'a`), but it also blocks safe **view-returning helper composition**:

```keel
// Safe in principle: returned view only references caller's parameter `s`
fn id_slice(s: scoped ByteSlice) = s
fn pick_slice(cond: Bool, a: scoped ByteSlice, b: scoped ByteSlice) =
  if cond { a } else { b }
```

Today, `conformance.expect_val` rejects both functions with `E_SCOPED_ESCAPE`, forcing callers to nest CPS callbacks (`use <-`).

### Literature Basis

This prototype adapts the **minimal core** of two POPL 2024 / OOPSLA 2025 type systems while dropping features outside Keel's 5-Axis Core:

- **Boruch-Gruszecki, Odersky, Brachthäuser, Lhoták, & Parreaux (POPL 2024)**, *"Capturing Types"*:
  - Refines types with finite **capture sets** `C` tracking which capability roots a value depends on.
  - Models unbounded ambient authority via a **universal capability** `cap` (`CRUniversal`), rejected wherever bounded non-escape is required.
  - Uses **subcapturing** `C1 <: C2` and lexical **avoidance/scoping** so local scope anchors cannot escape their introducing frame.
- **Wei, Bračevac, Jia, Bao, & Rompf (POPL 2024 / OOPSLA 2025)**, *"Polymorphic Reachability Types"*:
  - Tracks **reachability qualifiers** and **freshness** (`fresh: Bool`) for newly minted handles introduced by `with_slice` / `with_lock` / `build` / `async.scope`.
  - Uses **separation** (`C1 ∩ C2 = ∅`) for exclusive/mutable handles so derived views preserve Law 2 against indirect aliasing.
  - Supports **reachability polymorphism** by expressing return capture sets directly in terms of formal **parameter indices** (`param(i)`), instantiated at call sites via substitution `[param(i) ↦ C_arg_i]` — no `'a` lifetime binders and no outlives constraint solver.

### Hard 5-Axis Core Constraints

- **No** Rust lifetime polymorphism (`'a`, `'b`), outlives graphs, or borrow-checker NLL/Polonius complexity.
- **No** new capability predicates (keeps strictly `Data ⊂ Sendable ⊂ Any Type`).
- **No** changes to existing `scoped` semantics for Core v1.4 programs (strictly conservative extension).
- **No** `scoped` values in `pub` APIs, `main`, `const`, first-class aggregates, generic `[T]` instantiations, `let mut` slots, or escaping closures.
- **No** retired v0.2.2 tokens (`INV-004`), and all files stay well under `2,500` LOC (`INV-003`) and inside `check` layer allowlists (`INV-002`).

---

## 2. Capture-Set & Reachability Model

### 2.1 Domains

```text
CapRoot ::= param(index: Int, name: String, epoch: Int, at: Span)
          | local(id: Int, name: String, depth: Int, epoch: Int, at: Span)
          | cap                                         -- universal capability (POPL 2024)

CapSet  ::= sorted, deduplicated List[CapRoot]          -- canonical finite set

Mode    ::= Read                                        -- aliasable view (ByteSlice, HashState)
          | Exclusive                                   -- unique handle (scoped mut T, MutexGuard[S], AsyncScope)

ReachTy ::= Val(ty: Ty)                                 -- first-class value, implicit capture set {}
          | Scoped(pt: ParamTy, mode: Mode, caps: CapSet, fresh: Bool)

RetSum  ::= RetValue(ty: Ty)                            -- pure first-class return (caps = {})
          | RetScoped(pt: ParamTy, mode: Mode, ret_caps: CapSet, fresh: Bool)
```

Key invariants:
- `CapSet` is stored in canonical sorted order (`CRParam` ordered by `index`, `CRLocal` ordered by `(depth, id)`, `CRUniversal` last), giving deterministic equality, substitution, and diagnostic formatting independent of source spelling or map traversal order.
- First-class values always carry the empty capture set `{}` and are never conflated with `Scoped`.
- `CRLocal` records both lexical scope **depth** `d` (used by Law 1 return avoidance) and async **epoch** `ep` (used by Law 3 suspension checking).

### 2.2 Lattice Operations

- **Subcapturing** (`subcaptures(C1, C2)`): `true` iff `cap ∈ C2` or `C1 ⊆ C2`.
- **Union / Intersection / Difference**: standard set operations preserving canonical order.
- **Call-site instantiation** (`subst_params(arg_caps, C_ret)`): replaces every `param(i)` in `C_ret` with `arg_caps[i]`, leaving outer `local(...)` anchors and `cap` unchanged.
- **Branch join** (`join_reach(r1, r2)`):
  - `Val(T1) ⊔ Val(T2) = Val(T1 ⊔_ty T2)` (delegating to `types.join_ty`).
  - `Scoped(P1, m1, C1, f1) ⊔ Scoped(P2, m2, C2, f2) = Scoped(P1, m1 ⊔_m m2, C1 ∪ C2, f1 || f2)` when `P1 == P2`, where `Exclusive ⊔_m _ = _ ⊔_m Exclusive = Exclusive` and `Read ⊔_m Read = Read`.
  - `Val(Never)` acts as the bottom element for both `Val` and `Scoped` (allowing `if c { s } else { panic("...") }`).
  - Mixing non-`Never` `Val(_)` with `Scoped(_)` fails with `E_SCOPED_ESCAPE`.

---

## 3. Typing & Safety Rules

### `(T-Scope-Intro)` — `with_slice`, `with_lock`, `build`, `async.scope`
Introducing a fresh scoped handle `x` at callback depth `d_cb = d + 1` and current epoch `ep`:
- Assigns a unique anchor `a = local(fresh_id, x, d_cb, ep, span)` with `fresh = true`.
- Enters the callback with `sync = Some((kind, span))` (except `async.scope`, which allows suspension only when no `scoped` capture stays live across it) and `epoch = ep`.
- Checks the callback return with `check_return_boundary(d_cb, ...)`: any `local(_, _, d', _)` with `d' >= d_cb` is rejected (`E_SCOPED_ESCAPE`).
- An outer view `outer` bound at `d_outer < d_cb` **may** pass through an inner `with_slice` callback return safely as long as it does not cross an `await` and is not mixed with the inner fresh anchor `a`.

### `(T-Var)` — Reading a Local or Parameter Binding
Looking up `x` with type `Scoped(P, m, C, _)`:
- **Law 1 (Escape)**: if `x` crosses any escaping callable frame (`fn`, `Sendable fn`, or lambda), reject `E_CAPTURE`.
- **Law 3 (Sync-Only)**: if any `local(_, _, _, ep, _) ∈ C` has `ep != now_epoch`, reject `E_SCOPED_ASYNC`.
- **Law 2 (Exclusivity)**: if `m == Exclusive` and `C` overlaps the capture set of an exclusively active argument in an enclosing call, reject `E_EXCLUSIVITY`.
- Returns `Scoped(P, m, C, false)` (variable reads never re-mint freshness).

### `(T-Fn-Def)` — Internal / Local View-Returning Functions
For an `internal` or local function `fn f(p_0: P_0, ..., p_{n-1}: P_{n-1}) = body` at depth `d_fn`:
- Bind each `scoped` parameter `p_i` to `Scoped(P_i, mode(P_i), {param(i, name, span)}, false)`.
- Infer the body's `ReachTy` at depth `d_fn`:
  - If `ret` is `Val(T)`: valid for any visibility (`pub`, `internal`, local, `main`).
  - If `ret` is `Scoped(P, m, C, _)`:
    - Reject if `is_pub`, `is_main`, `is_const`, escaping lambda, or explicit non-scoped return annotation `-> T` (`E_SCOPED_ESCAPE`).
    - Reject if `cap ∈ C` (`E_SCOPED_ESCAPE`).
    - Reject if `∃ local(_, _, d', _, _) ∈ C` with `d' >= d_fn` (`E_SCOPED_ESCAPE`).
    - Otherwise infer `RetScoped(P, m, C, false)`.
- **Recursive functions**: infer summaries via monotonic fixed-point iteration over the finite powerset lattice of parameter indices `{param(0..n-1)}` and visible outer anchors (capped explicitly to fail closed). For example:
  ```keel
  fn skip(s: scoped ByteSlice, n: Int) = if n <= 0 { s } else { skip(s, n - 1) }
  // converges in 2 iterations to RetScoped(ByteSlice, Read, {param#0:s}, false)
  ```
- **Local functions capturing outer `CRLocal` anchors**: the local function records those captured anchors in `fn_outer_caps`; returning or passing the local function as a first-class value rejects with `E_CAPTURE`.

### `(T-Call)` — Reachability Polymorphism & Separation
At call site `f(e_0, ..., e_{n-1})`:
- **Law 2 (Transitive Exclusivity / Separation)**: for every pair `(i, j)` with `i ≠ j`, if `mode(e_i) == Exclusive` or `mode(e_j) == Exclusive`, require `C_i ∩ C_j == ∅`, else reject `E_EXCLUSIVITY`.
  - Direct conflict: `pair_mut(b, b)` fails (`{b} ∩ {b} ≠ ∅`).
  - Indirect conflict through a helper: `let m = id_mut(b); pair_mut(b, m)` fails (`{b} ∩ {b} ≠ ∅`).
  - Builder/slice overlap: `buf.with_slice(r) { s => buf.push_slice(s) }` fails because `s` records `buf`'s root (or `buf` is already exclusively active while `with_slice` runs).
  - Safe read sharing: `cmp(s, id_slice(s))` succeeds because both are `Read`.
  - Safe disjoint mutation: `dst.push_slice(id_slice(src_slice))` succeeds because `{dst} ∩ {src} = ∅`.
- **Law 3 (Argument Suspension)**: if evaluating `e_j` advances `now_epoch`, any earlier scoped argument `e_i` with `ep_i != now_epoch` fails `E_SCOPED_ASYNC`.
- **Instantiation**: if `f` returns `RetScoped(P, m, C_ret, f_ret)`:
  - Compute `C_inst = subst_params(arg_caps, C_ret)`.
  - Compute `m_inst = Exclusive` if `m == Exclusive` or any referenced parameter `param(i) ∈ C_ret` received an `Exclusive` actual argument; else `Read`.
  - Return `Scoped(P, m_inst, C_inst, f_ret)`.

### `(T-Store)` — Non-Escape Aggregates & Mutable Slots
Any expression with `Scoped(...)` (equivalently, non-empty capture set or second-class view):
- Cannot be placed in tuples, lists, records, classes, enum variants, `Option`/`Result`, or `.copy(...)` updates (`E_SCOPED_ESCAPE`).
- Cannot initialize or be assigned to a `let mut` variable (`E_SCOPED_ESCAPE`), preventing escape via outer mutation.
- May bind to an immutable local `let v = expr`, preserving its exact `ReachTy` (`mode`, `caps`, `epoch`) in `Γ`.

### `(T-Async)` / `(T-Defer)` — Suspension & Cleanup
- `await expr` inside a `sync` scope (`with_slice`, `with_lock`, `build`, `const`, `defer`) rejects `E_SCOPED_ASYNC`.
- Outside `sync`, `await` increments `now_epoch`; using or returning any binding whose `CapSet` contains a root with `ep != now_epoch` rejects `E_SCOPED_ASYNC`, blocking indirect smuggling (`let v = id_slice(s); await ch.recv(); v.byte_at(0)`).
- `if`/`else`, `match`, and `while`/`loop` conservatively propagate the maximum post-branch epoch and re-check loop bodies when a back-edge may suspend.
- `defer { body }` tracks any `scoped` root captured by `body` (directly or through derived `let` bindings); suspending while that set is non-empty rejects `E_SCOPED_ASYNC`.

---

## 4. Conservative Extension Proof Sketch

### Claim 1 — Exact Preservation of Core v1.4 (3 Laws)
Consider any program `P` where no function returns `RetScoped`. Then:
- Every binding in `Γ` is either `Val(T)` (`C = {}`) or a fresh primitive anchor `Scoped(P, m, {local(id, x, d, ep)}, true)`.
- **Law 1**: `(T-Store)`, `(T-Fn-Def)`, and `(T-Var)` reject every return, aggregate storage, `let mut` binding, and escaping-closure capture of `Scoped(...)`.
- **Law 2**: distinct primitive anchors have disjoint singletons `{a} ∩ {b} = ∅`, while identical anchors overlap (`{a} ∩ {a} = {a} ≠ ∅`), matching `active` key checks in `checker_call.keel`.
- **Law 3**: every primitive anchor's `CapSet` contains exactly its own `born_epoch`, matching `born != ctx.epoch.value` in `checker_ctx.keel`.

Thus the rules conservatively specialize to the existing 3 Laws whenever `RetScoped` is absent.

### Claim 2 — Zero Dangling Views (Law 1 Soundness)
**Invariant (Stack Domination)**: If `Γ ⊢ e : Scoped(P, m, C, f)` evaluates at runtime to a handle referencing storage owned by dynamic scope `σ`, then there exists `r ∈ C` whose backing scope strictly outlives (or equals) `σ` — and `cap ∉ C` ensures `r` is statically tracked.

*Proof sketch by structural induction*:
- `(T-Scope-Intro)`: `a = local(id, x, d_cb, ep)` directly names `σ_a`.
- `(T-Var)` / `let`: copying a binding preserves `C` identically.
- `(T-If)` / `(T-Match)`: taking `C1 ∪ C2` over-approximates both branch origins.
- `(T-Call)`: by inductive hypothesis on each argument `e_i`, `C_arg_i` dominates the backing storage of `e_i`; by inductive hypothesis on `f`'s body, every `param(i) ∈ C_ret` corresponds to a backing parameter passed in; thus `subst_params(arg_caps, C_ret)` dominates the returned handle's backing storage.
- `(T-Fn-Def)` & `(T-Scope-Intro)` exit: `check_return_boundary(d, ...)` forbids `cap` and every `local` with `depth >= d`. Therefore every root in `C_ret` belongs to a frame strictly older than the frame being popped (`depth < d`), so no view can outlive its backing scope.
- `(T-Store)` & escaping lambdas: forbid any `Scoped` handle from entering heap aggregates, `let mut` slots, or escaping closures, so no side-channel escape exists. ∎

### Claim 3 — Transitive Exclusivity / Separation (Law 2 Soundness)
For every call `f(e_0, ..., e_{n-1})`, if argument `i` has `mode = Exclusive`, then `C_i ∩ C_j = ∅` for all `j ≠ i`. By Claim 2, `C_i` and `C_j` over-approximate the backing roots reachable from `e_i` and `e_j`. Disjointness of `C_i` and `C_j` guarantees disjoint exclusive backing storage even across arbitrary chains of view-returning helpers (`let m = id_mut(b); use(b, m)`). ∎

### Claim 4 — Transitive Sync-Only Safety (Law 3 Soundness)
Because `subst_params` preserves the `epoch` field of every `CRLocal` root from the caller's actual arguments, any handle derived from `s` via `k` calls retains `s.epoch` in its `CapSet`. Any suspension (`await` or suspending effect-poly call) increments `now_epoch`, so every subsequent access to `s` or any view derived from `s` triggers `ep != now_epoch` (`E_SCOPED_ASYNC`). ∎

### Claim 5 — Termination
In a function with `k` scoped parameters and `m` visible outer anchors, the capture-set lattice for `RetScoped` has finite height `k + m`. Recursive inference updates summaries monotonically by set union (`∪`), converging in at most `k + m + 1` steps. ∎

---

## 5. Prototype Scope, Trade-Offs & Recommendation

### Why Kept Out-of-Core (Standalone Prototype in `compiler/check/`)
1. **Zero ABI / Wire / Proof Churn**: Supporting `pub fn f(s: scoped ByteSlice) -> scoped ByteSlice` or generic view-returning functions (`fn fwd[S: Sendable](g: scoped MutexGuard[S]) -> scoped MutexGuard[S]`, since Core currently requires explicit `-> R` on generic and `pub` functions) across modules would require extending `ast.FnSig.sig_ret`, `check.types.FnSig`, `check.sig_types.SigFn`, `sig_codec` (`KSIG2`), `sig_fingerprint`, `ir.Func`, `ir_lower`, `ir_validate`, LLVM/WASM/JVM/CLR backends, `bootstrap/seeds/`, and `proofs/fv1/` + `proofs/fv4/`.
2. **Backend Interaction**: Existing stack-arena allocation (`INV-062`) assumes a callee's `scoped` handles do not outlive the callee frame. Importantly, returning a *caller-provided* `CRParam(i)` view does **not** require callee arena survival — the backing storage lives in the caller's frame (just passing a `(ptr, len)` fat handle back). Fresh callee-allocated views remain forbidden by `depth >= d_fn`.
3. **GC-First Nuance**: For immutable `Bytes`/`List` values, GC already guarantees memory safety; capture-bounded views matter most for zero-copy slices/iterators over `scoped mut` buffers and `MutexGuard[S]` projection helpers.
4. **Recommendation**: Retain `compiler/check/capture_scoped.keel` as an experimental verification oracle and reference design. Promote into Core only if a real workload (e.g., streaming parsers / `std.regex` / HTTP zero-copy slicing) demonstrates clear ergonomic wins over CPS `use <-` sufficient to justify extending `SigFn`, `ir.Func`, and `proofs/fv1/`.

---

## 6. Prototype Enhancements & Microbenchmark Results

Following the initial prototype (`a7e0ba9`), six targeted enhancements were implemented inside `compiler/check/capture_scoped.keel` (`1,664` LOC <= `2,500`, zero Core/IR/ABI/proof churn):

1. **`O(K)` Sorted-Merge `CapSet` Algebra**: enforced strict trichotomy `cmp_root(a, b) == 0 ⇔ root_eq(a, b)` and replaced linear `insert_root` / `contains_root` with two-pointer sorted merge (`union_cset`, `intersect_cset`, `diff_cset`, `has_overlap_cset`, `subcaptures`), binary search `contains_root` (`n > 8`), and balanced pairwise-merge `subst_params`.
2. **`FnTable` + Callees-Before-Callers Worklist**: replaced linear `lookup_fn`, full-list copying on summary change, and `O(L²)` local summary deduplication with `MutMap[String, Int]` indexing, in-place `MutList[FnEntry]` updates, iterative post-order seeding + syntactic reverse-caller dirty worklist, and `O(L)` `local_sums` deduplication.
3. **Persistent AVL `VarEnv`**: replaced `List[VarEntry]` with an AVL tree mirroring `checker_ctx.Env` (`O(log V)` lookup/insert, preventing `O(V²)` growth on very large scopes).
4. **Sub-Slice Projection (`ByteSlice.slice(range)`)**: returns a derived `scoped ByteSlice` preserving the receiver's `AccessMode`, `depth`, and `epoch` (rejecting escape, `buf` overlap, and suspension smuggling identically to root handles).
5. **Sibling Local `fn` Mutual Recursion**: predeclares block-scoped `.SLocalFn` signatures in `check_stmts` and iterates to a fixed point propagating both `RetSummary` and transitive `outer_caps` (blocking escaping a mutually recursive local `fn` that reaches an outer scoped root).
6. **Nominal, Witness & Extension Methods**: `check_desugared` registers and checks methods from `record`, `class`, `enum`, `witness`, and `extension` declarations alongside free functions and `const`s (while item #7 — generic view-returning functions — remains Core-promotion-blocked because `ast.FnSig.sig_ret` is `Option[Typ]`).

### Before / After Scaling (`bench_cap`, `--release -j 2`, Windows x64)

| Workload | Size | Before | After | Speedup |
| --- | ---: | ---: | ---: | ---: |
| `flat_mod` | `n=16` | `2,005 µs` | `1,727 µs` | `1.16×` |
| `flat_mod` | `n=64` | `5,475 µs` | `4,636 µs` | `1.18×` |
| `flat_mod` | `n=128` | `9,896 µs` | `8,893 µs` | `1.11×` |
| `rev_chain` (`c0→…→cN`) | `n=8` | `1,653 µs` | `979 µs` | `1.69×` |
| `rev_chain` | `n=16` | `3,538 µs` | `1,450 µs` | `2.44×` |
| `rev_chain` | `n=32` | `11,240 µs` | `2,509 µs` | `4.48×` |
| `rev_chain` | `n=64` | `36,529 µs` | `4,519 µs` | **`8.08×`** |
| `deep_lets` | `n=16` | `960 µs` | `1,147 µs` | `0.84×` |
| `deep_lets` | `n=64` | `2,867 µs` | `3,684 µs` | `0.78×` |
| `deep_lets` | `n=128` | `6,203 µs` | `7,427 µs` | `0.84×` |
| `cset_ops` (`union`+`intersect`+`diff`) | `k=16` | `143 µs` | `6 µs` | `23.8×` |
| `cset_ops` | `k=64` | `2,271 µs` | `19 µs` | `119.5×` |
| `cset_ops` | `k=128` | `7,459 µs` | `40 µs` | `186.5×` |
| `cset_ops` | `k=256` | `30,823 µs` | `82 µs` | **`375.9×`** |

*Note on `deep_lets`*: AVL path-copying on every `let` adds modest allocation overhead (~16–22% slower than prepending to a flat `List` at `n <= 128`), while guaranteeing `O(log V)` lookup instead of `O(V)` for large lexical scopes.
