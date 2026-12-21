# ADR-0001: Native/LLVM Runtime ABI v2 (`KEEL_NATIVE_ABI_VERSION 2`) — Inline Nursery Fast Paths & Unboxed Numeric Arrays

- **Status**: Accepted — Option A (Approved 2026-12-21; Wave 1–3 merged on `main` at `e79a521`)
- **Date**: 2026-12-21
- **Tracking Item**: Post-1.0 Research Backlog `#8` (`exp/unboxed-arrays-inline-nursery`, [docs/roadmap.md](../roadmap.md))
- **Governing Contracts**: `INV-030`, `INV-048`, `INV-049`, `INV-054` ([docs/invariants.md](../invariants.md)); [proofs/TCB.md](../../proofs/TCB.md)

---

## 1. Context & Problem Statement

Keel v1.0.0 ships with frozen `KEEL_NATIVE_ABI_VERSION 1` (`runtime/native/keel_rt.h`, `compiler/llvm/llvm_abi.keel`, `runtime/native/test_abi_v05.c`, `runtime/native/keel_cabi_check.c`). All Wave 1–3 post-1.0 performance and tooling improvements (`feat/lsp-inlay-lint-release`, `exp/aegraph-opt`, `exp/proof-hints-opt`, `exp/fip-reuse`, `fix/win-run-native-hang`, `exp/disentangled-par`, `exp/scoped-stack-arena`, `exp/portable-simd-unboxed`, `exp/portable-simd`) intentionally stayed within ABI v1 so they could land without triggering ABI/seed/proof churn.

Two high-leverage runtime optimizations cannot be expressed cleanly inside ABI v1:

1. **Inline Bump-Pointer Nursery Allocation**:
   - In ABI v1, `struct KeelRt` is completely opaque to LLVM IR (`keel_rt.h:61`). Every heap allocation (`Record`, `Variant`, `Tuple`, `Closure`, `Cell`, `List`) must execute a full C call into `keel_rt_*` -> `keel_gc_alloc_young` (`runtime/native/keel_gc.c:965-989`).
   - Exposing a small, ABI-locked prefix at offset `0` of `struct KeelRt` lets LLVM IR perform a 3-instruction bump-pointer check (`cur + aligned_sz <= limit`) inline and fall back to a cold runtime helper only on nursery exhaustion or instrumented modes.

2. **Unboxed Primitive Numeric Arrays (`List[Int]`, `List[Float]`, `MutList[Int]`, `MutList[Float]`)**:
   - In ABI v1, `KeelObjList` (`runtime/native/keel_rt_internal.h:292-296`) always points to `KeelObjValArray` containing 16-byte tagged `KeelVal { int64_t tag; int64_t payload; }` elements.
   - Numeric lists pay 2× memory overhead (16 bytes/element instead of 8 bytes/element), double cache-line pressure, and force `visit_obj_children` in `keel_gc.c` to scan every element linearly during minor and major GC even though `Int` and `Float` contain zero heap pointers.

Per [docs/invariants.md](../invariants.md) (`INV-048` rule 4, `INV-049`), any break to `KEEL_NATIVE_ABI_VERSION 1` requires an explicit version bump, a versioned ADR, synchronized `proofs/` updates (`make -C proofs verify`), synchronized 3-OS seed/snapshot regeneration, and a 32-case Stage 0 oracle comparison.

---

## 2. Non-Goals & Preserved Boundaries

This ADR intentionally preserves the following invariants untouched:

- **5-Axis Core Language**: Zero syntax changes, zero new capability predicates (budget stays `{Data, Sendable}`), zero relaxation of the 3 Uniform Laws of `scoped` (`proofs/fv1/` and `proofs/fv2/` untouched).
- **SSA IR & Wire Format**: Zero new `IrTy` or `Opcode` variants; `KMI1` binary format and `test/fixtures/golden_kmi_v1.hex` remain byte-identical (`INV-030`, `proofs/fv4/` untouched).
- **WASM Backend & Playground ABI**: `Wasm_abi.version = 3` and `runtime/keel_wasm_host.mjs == playground/keel_wasm_host.mjs` remain unchanged (`INV-008`).
- **External C Embedding ABI (`keel_cabi_v1`)**: `KEEL_CABI_VERSION 1` (`runtime/native/keel_cabi.h`) stays binary-compatible for external C/C++/C#/Java callers; only the internal `KeelModule.abi_version` check inside `keel_cabi_check.c` advances from `1` to `2`.
- **Object Header Alignment**: `sizeof(KeelObjHdr)` remains `24` bytes (64-bit) / `16` bytes (32-bit `wasm32-wasip1`) with `_Alignof(KeelObjHdr) <= 8` (`runtime/native/keel_rt_internal.h:67-94`).

---

## 3. Architectural Design

### 3.1 ABI Version Bump & Cache Isolation

Bump `KEEL_NATIVE_ABI_VERSION` from `1` to `2` atomically across all contract sites:

| Component | File | Required Change |
| --- | --- | --- |
| Public C ABI header | `runtime/native/keel_rt.h` | `#define KEEL_NATIVE_ABI_VERSION 2`; declare `KeelRtHeader` and additive `KEEL_LAYOUT_*` constants + cold slow-path helper |
| LLVM ABI emitter | `compiler/llvm/llvm_abi.keel` | `pub const abi_version: Int = 2`; header comment `(ABI v2)`; add `%KeelRtHdr = type { ptr, ptr }` and new declarations |
| C11 ABI contract test | `runtime/native/test_abi_v05.c` | Lock `KEEL_NATIVE_ABI_VERSION == 2`, `KeelRtHeader` `sizeof`/`_Alignof`/`offsetof` (64-bit & 32-bit), new `KEEL_LAYOUT_*` discriminants, and new function prototypes |
| Verified ingress validator | `runtime/native/keel_cabi_check.c` | Compiles against `KEEL_NATIVE_ABI_VERSION == 2` (`mod->abi_version != KEEL_NATIVE_ABI_VERSION`) |
| Incremental object cache | `compiler/build/build_cache.keel` / `compiler/llvm/llvm_reloc.keel` | Bump object cache format key (`keel-obj-vN`) so ABI v1 `.o` artifacts can never link against ABI v2 runtime objects |
| Bootstrap & seed tooling | `bootstrap/bootstrap.py`, `bootstrap/generate_seeds.py`, `bootstrap/seeds/provenance.json` | Update `abi_version` validation/generation `1 -> 2` and regenerate all 3 target seeds |

### 3.2 Public `KeelRtHeader` Prefix & Inline Bump-Pointer Nursery

#### Public Prefix Layout (`runtime/native/keel_rt.h`)

Place a 2-pointer public header at **offset `0`** of `struct KeelRt` (mirroring `KeelFrameHeader` at offset `0` of `KeelFrame`):

```c
typedef struct KeelRtHeader {
    uint8_t *nursery_cur;   /* Current bump pointer inside [nursery_base, nursery_base + nursery_cap] */
    uint8_t *nursery_limit; /* Effective inline limit; <= nursery_cur forces slow path */
} KeelRtHeader;
```

- **64-bit targets**: `sizeof(KeelRtHeader) == 16`, `_Alignof == 8`, `offsetof(nursery_cur) == 0`, `offsetof(nursery_limit) == 8`.
- **32-bit `wasm32-wasip1`**: `sizeof(KeelRtHeader) == 8`, `_Alignof == 4`, `offsetof(nursery_cur) == 0`, `offsetof(nursery_limit) == 4`.
- **LLVM IR type**: `%KeelRtHdr = type { ptr, ptr }` (automatically width-polymorphic across 64-bit native and 32-bit WASI opaque pointers).
- **Static contract locks**: `_Static_assert(offsetof(struct KeelRt, hdr) == 0, ...)` in `keel_rt_internal.h` plus full `sizeof`/`_Alignof`/`offsetof` `_Static_assert`s in `test_abi_v05.c` for both 64-bit and 32-bit.

#### Zero-Branch Instrumentation & Mode Gating (`nursery_limit` Trap)

In `keel_gc.c` (`keel_rt_create` and after every `keel_gc_minor_only`):

- **Fast mode** (`!rt->gc_stress_enabled && !rt->gc_stats_enabled && rt->prof == NULL && rt->worker_id == 0`):
  - `rt->hdr.nursery_cur = rt->nursery_base;`
  - `rt->hdr.nursery_limit = rt->nursery_base + rt->nursery_cap;`
- **Slow / instrumented / worker mode** (`rt->gc_stress_enabled || rt->gc_stats_enabled || rt->prof != NULL || rt->worker_id != 0`):
  - `rt->hdr.nursery_limit = rt->nursery_base;` (or `NULL`, guaranteed `<= nursery_cur`).
  - Every inline allocation immediately fails `next <= limit` and traps to the cold C slow path (`keel_rt_alloc_young_slow`), preserving:
    - `KEEL_GC_STRESS=1` forced evacuation on every allocation (`INV-038`),
    - exact `KEEL_RT_GC_STATS=1` `young_allocs`/`young_bytes`/`peak_nursery_bytes` counters,
    - exact `KEEL_RT_PROFILE` allocation attribution (`INV-029`),
    - `exp/disentangled-par` worker-local `hdr.reserved = worker_id` header tagging without adding a `worker_id` load to the sequential fast path.

*(Note: Once `exp/disentangled-par` lands, workers can either keep `nursery_limit = NULL` or include a constant-tag fast path if profiling warrants it; trapping workers to the C slow path is sound by construction and avoids extra fields in `KeelRtHeader`.)*

#### Inline LLVM Allocation Sequence (Fixed-Size Objects)

For compile-time-constant 8-byte-aligned allocation size `S` (`24 <= S <= 1024`, e.g., `KeelObjRecord`, `KeelObjVariant`, `KeelObjTuple`, `KeelObjCell`, `KeelObjClosure`):

1. Load `cur = load ptr, ptr %rt` and `limit = load ptr, ptr (gep %KeelRtHdr, ptr %rt, i32 0, i32 1)`.
2. Compute `next = getelementptr i8, ptr %cur, i64 S` (with `i32` on `wasm32-wasip1`).
3. Check overflow-safe unsigned bound: `ok = icmp ule ptr %next, %limit` (since `nursery_limit <= nursery_base + nursery_cap` in a single allocation and `S <= nursery_cap / 2`, `cur` cannot wrap past `limit` in flat address space; for extra safety against `limit == NULL`, use `icmp ule i64 (limit_int - cur_int)` or ensure `nursery_limit = nursery_base` when `nursery_base != NULL` and `cur = nursery_base` so `cur + S > limit` whenever `limit == nursery_base`).
   - **Concrete overflow-safety rule**: Compute `avail = sub i64 %limit_i, %cur_i` only when `limit >= cur`, OR simply set `nursery_limit = nursery_base + nursery_cap - KEEL_INLINE_MAX_ALLOC` (reserve a 1 KiB guard margin at the end of the 2 MiB nursery) in fast mode and `nursery_limit = NULL` in slow mode, then check `icmp ule ptr %cur, %limit`? Better yet: `cur_i = ptrtoint ptr %cur to iN`, `lim_i = ptrtoint ptr %limit to iN`, `rem = sub iN %lim_i, %cur_i`, `in_bounds = icmp uge iN %lim_i, %cur_i` AND `fits = icmp uge iN %rem, S` — or keep `nursery_limit` always `>= nursery_cur` (by setting `nursery_limit = nursery_cur` in slow mode and refreshing `nursery_limit = nursery_cur` after slow-path allocs), making `sub %lim_i, %cur_i` guaranteed non-negative so **one single `icmp uge iN (lim_i - cur_i), S`** handles both slow-mode trap (`0 >= S` is false since `S >= 24`) and wraparound immunity!
4. **Fast branch**:
   - Store `next` back to `rt->hdr.nursery_cur`.
   - Write `KeelObjHdr` fields (`kind`, `flags = 0`, `reserved = 0`, `reserved2 = 0`, `obj_size = S`, `gc_next = null`) and initialize every payload field immediately (no uninitialized GC-visible slots before any subsequent safepoint).
   - Store tagged `KeelVal { KEEL_VAL_OBJ, ptrtoint(cur) }` into the destination frame slot.
5. **Cold slow branch (`unlikely`)**:
   - Call `declare ptr @keel_rt_alloc_young_slow(ptr %rt, i32 %kind, iN %size)` (where `size` is already 8-byte aligned).
   - `keel_rt_alloc_young_slow` invokes `keel_gc_alloc_young(rt, kind, size)` (which derives `used = (size_t)(rt->hdr.nursery_cur - rt->nursery_base)` on demand with no duplicate `rt->nursery_used` field), refreshes `rt->hdr.nursery_cur` / `rt->hdr.nursery_limit` per fast/slow mode, and returns the zeroed `KeelObjHdr *`.
   - **Rooting invariant**: All source operands live in `frame->slots` (already GC-rooted) and MUST be re-loaded from `frame->slots` after `@keel_rt_alloc_young_slow` returns, because the slow path may have triggered a minor GC and evacuated young operands!

#### Decision: `keel_gc_core.{h,c}` Arena Representation (Option A vs Option B)

Two choices exist for how `KeelRtHeader` relates to `KeelGcCoreArena` (`runtime/native/keel_gc_core.h:30-34`):

| Aspect | Option A (Recommended): Keep `KeelGcCoreArena { base, cap, used }` Untouched | Option B: Refactor `KeelGcCoreArena` to `{ base, cur, end }` |
| --- | --- | --- |
| `keel_gc_core.{h,c}` diff | **0 lines changed** (9-symbol perimeter 100% preserved) | Header + `nursery_alloc` + `poison_nursery` modified |
| `proofs/fv3b/` renewal cost | **0 proof edits** (all 24 `FV-3b` theorems remain green unchanged) | Regenerate `keel_gc_core_clight.v`; re-prove `gc_core_specs.v`, `verif_alloc_align.v`, `gc_refinement_model.v`, `gc_refinement.v` |
| Runtime sync cost | 1 subtraction (`used = (size_t)(cur - base)`) only on slow path / minor GC entry (never on fast path) | Zero conversion |
| Pointer-provenance risk in CompCert | Zero (stays purely integer offsets in verified C core) | Requires `Ptrofs` pointer-difference bounds in VST |

**Decision (Accepted)**: Adopt **Option A** for ABI v2 and remove the duplicate `rt->nursery_used` field from `struct KeelRt`. `keel_gc_core.{h,c}` remains completely untouched and 100% covered by the existing 24 `FV-3b` theorems. `rt->hdr.nursery_cur` is the single live bump-pointer source of truth in `struct KeelRt`, and `keel_gc.c` constructs a temporary `KeelGcCoreArena { rt->nursery_base, rt->nursery_cap, (size_t)(rt->hdr.nursery_cur - rt->nursery_base) }` at C slow-path and `keel_gc_minor_only` boundaries so pointer and offset state can never drift. Option B is recorded as a rejected alternative (avoiding unnecessary `FV-3b` / CompCert `Ptrofs` churn).

---

### 3.3 Unboxed Primitive Numeric Arrays (`List[Int]`, `List[Float]`)

#### Polymorphism-Preserving Representation

Keel compiles generic functions (`fn len[T](xs: List[T]) -> Int`, `fn get[T](xs: List[T], i: Int) -> Option[T]`) uniformly without full monomorphization. Therefore, `List[Int]` and `List[Float]` **must remain `KEEL_OBJ_LIST` objects** at the `KeelVal` level, while specializing their backing storage buffer:

1. **New `KeelObjKind` tags (`runtime/native/keel_rt_internal.h`)**:
   - Keep `KEEL_OBJ_SIMD = 29` reserved for `exp/portable-simd` (zero enum-tag collision).
   - Add:
     - `KEEL_OBJ_I64_ARRAY = 30`
     - `KEEL_OBJ_F64_ARRAY = 31`

2. **Backing Buffer Structs (`runtime/native/keel_rt_internal.h`)**:
   ```c
   typedef struct KeelObjI64Array {
       KeelObjHdr hdr;
       size_t cap;
       int64_t items[]; /* flexible: cap elements, 8 bytes/elem */
   } KeelObjI64Array;

   typedef struct KeelObjF64Array {
       KeelObjHdr hdr;
       size_t cap;
       uint64_t items[]; /* IEEE-754 binary64 bit patterns, 8 bytes/elem */
   } KeelObjF64Array;
   ```
   Storing `uint64_t` bit patterns in `KeelObjF64Array` guarantees exact preservation of `-0.0` vs `+0.0` and quiet/signaling `NaN` bit patterns across copying GC (`memcpy`), `Float.to_bits()`, structural equality (`-0.0 == +0.0`, `NaN != NaN`), and shadow-graph hashing.

3. **Unified `KeelObjList` Header**:
   ```c
   typedef struct KeelObjList {
       KeelObjHdr hdr;
       size_t len;
       KeelObjHdr *buf; /* NULL, KEEL_OBJ_VAL_ARRAY, KEEL_OBJ_I64_ARRAY, or KEEL_OBJ_F64_ARRAY */
   } KeelObjList;
   ```
   - `sizeof(KeelObjList)` and field offsets are **identical** to ABI v1 (only the C pointer type of slot `buf` generalizes from `KeelObjValArray *` to `KeelObjHdr *`).
   - Every generic operation (`len`, `get`, `index`, `push`, `set`, `concat`, `slice`, `map`, `fold`, `==`, `hash`, `par.map`) checks `buf->kind` in O(1):
     - `KEEL_OBJ_I64_ARRAY`: reads `int64_t` and boxes `keel_val_int(v)` when returning generic `KeelVal`; unboxes `val.payload` on `push`/`set` (and widens to `KEEL_OBJ_VAL_ARRAY` only if a non-`KEEL_VAL_INT` value were ever stored, which well-typed IR prevents).
     - `KEEL_OBJ_F64_ARRAY`: reads `uint64_t` bits and boxes `keel_val_float_bits(b)`.
     - `KEEL_OBJ_VAL_ARRAY`: unchanged ABI v1 path.

4. **Additive `KeelLayoutKind` Hints (`runtime/native/keel_rt.h` & `compiler/llvm/llvm_abi.keel`)**:
   ```c
   KEEL_LAYOUT_LIST_I64     = 8,
   KEEL_LAYOUT_LIST_F64     = 9,
   KEEL_LAYOUT_MUT_LIST_I64 = 10,
   KEEL_LAYOUT_MUT_LIST_F64 = 11
   ```
   - `llvm_abi.layout_of_ty` inspects `IrTy.TList(elem)` / `IrTy.TMutList(elem)` directly:
     - `TList(TInt)` -> `KEEL_LAYOUT_LIST_I64`
     - `TList(TFloat)` -> `KEEL_LAYOUT_LIST_F64`
     - `TMutList(TInt)` -> `KEEL_LAYOUT_MUT_LIST_I64`
     - `TMutList(TFloat)` -> `KEEL_LAYOUT_MUT_LIST_F64`
     - All other `TList(T)` / `TMutList(T)` -> `KEEL_LAYOUT_LIST` / `KEEL_LAYOUT_MUT_LIST`.
   - Add specialized runtime/LLVM fast paths for `ListMake` on known `TInt`/`TFloat` element types and monomorphic `Index`/`get`/`set`/`push` on `TList(TInt|TFloat)` / `TMutList(TInt|TFloat)` (with a 1-instruction `buf->kind == KEEL_OBJ_I64_ARRAY` guard falling back to generic `keel_rt_index` if a list originated from a generic `List[T]` producer).
   - **Zero IR / `KMI1` / `FV-4` changes**: `IrTy`, `Opcode`, `ir_codec.keel`, and `ir_validate*.keel` remain completely untouched!

5. **GC & Shadow-Check Integration (`runtime/native/keel_gc.c`)**:
   - In `visit_obj_children`:
     - `KEEL_OBJ_LIST`: visits `l->buf` via `visit_ptr(trace, &l->buf)` (identical single-edge traversal).
     - `KEEL_OBJ_I64_ARRAY` / `KEEL_OBJ_F64_ARRAY`: **zero child pointer visits**! Under `#ifdef KEEL_DEBUG_GC`, feed `(arr->cap, raw scalar bytes)` into `shadow_word`/`shadow_bytes` so `KEEL_GC_SHADOW_CHECK=1` verifies bit-exact preservation across every minor/major collection.
   - Write barriers: mutating an element inside `KEEL_OBJ_I64_ARRAY` or `KEEL_OBJ_F64_ARRAY` writes only raw scalars (no heap pointers), so **zero write-barrier checks are needed** on element writes (write barrier is only needed when `KeelObjList.buf` itself is replaced during buffer growth!).

---

## 4. Formal Verification Renewal Plan (`make -C proofs verify`)

All 7 gates of [proofs/TCB.md](../../proofs/TCB.md) §3 must pass in the isolated `proofs/_opam` switch (Rocq 9.1.1, Iris 4.5.0, CompCert 3.17, VST 3.2beta) with `Admitted = 0` and zero unapproved axioms:

| Proof Component | Impact Under ABI v2 (Option A) | Required Updates |
| --- | --- | --- |
| `proofs/cabi_check/` | **Required** | Re-run `clightgen -normalize` on `runtime/native/keel_cabi_check.c` -> update `keel_cabi_check_clight.v`; update `abi_version == 2` constant in `cabi_check_specs.v` and `verif_cabi_module.v` (`cabi_check_module_verified`). |
| `proofs/fv3a/` | **Additive (Small)** | Add scalar-only array object-kind lemma / example in `gc_model.v` / `gc_soundness.v` confirming `obj_fields = []` arrays satisfy `m3_fv3a_minor_gc_isomorphism` and `m3_fv3a_major_gc_soundness` with zero remset entries. |
| `proofs/fv3b/` | **Zero churn (Option A)** | `keel_gc_core.{h,c}` untouched -> all 24 `FV-3b` theorems and `check-clight` on `keel_gc_core.c` stay green unmodified. *(If Option B is chosen later, regenerate `keel_gc_core_clight.v` and update `gc_core_specs.v`, `verif_alloc_align.v`, `gc_refinement_model.v`, `gc_refinement.v`.)* |
| `proofs/fv4/` | **Zero churn** | `IrTy`, `Opcode`, and `KMI1` unchanged -> `check-extract`, `check-oracle` (37/37), and `check-diff` (34/34) stay green unmodified. |
| `proofs/fv1/`, `proofs/fv2/` | **Zero churn** | 5-Axis Core and concurrency primitives untouched. |

Verification command:
```sh
opam exec --switch=./proofs -- make -C proofs verify
```

---

## 5. Seed Regeneration, Clean Bootstrap & Stage 0 Oracle Cutover (`INV-048`, `INV-049`)

Because ABI v2 changes `KEEL_NATIVE_ABI_VERSION` (`1 -> 2`), the Stage 1 bootstrap seed IR (`seed-*.ll.xz`) and `runtime_snapshot/` MUST be regenerated atomically in the ABI v2 branch:

1. **Pre-cutover build**: Start from the clean ABI v1 compiler (`target/bootstrap/keel`) to compile the updated ABI v2 compiler sources into a transitional ABI v2 `stage2` binary (linked against the updated ABI v2 `runtime/native/*.c`).
2. **Convergence check**: Run `stage2` to emit `stage3.ll` and `stage4.ll`, verifying `stage3.ll == stage4.ll` (byte-identical ABI v2 fixed point across distinct working directories with zero host-path leakage).
3. **Seed & provenance regeneration**:
   - Update `bootstrap/bootstrap.py` (`abi_version == 2`) and `bootstrap/generate_seeds.py` (`abi_version=2`).
   - Run `python3 bootstrap/generate_seeds.py --keel <abi_v2_stage2> --archive-commit <HEAD_SHA>` to regenerate `seed-x86_64-linux.ll.xz`, `seed-arm64-macos.ll.xz`, `seed-x86_64-windows.ll.xz`, `runtime_snapshot/`, `provenance.json`, and `MANIFEST.sha256` atomically.
   - Update `.github/workflows/ci.yml` `--archive-commit` and `docs/invariants.md` (`INV-048`) to the new baseline commit SHA.
4. **Clean-machine verification**:
   - `python3 bootstrap/bootstrap.py --require-no-ocaml --out target/bootstrap/keel` (`stage2.ll == stage3.ll`).
   - `KEEL_REQUIRE_Z3=1 python3 scripts/test_self_hosted.py --keel target/bootstrap/keel` (all suites green, including `test_abi_v05`, `test_gc_smoke` under `KEEL_GC_STRESS=1` + `-DKEEL_DEBUG_GC KEEL_GC_SHADOW_CHECK=1`, `nm` symbol allowlist, and 32-case differential corpus).
   - Rebuild the `v0.7-ocaml-archive` Stage 0 oracle in a separate checkout (per [bootstrap/archive/](../../bootstrap/archive/)) and compare all 32 cases in `tests/differential/corpus.json` against the ABI v2 native compiler.
   - Rebuild the `wasm32-wasip1` Playground compiler via `playground/build.sh` and verify 5-way execution parity.

---

## 6. Sequencing, Benchmarks & Rollback

### Sequencing
1. **Prerequisite (Complete)**: All Wave 1–3 ABI v1 PRs (#5–#8, #10–#13: `fix/win-run-native-hang`, `feat/lsp-inlay-lint-release`, `exp/aegraph-opt`, `exp/proof-hints-opt`, `exp/fip-reuse`, `exp/disentangled-par`, `exp/scoped-stack-arena`, `exp/portable-simd`) are merged on `main` (`e79a521`), so ABI v2 branches cleanly with zero rebase conflicts in `keel_gc.c`, `keel_ops.c`, `keel_rt_internal.h`, and `llvm_emit.keel`.
2. **Solo Window Execution**: Implement `#8 exp/unboxed-arrays-inline-nursery` in one isolated worktree with WSL2 `proofs/` verification active throughout.

### Quantitative Acceptance Targets (`keel-benchmarks`)
- **Numeric array workloads** (`List[Int]` / `List[Float]` / `MutList[Int]` / `MutList[Float]` heavy benchmarks, e.g. `08_nbody_f64` and numeric array microbenchmarks): `>= 1.8×` memory reduction on backing arrays, zero GC pointer scanning on numeric array buffers, measurable wall-time speedup.
- **Allocation-heavy workloads** (`02_gc_trees_barriers`, `03_json_ast_utf8`): measurable wall-time reduction from inline nursery bump-pointer allocation on fixed-size `Record`/`Variant`/`Tuple` allocations, with zero regression on `KEEL_GC_STRESS=1` and `KEEL_GC_SHADOW_CHECK=1`.

### Rollback Plan
- Because ABI v2 lives on a single isolated branch (`exp/unboxed-arrays-inline-nursery`) and bumps `keel-obj-vN` cache keys, reverting the branch cleanly restores ABI v1 with zero cache poisoning or external `keel_cabi_v1` consumer breakage.
