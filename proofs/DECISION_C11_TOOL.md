# M1 Architectural Decision: C11 Verification Tool Selection for `FV-3b` (`keel_gc_core.c`)

- **Date**: 2026-12-15
- **Stage**: M1-FV (C11 GC Proof Blocker Spike)
- **Decision**: **Selected VST 3.2beta (Iris-backed) + CompCert 3.17 Clight (`clightgen`)** over **RefinedC** for `FV-3b`.

## 1. Empirical Comparison on Current Rocq + Iris Ecosystem

| Criterion | VST 3.2beta + CompCert 3.17 Clight | RefinedC (`iris-dev`) |
| --- | --- | --- |
| **Rocq + Iris Unified Stack** | **Released stable packages** on `rocq-released`: `rocq-core 9.1.1`, `rocq-iris 4.5.0`, `rocq-vst-ora 1.2`, `coq-compcert 3.17`, `rocq-vst 3.2beta`. VST 3.2beta is built directly on top of Iris 4.5.0 (`rocq-vst-ora`), sharing the same Iris universe as `FV-1`, `FV-2`, and `FV-3a`. | Requires bleeding-edge `iris-dev` git snapshots (`coq = 9.3.0`, `rocq-iris dev.2026-11-29`, `coq-lithium dev`, `cerberus-lib dev`), pinning the entire repository to unreleased dev commits. |
| **C11 Translation & Drift Prevention** | `clightgen -normalize` directly parses strict-C `runtime/native/keel_gc_core.c` into `proofs/c11_spike/keel_gc_core_clight.v` in < 1 s; `make -C proofs check-clight` enforces exact diff equality in CI. | Requires custom inline `[[rc::...]]` annotations embedded inside C source comments plus Cerberus frontend build. |
| **4-Part GC Blocker Spike** | All 4 mandatory blockers proved (`Admitted = 0`, `coqchk` clean, `Print Assumptions` audited) directly against real `runtime/native/keel_gc_core.c`. | Not required once VST 3.2beta passed all 4 blockers cleanly on released Iris 4.5.0. |
| **Licensing / Shipping** | CompCert `clightgen` is used strictly offline in `proofs/` verification CI (never linked into or shipped with the Keel compiler or runtime binaries). | BSD-3-Clause, but coupled to unreleased dev pins. |

## 2. Real C11 Pointer-Provenance Blocker Caught & Resolved in M1

The M1 spike immediately validated why the spec mandated a real C11 blocker spike before M2 ABI freeze:
1. **Pointer-Provenance Loss in Raw Byte-Copy Loop**: The initial draft of `keel_gc_core_forward_slot` copied promoted objects with a manual `for (size_t i = 0; i < size; i++) to[i] = from[i];` loop over `unsigned char *`. Under CompCert Clight's memory model (`Mem.load Mint8unsigned`), reading a byte of a pointer fragment (`Vptr`) yields `Vundef`, destroying pointer provenance for trailing pointer payloads (such as `KeelObjSlice.buf` or `KeelObjTuple.items`) and forcing raw byte reinterpretation across the `KeelGcCoreHdr` struct.
2. **M1 Structural Resolution Landed in `runtime/native/keel_gc_core.c`**:
   - Copy `KeelGcCoreHdr` fields explicitly (`kind`, `reserved`, `reserved2`, `obj_size`, setting `flags = KEEL_GC_CORE_OLD` and `gc_next = old_list->head`), preserving typed `data_at sh t_hdr` reasoning with zero byte-punning.
   - Copy trailing payload bytes (`size > sizeof(KeelGcCoreHdr)`) via freestanding C11 `memcpy` (`#include <string.h>`), which CompCert `clightgen` translates to `EF_external "memcpy"` (`proofs/c11_spike/keel_gc_core_clight.v:1392`, typed `(tptr tvoid) -> (tptr tvoid) -> tulong -> (tptr tvoid)`). In `FV-3b`, `memcpy` is discharged against VST's standard external `memcpy` specification (requiring non-overlapping valid source/destination byte ranges of length `n` and preserving raw `memval` bytes—including pointer fragments—without C11 strict-aliasing UB); the C library's `memcpy` implementation therefore sits explicitly at the external C11 library trust boundary documented in `proofs/TCB.md`.
3. **Cross-Object Cheney Scan (`scan < free`)**: Using `size_t` worklist cursors (`wl->scan < wl->free_idx`) in `keel_gc_core_cheney_next` eliminates cross-allocation pointer comparison UB in both C11 and CompCert Clight.
4. **UB-Free Forwarding Tag**: Explicit `uint8_t flags` (`KEEL_GC_CORE_FORWARDED`) paired with `KeelGcCoreHdr *gc_next` avoids pointer-bit-punning completely; verified in both `body_forward_slot_forwarded` and `body_forward_slot_promote`.

## 3. Verified M1 Spike Theorems (`proofs/theorems.v`)

- `m1_iris_framing_sanity` — Iris 4.5.0 base logic / IPM sanity in the shared `KeelProofs` project
- `m1_blocker1_cheney_next` — Blocker 1: Cheney worklist `scan < free_idx` loop step
- `m1_blocker2a_forward_slot_forwarded` & `m1_blocker2b_forward_slot_promote` — Blocker 2: UB-free forwarding tag & nursery-to-old evacuation
- `m1_blocker3_rewrite_fat_handle` — Blocker 3: Fat-handle `(base_obj, offset, len)` slot rewrite preserving `offset` and `len`
- `m1_blocker4a_write_barrier`, `m1_blocker4b_sweep_unlink`, `m1_blocker4c_sweep_marked` — Blocker 4: Remembered-set write barrier + old-gen mark-sweep unlink/unmark steps

**Explicit M1 Spike Scope Boundary (Tracked to `FV-3b`)**: `m1_blocker2b_forward_slot_promote` and `m1_blocker3_rewrite_fat_handle` discharge the 24-byte header-sized evacuation path (`hm_size = 24`); generalizing `forward_slot` to arbitrary `size > 24` trailing `memcpy` payloads plus verifying the remaining 4 `keel_gc_core_*` helpers (`checked_align8`, `nursery_alloc`, `mark_slot`, `poison_nursery`) and full Iris `FV-3a` refinement are tracked directly in Stage `FV-3b`.
