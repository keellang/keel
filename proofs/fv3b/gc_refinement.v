(** FV-3b Top-Level C11 Generational GC Verification & Refinement to FV-3a.

    Ties together:
    1. All 9 frozen-perimeter C11 functions of `runtime/native/keel_gc_core.c`
       deductively verified in VST 3.2beta + CompCert 3.17 under a single
       unified `Gprog_gc_core` (including arbitrary-size `size >= 24` raw
       `memval` payload copying via `memcpy` preserving pointer provenance).
    2. Exact definitional bridge lemmas equating VST `gc_core_specs` constants,
       bitmasks, alignment, and capacity predicates to the pure Rocq concrete
       model `KeelGcCoreRefinement` (recursively `coqchk`-checked, 0 axioms).
    3. End-to-end concrete-to-abstract refinement theorems connecting the
       verified C11 operations to `FV-3a` (`gc_wf`, `remset_complete`,
       `no_dangling`, Cheney evacuation + fat-handle offset/len preservation,
       old-gen mark-sweep, and Iris 4.5.0 `gcGS Σ` trace soundness). *)

From VST.floyd Require Import proofauto compat.
Import NoOracle.
From KeelProofs.c11_spike Require Import keel_gc_core_clight.
From KeelProofs.fv3b Require Import
  gc_core_specs
  verif_alloc_align
  verif_barrier_mark_sweep
  verif_forward
  gc_refinement_model.

(* ========================================================================= *)
(* 1. Exact Bridge: VST gc_core_specs <-> Pure Rocq KeelGcCoreRefinement     *)
(* ========================================================================= *)

Theorem fv3b_bridge_constants :
  KEEL_GC_CORE_OLD_Z = KeelGcCoreRefinement.C_FLAG_OLD /\
  KEEL_GC_CORE_MARKED_Z = KeelGcCoreRefinement.C_FLAG_MARKED /\
  KEEL_GC_CORE_REMEMBERED_Z = KeelGcCoreRefinement.C_FLAG_REMEMBERED /\
  KEEL_GC_CORE_FORWARDED_Z = KeelGcCoreRefinement.C_FLAG_FORWARDED /\
  KEEL_HDR_SIZE_Z = KeelGcCoreRefinement.C_HDR_SIZE /\
  Int64.max_unsigned = KeelGcCoreRefinement.C_SIZE_MAX.
Proof.
  repeat split; reflexivity.
Qed.

Theorem fv3b_bridge_flags_has (fl bit : Z) :
  flags_has fl bit = KeelGcCoreRefinement.c_flags_has fl bit.
Proof.
  reflexivity.
Qed.

Theorem fv3b_bridge_align8 (sz : Z) :
  align8_z sz = KeelGcCoreRefinement.c_align8 sz.
Proof.
  unfold align8_z, align8_clamped, KeelGcCoreRefinement.c_align8,
         KeelGcCoreRefinement.c_align8_clamped, KEEL_HDR_SIZE_Z,
         KeelGcCoreRefinement.C_HDR_SIZE.
  reflexivity.
Qed.

Theorem fv3b_bridge_nursery_alloc_ok (used cap sz : Z) :
  nursery_alloc_ok used cap sz = KeelGcCoreRefinement.c_nursery_alloc_ok used cap sz.
Proof.
  unfold nursery_alloc_ok, KeelGcCoreRefinement.c_nursery_alloc_ok,
         KEEL_HDR_SIZE_Z, KeelGcCoreRefinement.C_HDR_SIZE.
  reflexivity.
Qed.

(* ========================================================================= *)
(* 2. Unified VST 3.2beta Verification of All 9 Frozen C11 Functions         *)
(* ========================================================================= *)

Definition fv3b_c11_checked_align8 := body_checked_align8.
Definition fv3b_c11_poison_nursery := body_poison_nursery.
Definition fv3b_c11_nursery_alloc := body_nursery_alloc.
Definition fv3b_c11_cheney_next := verif_barrier_mark_sweep.body_cheney_next.
Definition fv3b_c11_mark_slot := body_mark_slot.
Definition fv3b_c11_sweep_step := body_sweep_step.
Definition fv3b_c11_write_barrier := body_write_barrier.
Definition fv3b_c11_forward_slot := body_forward_slot.
Definition fv3b_c11_rewrite_fat_handle := body_rewrite_fat_handle.

Record fv3b_c11_gc_core_verified : Prop := mkFv3bC11GcCoreVerified {
  fv3b_v_checked_align8 :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_checked_align8 checked_align8_spec;
  fv3b_v_poison_nursery :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_poison_nursery poison_nursery_spec;
  fv3b_v_nursery_alloc :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_nursery_alloc nursery_alloc_spec;
  fv3b_v_cheney_next :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_cheney_next cheney_next_spec;
  fv3b_v_mark_slot :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_mark_slot mark_slot_spec;
  fv3b_v_sweep_step :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_sweep_step sweep_step_spec;
  fv3b_v_write_barrier :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_write_barrier write_barrier_spec;
  fv3b_v_forward_slot :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_forward_slot forward_slot_spec;
  fv3b_v_rewrite_fat_handle :
    semax_body Vprog Gprog_gc_core f_keel_gc_core_rewrite_fat_handle rewrite_fat_handle_spec;
}.

Theorem fv3b_all_9_c11_functions_verified : fv3b_c11_gc_core_verified.
Proof.
  exact (mkFv3bC11GcCoreVerified
    body_checked_align8
    body_poison_nursery
    body_nursery_alloc
    verif_barrier_mark_sweep.body_cheney_next
    body_mark_slot
    body_sweep_step
    body_write_barrier
    body_forward_slot
    body_rewrite_fat_handle).
Qed.

(* ========================================================================= *)
(* 3. Concrete-to-Abstract Refinement to FV-3a & Iris 4.5.0 Trace Soundness  *)
(* ========================================================================= *)

Definition fv3b_nursery_alloc_refines_fv3a :=
  KeelGcCoreRefinement.c_nursery_alloc_refines.

Definition fv3b_write_barrier_refines_fv3a :=
  KeelGcCoreRefinement.c_write_barrier_refines.

Definition fv3b_forward_slot_refines_fv3a :=
  KeelGcCoreRefinement.c_forward_loc_refines.

Definition fv3b_rewrite_fat_handle_refines_fv3a :=
  KeelGcCoreRefinement.c_rewrite_fat_handle_refines.

Definition fv3b_cheney_next_refines_fv3a :=
  KeelGcCoreRefinement.c_cheney_next_refines.

Definition fv3b_poison_nursery_refines_fv3a :=
  KeelGcCoreRefinement.c_poison_nursery_refines.

Definition fv3b_mark_slot_refines_fv3a :=
  KeelGcCoreRefinement.c_mark_loc_refines.

Definition fv3b_sweep_step_refines_fv3a :=
  KeelGcCoreRefinement.c_sweep_chain_refines.

Definition fv3b_concrete_trace_refines_fv3a :=
  KeelGcCoreRefinement.fv3b_model_concrete_trace_refines_fv3a.

Definition fv3b_iris_gc_refinement :=
  @KeelGcCoreRefinement.fv3b_model_iris_trace_refinement.
