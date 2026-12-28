(** Top-level theorem ledger for Keel v0.7 Formal Verification.
    Every named theorem here is audited by `coqchk` and `Print Assumptions`
    against `proofs/approved_axioms.txt` with zero unproven obligations. *)

From KeelProofs Require Export iris_sanity.
From KeelProofs.c11_spike Require Export verif_gc_core_spike.
From KeelProofs.fv1 Require Export soundness never_exhaustiveness.
From KeelProofs.fv2 Require Export csl_soundness quiescence_soundness.
From KeelProofs.fv3a Require Export gc_soundness.
From KeelProofs.fv3b Require Export gc_refinement.
From KeelProofs.fv4 Require Export ir_validate_soundness backend_guards_soundness.
From KeelProofs.cabi_check Require Export verif_cabi_check verif_cabi_module.

(* M1 — Iris sanity & 4-part C11 GC blocker spike (VST 3.2beta + CompCert 3.17) *)
Definition m1_iris_framing_sanity := @keel_iris_framing_sanity.
Definition m1_blocker1_cheney_next := body_cheney_next.
Definition m1_blocker2a_forward_slot_forwarded := body_forward_slot_forwarded.
Definition m1_blocker2b_forward_slot_promote := body_forward_slot_promote.
Definition m1_blocker3_rewrite_fat_handle := body_rewrite_fat_handle_promote.
Definition m1_blocker4a_write_barrier := body_write_barrier_record.
Definition m1_blocker4b_sweep_unlink := body_sweep_step_unlink.
Definition m1_blocker4c_sweep_marked := body_sweep_step_marked.

(* M2 + v0.8b — FV-1: 5-Axis Core Semantic Type Soundness & Opacity Erasure (Rocq 9.1.1 + Iris 4.5.0) *)
Definition m2_fv1_data_subset_sendable := fv1_data_subset_sendable.
Definition m2_fv1_type_safety := @fv1_type_safety.
Definition m2_fv1_effect_soundness := @fv1_effect_soundness.
Definition m2_fv1_scoped_laws_soundness := fv1_scoped_laws_soundness.
Definition m2_fv1_witness_dispatch_soundness := @fv1_witness_dispatch_soundness.
Definition v08b_fv1_opacity_erasure_soundness := fv1_opacity_erasure_soundness.
Definition v09a_fv1_zero_axis_caps_and_views_soundness := fv1_zero_axis_caps_and_views_soundness.
Definition v09b_fv1_never_exhaustiveness_soundness := fv1_never_exhaustiveness_soundness.

(* M3 — FV-3a: Iris 4.5.0 Abstract Generational GC Soundness *)
Definition m3_fv3a_write_barrier_remset_complete := fv3a_write_barrier_remset_complete.
Definition m3_fv3a_minor_gc_isomorphism := fv3a_minor_gc_isomorphism.
Definition m3_fv3a_major_gc_soundness := fv3a_major_gc_soundness.
Definition m3_fv3a_gc_lifecycle_soundness := fv3a_gc_lifecycle_soundness.
Definition m3_fv3a_iris_gc_trace_soundness := @fv3a_iris_gc_trace_soundness.
Definition v2_fv3a_scalar_only_array_gc_sound := fv3a_scalar_only_array_gc_sound.
Definition w71_fv3a_leaf_pretenuring_sound := fv3a_leaf_pretenuring_sound.
Definition w71_fv3a_large_block_pool_sound := fv3a_large_block_pool_sound.

(* M3 + Wave 7.1 — FV-4: Rocq Ir_validate Soundness, Auto-Transient Non-Escape & Backend Guards *)
Definition m3_fv4_ssa_typing_sound := fv4_ssa_typing_sound.
Definition m3_fv4_inv019_inv036_sound := fv4_inv019_inv036_sound.
Definition m3_fv4_root_map_and_barrier_sound := fv4_root_map_and_barrier_sound.
Definition v09a_fv4_closure_sound := fv4_v09a_closure_sound.
Definition w71_fv4_auto_transient_mutlist_non_escape_sound := fv4_auto_transient_mutlist_non_escape_sound.
Definition w71_loop_guard_v2_bounds_and_nsw_sound := fv4_loop_guard_v2_bounds_and_nsw_sound.
Definition w71_push_byte_batch_or_guard_sound := fv4_push_byte_batch_or_guard_sound.

(* M4 — FV-2: Iris 4.5.0 Concurrent Separation Logic (CSL) Soundness *)
Definition m4_fv2_atomic_mutex_race_freedom := fv2_atomic_mutex_race_freedom.
Definition m4_fv2_mutex_guard_law3_and_poisoning := fv2_mutex_guard_law3_and_poisoning.
Definition m4_fv2_channel_sendable_transfer := fv2_channel_sendable_transfer.
Definition m4_fv2_async_scope_lifo_cancellation := fv2_async_scope_lifo_cancellation.
Definition m4_fv2_defer_and_recover_cancel_preservation := fv2_defer_and_recover_cancel_preservation.
Definition gamma_p3_quiescence_conservation := gamma_p3_quiescence_conservation_sound.

(* v0.7 Final Delivery Gate — FV-3b: Deductive C11 GC Core Verification & FV-3a Refinement *)
Definition fv3b_gc_core_bridge_constants := fv3b_bridge_constants.
Definition fv3b_gc_core_bridge_flags_has := fv3b_bridge_flags_has.
Definition fv3b_gc_core_bridge_align8 := fv3b_bridge_align8.
Definition fv3b_gc_core_bridge_nursery_alloc_ok := fv3b_bridge_nursery_alloc_ok.
Definition fv3b_gc_core_all_9_verified := fv3b_all_9_c11_functions_verified.
Definition fv3b_gc_core_checked_align8 := fv3b_c11_checked_align8.
Definition fv3b_gc_core_poison_nursery := fv3b_c11_poison_nursery.
Definition fv3b_gc_core_nursery_alloc := fv3b_c11_nursery_alloc.
Definition fv3b_gc_core_cheney_next := fv3b_c11_cheney_next.
Definition fv3b_gc_core_mark_slot := fv3b_c11_mark_slot.
Definition fv3b_gc_core_sweep_step := fv3b_c11_sweep_step.
Definition fv3b_gc_core_write_barrier := fv3b_c11_write_barrier.
Definition fv3b_gc_core_forward_slot := fv3b_c11_forward_slot.
Definition fv3b_gc_core_rewrite_fat_handle := fv3b_c11_rewrite_fat_handle.
Definition fv3b_gc_core_nursery_alloc_refines := fv3b_nursery_alloc_refines_fv3a.
Definition fv3b_gc_core_write_barrier_refines := fv3b_write_barrier_refines_fv3a.
Definition fv3b_gc_core_forward_slot_refines := fv3b_forward_slot_refines_fv3a.
Definition fv3b_gc_core_rewrite_fat_handle_refines := fv3b_rewrite_fat_handle_refines_fv3a.
Definition fv3b_gc_core_cheney_next_refines := fv3b_cheney_next_refines_fv3a.
Definition fv3b_gc_core_poison_nursery_refines := fv3b_poison_nursery_refines_fv3a.
Definition fv3b_gc_core_mark_slot_refines := fv3b_mark_slot_refines_fv3a.
Definition fv3b_gc_core_sweep_step_refines := fv3b_sweep_step_refines_fv3a.
Definition fv3b_gc_core_concrete_trace_refines_fv3a := fv3b_concrete_trace_refines_fv3a.
Definition fv3b_gc_core_iris_refinement := @fv3b_iris_gc_refinement.

(* v0.9a follow-up — Strict-C11 VST perimeter verification for `keel_cabi_check.{h,c}` *)
Definition cabi_check_rune_verified := body_cabi_check_rune.
Definition cabi_check_flex_align8_verified := body_cabi_check_flex_align8.
Definition cabi_check_utf8_verified := body_cabi_check_utf8.
Definition cabi_check_fail_verified := body_cabi_check_fail.
Definition cabi_check_module_verified := body_cabi_check_module.
