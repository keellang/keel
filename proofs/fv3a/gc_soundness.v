(** FV-3a: Top-Level Soundness Theorems for Keel Generational GC.

    Exports four closed, machine-checked theorems (zero unproven obligations) audited by
    `coqchk` and `Print Assumptions` in `proofs/theorems.v`:
    1. `fv3a_write_barrier_remset_complete` — Every mutator field write with the
       generational write barrier preserves `gc_wf`, `remset_complete`, and
       `no_dangling`.
    2. `fv3a_minor_gc_isomorphism` — Minor Cheney evacuation + nursery poison
       preserves `gc_wf`, leaves `gc_nursery = ∅` and `gc_remset = ∅` (zero
       stale nursery pointers), preserves reachable heap graph isomorphism
       `heap_iso`, and keeps every rooted fat handle `(base, off, len)` valid at
       `(φ base, off, len)` with unchanged `off` and `len`.
    3. `fv3a_major_gc_soundness` — Major GC (minor evacuation + old-gen
       mark-sweep) preserves `gc_wf` and `heap_iso`, reclaims ONLY unreachable
       old objects, clears all mark bits, and preserves all live fat handles.
    4. `fv3a_gc_lifecycle_soundness` — Arbitrary multi-step mutator + GC traces
       starting from `empty_gc_state` preserve `gc_wf` (disjoint generations,
       valid header flags, remembered-set completeness, zero dangling pointers),
       both purely and via Iris 4.5.0 ghost-state frame-preserving updates. *)

From stdpp Require Import gmap list numbers relations.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From KeelProofs.fv3a Require Import gc_model gc_invariants.
Import KeelGcModel.

(* -------------------------------------------------------------------------- *)
(* Theorem 1: Write-Barrier Remembered-Set Completeness                       *)
(* -------------------------------------------------------------------------- *)

Theorem fv3a_write_barrier_remset_complete s owner idx v s' :
  gc_wf s ->
  write_field_with_barrier s owner idx v s' ->
  gc_wf s' ∧ remset_complete s' ∧ no_dangling s'.
Proof.
  intros Hwf Hw.
  pose proof (write_field_preserves_wf s owner idx v s' Hwf Hw) as Hwf'.
  split; [exact Hwf' | split; [apply (wf_rem_comp s' Hwf') | apply (wf_no_dangle s' Hwf')]].
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 2: Minor Cheney Copying GC Heap Isomorphism & Fat-Handle Safety    *)
(* -------------------------------------------------------------------------- *)

Theorem fv3a_minor_gc_isomorphism s :
  gc_wf s ->
  exists φ,
    let s' := minor_gc s in
    gc_wf s' ∧
    s'.(gc_nursery) = ∅ ∧
    s'.(gc_remset) = ∅ ∧
    s'.(gc_poisoned) = true ∧
    heap_iso φ s s' ∧
    (forall fr base off len,
       fr ∈ s.(gc_frames) ->
       GVFatHandle base off len ∈ fr ->
       (exists fr', fr' ∈ s'.(gc_frames) ∧ GVFatHandle (φ base) off len ∈ fr') ∧
       φ base ∈ dom s'.(gc_old)).
Proof.
  intros Hwf.
  pose proof (minor_gc_wf_and_iso s Hwf) as Hmin.
  unfold minor_gc.
  destruct (minor_gc_with_map s) as [s' fwd]; simpl in *.
  destruct Hmin as (Hwf' & Hn' & Hr' & Hp' & Hiso).
  exists (minor_gc_phi fwd).
  split; [exact Hwf'|].
  split; [exact Hn'|].
  split; [exact Hr'|].
  split; [exact Hp'|].
  split; [exact Hiso|].
  intros fr base off len Hfr Hfh.
  assert (Hfr' : map_vals (minor_gc_phi fwd) fr ∈ s'.(gc_frames)).
  { rewrite (iso_frames _ _ _ Hiso). apply list_elem_of_fmap. eauto. }
  assert (Hfh' : GVFatHandle (minor_gc_phi fwd base) off len ∈ map_vals (minor_gc_phi fwd) fr).
  { unfold map_vals. apply list_elem_of_fmap. exists (GVFatHandle base off len). split; done. }
  split; [exists (map_vals (minor_gc_phi fwd) fr); auto|].
  pose proof (proj1 (wf_no_dangle s' Hwf')) as Hnd'.
  unfold frames_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfr').
  unfold vals_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfh').
  unfold val_in_dom in Hnd'; simpl in Hnd'.
  rewrite Hn' dom_empty_L union_empty_l_L in Hnd'. exact Hnd'.
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 3: Major Old-Gen Mark-Sweep Soundness                              *)
(* -------------------------------------------------------------------------- *)

Theorem fv3a_major_gc_soundness s :
  gc_wf s ->
  exists φ,
    let s1 := minor_gc s in
    let s2 := major_gc s in
    gc_wf s2 ∧
    s2.(gc_nursery) = ∅ ∧
    s2.(gc_remset) = ∅ ∧
    heap_iso φ s s2 ∧
    (forall l, l ∈ dom s1.(gc_old) -> l ∉ dom s2.(gc_old) -> ~ reachable s1 l) ∧
    (forall fr base off len,
       fr ∈ s.(gc_frames) ->
       GVFatHandle base off len ∈ fr ->
       (exists fr', fr' ∈ s2.(gc_frames) ∧ GVFatHandle (φ base) off len ∈ fr') ∧
       φ base ∈ dom s2.(gc_old)).
Proof.
  intros Hwf.
  pose proof (major_gc_wf_and_iso s Hwf) as Hmaj.
  unfold major_gc, minor_gc.
  destruct (minor_gc_with_map s) as [s1 fwd]; simpl in *.
  set (s2 := major_gc_on_old s1) in *.
  destruct Hmaj as (Hwf2 & Hn2 & Hr2 & Hiso2 & Hrecl).
  exists (minor_gc_phi fwd).
  split; [exact Hwf2|].
  split; [exact Hn2|].
  split; [exact Hr2|].
  split; [exact Hiso2|].
  split; [exact Hrecl|].
  intros fr base off len Hfr Hfh.
  assert (Hfr' : map_vals (minor_gc_phi fwd) fr ∈ s2.(gc_frames)).
  { rewrite (iso_frames _ _ _ Hiso2). apply list_elem_of_fmap. eauto. }
  assert (Hfh' : GVFatHandle (minor_gc_phi fwd base) off len ∈ map_vals (minor_gc_phi fwd) fr).
  { unfold map_vals. apply list_elem_of_fmap. exists (GVFatHandle base off len). split; done. }
  split; [exists (map_vals (minor_gc_phi fwd) fr); auto|].
  pose proof (proj1 (wf_no_dangle s2 Hwf2)) as Hnd'.
  unfold frames_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfr').
  unfold vals_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfh').
  unfold val_in_dom in Hnd'; simpl in Hnd'.
  rewrite Hn2 dom_empty_L union_empty_l_L in Hnd'. exact Hnd'.
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 4: End-to-End Multi-Step GC Lifecycle Soundness (Pure + Iris)      *)
(* -------------------------------------------------------------------------- *)

Lemma gc_step_preserves_wf s s' :
  gc_wf s -> gc_step s s' -> gc_wf s'.
Proof.
  intros Hwf Hstep. inversion Hstep; subst.
  - eapply alloc_nursery_preserves_wf; eauto.
  - eapply root_fat_handle_preserves_wf; eauto.
  - eapply pop_root_preserves_wf; eauto.
  - eapply write_field_preserves_wf; eauto.
  - destruct (fv3a_minor_gc_isomorphism s Hwf) as (_ & Hwf' & _). exact Hwf'.
  - destruct (fv3a_major_gc_soundness s Hwf) as (_ & Hwf' & _). exact Hwf'.
Qed.

Lemma gc_rtc_preserves_wf s1 s2 :
  rtc gc_step s1 s2 -> gc_wf s1 -> gc_wf s2.
Proof.
  intros Hrtc. induction Hrtc as [s | s1 s2 s3 Hstep _ IH]; intros Hwf1.
  - exact Hwf1.
  - apply IH. eapply gc_step_preserves_wf; eauto.
Qed.

Theorem fv3a_gc_lifecycle_soundness s :
  rtc gc_step empty_gc_state s ->
  gc_wf s ∧ remset_complete s ∧ no_dangling s.
Proof.
  intros Hrtc.
  pose proof (gc_rtc_preserves_wf empty_gc_state s Hrtc empty_gc_state_wf) as Hwf.
  split; [exact Hwf | split; [apply (wf_rem_comp s Hwf) | apply (wf_no_dangle s Hwf)]].
Qed.

(* Iris 4.5.0 ghost-state lifting across arbitrary multi-step mutator + GC traces *)
Theorem fv3a_iris_gc_trace_soundness `{!gcGS Σ} s1 s2 :
  rtc gc_step s1 s2 ->
  gc_inv s1 -∗ gc_client s1 ==∗ gc_inv s2 ∗ gc_client s2 ∗ ⌜gc_wf s2⌝.
Proof.
  intros Hrtc. induction Hrtc as [s | s1 s2 s3 Hstep _ IH].
  - iIntros "Hinv Hcli".
    iDestruct (gc_inv_agree with "Hinv Hcli") as %[_ Hwf].
    iModIntro. iSplitL "Hinv"; [done | iSplitL "Hcli"; [done | by iPureIntro]].
  - iIntros "Hinv Hcli".
    iMod (gc_fupd_step s1 s2 Hstep with "Hinv Hcli") as "(Hinv & Hcli & _)".
    iApply (IH with "Hinv Hcli").
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 5 (ABI v2 / INV-066): Scalar-Only Numeric Arrays Need Zero Barriers*)
(* -------------------------------------------------------------------------- *)

Theorem fv3a_scalar_only_array_gc_sound s owner idx n s' (φ : loc -> loc) (ns : list Z) :
  gc_wf s ->
  write_field_with_barrier s owner idx (GVScalar n) s' ->
  write_barrier_needed s owner (GVScalar n) = false ∧
  s'.(gc_remset) = s.(gc_remset) ∧
  gc_wf s' ∧ remset_complete s' ∧ no_dangling s' ∧
  vals_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) (map GVScalar ns) ∧
  map_vals φ (map GVScalar ns) = map GVScalar ns.
Proof.
  intros Hwf Hw.
  assert (Hwb : write_barrier_needed s owner (GVScalar n) = false).
  { unfold write_barrier_needed. destruct (s.(gc_old) !! owner); reflexivity. }
  assert (Hrem : s'.(gc_remset) = s.(gc_remset)).
  { destruct Hw as [_ Hw].
    destruct (s.(gc_nursery) !! owner) as [on|].
    - rewrite Hw; reflexivity.
    - destruct (s.(gc_old) !! owner) as [oo|]; [|contradiction].
      cbv zeta in Hw. rewrite Hwb in Hw. rewrite Hw; reflexivity. }
  pose proof (fv3a_write_barrier_remset_complete s owner idx (GVScalar n) s' Hwf Hw)
    as (Hwf' & Hrc' & Hnd').
  assert (Hdom : vals_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) (map GVScalar ns)).
  { unfold vals_in_dom. induction ns as [|z zs IH]; simpl; constructor; [exact I | exact IH]. }
  assert (Hmap : map_vals φ (map GVScalar ns) = map GVScalar ns).
  { clear Hdom. unfold map_vals. induction ns as [|z zs IH]; simpl; [reflexivity | f_equal; exact IH]. }
  split; [exact Hwb | split; [exact Hrem | split; [exact Hwf' | split; [exact Hrc' | split; [exact Hnd' | split; [exact Hdom | exact Hmap]]]]]].
Qed.
