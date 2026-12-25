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

(* -------------------------------------------------------------------------- *)
(* Theorem 6 (Wave 7.1 / Wave 6.5): Direct Old-Gen Leaf Pretenuring Soundness *)
(* -------------------------------------------------------------------------- *)

Lemma is_leaf_fields_in_dom D fields :
  is_leaf_fields fields -> vals_in_dom D fields.
Proof.
  intros H. unfold vals_in_dom. eapply Forall_impl; [exact H|].
  intros v Hv. unfold val_in_dom. rewrite Hv. exact I.
Qed.

Lemma is_leaf_fields_map_id φ fields :
  is_leaf_fields fields -> map_vals φ fields = fields.
Proof.
  intros H. unfold map_vals. induction H as [|v rest Hv Hrest IH]; simpl; [reflexivity|].
  destruct v; simpl in *; [f_equal; exact IH | discriminate | discriminate].
Qed.

Lemma alloc_old_leaf_preserves_wf s l kind fields s' :
  gc_wf s ->
  alloc_old_leaf_step s l kind fields s' ->
  gc_wf s'.
Proof.
  intros Hwf (Hfresh & Hleaf & ->).
  destruct Hwf as [Hdisj Hnwf Howf Hrsub Hrcomp (Hfr & Hnd & Hod)].
  assert (HDsub : dom s.(gc_nursery) ∪ dom s.(gc_old) ⊆
                  dom s.(gc_nursery) ∪ dom (<[l := mkGcObj kind true false false None fields]> s.(gc_old))).
  { rewrite dom_insert_L. set_solver. }
  constructor; unfold disjoint_gens, nursery_flags_wf, old_flags_wf,
    remset_subset_old, remset_complete, no_dangling;
    cbn [gc_nursery gc_old gc_remset gc_frames gc_poisoned].
  - rewrite dom_insert_L. set_solver.
  - exact Hnwf.
  - intros k o Hlk. destruct (decide (k = l)) as [->|Hne].
    + rewrite lookup_insert_eq in Hlk. injection Hlk as <-.
      simpl. repeat split; try reflexivity.
      * intros H; discriminate.
      * intros Hrem. exfalso.
        assert (l ∈ dom s.(gc_old)) by set_solver.
        set_solver.
    + rewrite lookup_insert_ne in Hlk; [|done].
      exact (Howf k o Hlk).
  - rewrite dom_insert_L. set_solver.
  - intros k o v c Hlk Hv Hloc Hc.
    destruct (decide (k = l)) as [->|Hne].
    + rewrite lookup_insert_eq in Hlk. injection Hlk as <-. simpl in Hv.
      exfalso. unfold is_leaf_fields in Hleaf. rewrite Forall_forall in Hleaf.
      pose proof (Hleaf v Hv) as Hnone. congruence.
    + rewrite lookup_insert_ne in Hlk; [|done].
      eapply Hrcomp; eauto.
  - repeat split.
    + destruct s.(gc_frames) as [|fr rest] eqn:Hfs.
      * constructor; [constructor; [unfold val_in_dom; simpl; rewrite dom_insert_L; set_solver | constructor] | constructor].
      * inversion Hfr; subst. constructor.
        -- constructor; [unfold val_in_dom; simpl; rewrite dom_insert_L; set_solver
                        | eapply vals_in_dom_mono; [exact HDsub | done]].
        -- eapply frames_in_dom_mono; [exact HDsub | done].
    + intros k o Hlk. eapply vals_in_dom_mono; [exact HDsub | exact (Hnd k o Hlk)].
    + intros k o Hlk. destruct (decide (k = l)) as [->|Hne].
      * rewrite lookup_insert_eq in Hlk. injection Hlk as <-. simpl.
        apply is_leaf_fields_in_dom; exact Hleaf.
      * rewrite lookup_insert_ne in Hlk; [|done].
        eapply vals_in_dom_mono; [exact HDsub | exact (Hod k o Hlk)].
Qed.

Theorem fv3a_leaf_pretenuring_sound s l kind fields s' :
  gc_wf s ->
  alloc_old_leaf_step s l kind fields s' ->
  gc_wf s' ∧
  s'.(gc_nursery) = s.(gc_nursery) ∧
  s'.(gc_remset) = s.(gc_remset) ∧
  l ∉ dom s.(gc_nursery) ∪ dom s.(gc_old) ∧
  s'.(gc_old) !! l = Some (mkGcObj kind true false false None fields) ∧
  (forall l2, ~ heap_edge (all_heap s') l l2) ∧
  reachable s' l ∧
  (* Survives minor GC in place with zero evacuation/forwarding *)
  (exists φ,
     let sm := minor_gc s' in
     gc_wf sm ∧
     heap_iso φ s' sm ∧
     φ l = l ∧
     (exists o_m, sm.(gc_old) !! l = Some o_m ∧
                  o_m.(obj_kind) = kind ∧ o_m.(obj_old) = true ∧ o_m.(obj_fields) = fields)) ∧
  (* Survives major GC with identical kind and scalar payload *)
  (exists o_M,
     (major_gc s').(gc_old) !! l = Some o_M ∧
     o_M.(obj_kind) = kind ∧ o_M.(obj_old) = true ∧ o_M.(obj_fields) = fields).
Proof.
  intros Hwf Hstep.
  pose proof (alloc_old_leaf_preserves_wf s l kind fields s' Hwf Hstep) as Hwf'.
  destruct Hstep as (Hfresh & Hleaf & Hs').
  assert (Hlk_old : s'.(gc_old) !! l = Some (mkGcObj kind true false false None fields)).
  { rewrite Hs'. simpl. rewrite lookup_insert_eq //. }
  assert (Hlk_all : (all_heap s') !! l = Some (mkGcObj kind true false false None fields)).
  { apply all_heap_lookup_old; [apply (wf_disjoint s' Hwf') | exact Hlk_old]. }
  assert (Hroot : root_loc s'.(gc_frames) l).
  { rewrite Hs'. simpl. destruct s.(gc_frames) as [|fr rest].
    - exists [GVObj l], (GVObj l). split; [constructor | split; [constructor | reflexivity]].
    - exists (GVObj l :: fr), (GVObj l). split; [constructor | split; [constructor | reflexivity]]. }
  assert (Hreach : reachable s' l).
  { exists l. split; [exact Hroot | constructor]. }
  assert (Hno_edge : forall l2, ~ heap_edge (all_heap s') l l2).
  { intros l2 (o & v & Ho & Hv & Hvl).
    rewrite Hlk_all in Ho. injection Ho as <-. simpl in Hv.
    unfold is_leaf_fields in Hleaf. rewrite Forall_forall in Hleaf.
    pose proof (Hleaf v Hv) as Hn. congruence. }
  (* Minor GC in-place survival *)
  pose proof (minor_gc_wf_and_iso s' Hwf') as Hmin.
  destruct (minor_gc_with_map s') as [sm fwd] eqn:Hmw.
  assert (Hsm_eq : minor_gc s' = sm) by (unfold minor_gc; rewrite Hmw; reflexivity).
  simpl in Hmin. destruct Hmin as (Hwf_m & Hn_m & Hr_m & Hp_m & Hiso_m).
  assert (Hphi_l : minor_gc_phi fwd l = l).
  { unfold minor_gc_phi.
    destruct (fwd !! l) as [dst|] eqn:Hfwd; [|reflexivity].
    exfalso.
    (* By iso_objs / disjoint_gens, l is in s'.(gc_old), hence not in s'.(gc_nursery),
       whereas minor_gc only forwards nursery locations. Let's derive via cheney_inv! *)
    unfold minor_gc_with_map in Hmw.
    set (st0 := mkCheney s'.(gc_nursery) s'.(gc_old) ∅ [] 0) in *.
    destruct (forward_frames st0 s'.(gc_frames)) as [st1 frames1] eqn:Hff.
    set (st2 := scan_remset_list st1 (elements s'.(gc_remset))) in *.
    set (st3 := cheney_loop (size s'.(gc_nursery)) st2) in *.
    injection Hmw as _ Hfwd_eq.
    assert (Hinv0 : cheney_inv s' st0) by (apply cheney_inv_init; exact Hwf').
    destruct (forward_frames_spec s' st0 s'.(gc_frames) st1 frames1 Hwf' Hinv0
                (proj1 (wf_no_dangle s' Hwf')) Hff) as (Hinv1 & _ & _ & _ & Hold1).
    assert (Hrem_unsc : forall k, k ∈ elements s'.(gc_remset) ->
               exists o0 o_cur, s'.(gc_old) !! k = Some o0 ∧ st1.(ch_old) !! k = Some o_cur ∧
                                o_cur.(obj_fields) = o0.(obj_fields)).
    { intros k Hk. apply elem_of_elements in Hk.
      assert (Hk_old : k ∈ dom s'.(gc_old)) by (apply (wf_rem_sub s' Hwf'); exact Hk).
      apply elem_of_dom in Hk_old as [o0 Ho0].
      exists o0, o0. split; [exact Ho0 | split; [apply (Hold1 k o0 o0 Ho0 Ho0) | reflexivity]]. }
    destruct (scan_remset_list_spec s' st1 (elements s'.(gc_remset)) Hwf' Hinv1
                (NoDup_elements _) Hrem_unsc) as (Hinv2 & _ & _ & Hsc_rem & _).
    assert (Hall_old2 : forall k, old_scanned s' st2 k).
    { intros k. destruct (decide (k ∈ s'.(gc_remset))) as [Hin|Hnot].
      - apply Hsc_rem. apply elem_of_elements; done.
      - apply unscanned_non_remset_old_scanned; done. }
    destruct (cheney_loop_spec (size s'.(gc_nursery)) s' st2 Hwf' Hinv2 Hall_old2)
      as (Hinv3 & _ & _ & _).
    pose proof (ci_fwd_dom s' st3 Hinv3) as Hfdom.
    rewrite Hfwd_eq in Hfdom.
    assert (Hl_nurs : l ∈ dom s'.(gc_nursery)).
    { apply Hfdom. apply elem_of_dom; eauto. }
    assert (Hl_old : l ∈ dom s'.(gc_old)) by (apply elem_of_dom; eauto).
    pose proof (wf_disjoint s' Hwf') as Hdisj'. set_solver. }
  destruct (iso_objs _ _ _ Hiso_m l _ Hreach Hlk_all) as (om & Hom_all & Hom_k & Hom_f).
  rewrite Hphi_l in Hom_all.
  unfold all_heap in Hom_all. rewrite Hn_m lookup_union_r in Hom_all; [|rewrite lookup_empty; reflexivity].
  rewrite (is_leaf_fields_map_id _ fields Hleaf) in Hom_f.
  assert (Hom_old : om.(obj_old) = true) by (apply (wf_old sm Hwf_m l om Hom_all)).
  (* Major GC preservation *)
  pose proof (major_gc_wf_and_iso s' Hwf') as Hmaj.
  rewrite Hmw in Hmaj. simpl in Hmaj.
  destruct Hmaj as (Hwf_M & Hn_M & Hr_M & Hiso_M & _).
  assert (HsM_eq : major_gc s' = major_gc_on_old sm) by (unfold major_gc, minor_gc; rewrite Hmw; reflexivity).
  destruct (iso_objs _ _ _ Hiso_M l _ Hreach Hlk_all) as (oM & HoM_all & HoM_k & HoM_f).
  rewrite Hphi_l in HoM_all.
  unfold all_heap in HoM_all. rewrite Hn_M lookup_union_r in HoM_all; [|rewrite lookup_empty; reflexivity].
  rewrite (is_leaf_fields_map_id _ fields Hleaf) in HoM_f.
  assert (HoM_old : oM.(obj_old) = true) by (apply (wf_old _ Hwf_M l oM HoM_all)).
  split; [exact Hwf'|].
  split; [rewrite Hs'; reflexivity|].
  split; [rewrite Hs'; reflexivity|].
  split; [exact Hfresh|].
  split; [exact Hlk_old|].
  split; [exact Hno_edge|].
  split; [exact Hreach|].
  split.
  - exists (minor_gc_phi fwd). rewrite Hsm_eq.
    split; [exact Hwf_m | split; [exact Hiso_m | split; [exact Hphi_l|]]].
    exists om. split; [exact Hom_all | split; [exact Hom_k | split; [exact Hom_old | exact Hom_f]]].
  - rewrite HsM_eq. exists oM.
    split; [exact HoM_all | split; [exact HoM_k | split; [exact HoM_old | exact HoM_f]]].
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 7 (Wave 7.1 / Wave 6.5): Large-Block Freelist Pool Invariants      *)
(* -------------------------------------------------------------------------- *)

Lemma reachable_in_heap_dom s l :
  gc_wf s -> reachable s l -> l ∈ dom s.(gc_nursery) ∪ dom s.(gc_old).
Proof.
  intros Hwf (r & (fr & v & Hfr & Hv & Hvl) & Hrc).
  destruct (wf_no_dangle s Hwf) as (Hfr_d & Hnd & Hod).
  assert (Hr_in : r ∈ dom s.(gc_nursery) ∪ dom s.(gc_old)).
  { unfold frames_in_dom in Hfr_d. rewrite Forall_forall in Hfr_d. specialize (Hfr_d fr Hfr).
    unfold vals_in_dom in Hfr_d. rewrite Forall_forall in Hfr_d. specialize (Hfr_d v Hv).
    unfold val_in_dom in Hfr_d. rewrite Hvl in Hfr_d. exact Hfr_d. }
  clear fr v Hfr Hv Hvl Hfr_d.
  induction Hrc as [x | x y z Hedge _ IH]; [exact Hr_in|].
  apply IH. destruct Hedge as (o & w & Ho & Hw & Hwl).
  unfold all_heap in Ho.
  destruct (s.(gc_nursery) !! x) as [on|] eqn:Hn.
  - rewrite lookup_union_l' in Ho; [|eauto]. rewrite Hn in Ho. injection Ho as <-.
    pose proof (vals_in_dom_elem _ _ _ (Hnd x on Hn) Hw) as Hwd.
    unfold val_in_dom in Hwd. rewrite Hwl in Hwd. exact Hwd.
  - rewrite lookup_union_r in Ho; [|exact Hn].
    pose proof (vals_in_dom_elem _ _ _ (Hod x o Ho) Hw) as Hwd.
    unfold val_in_dom in Hwd. rewrite Hwl in Hwd. exact Hwd.
Qed.

Lemma pool_alloc_exact_spec s req_sz pool pb pool' :
  large_pool_wf s pool ->
  pool_alloc_exact req_sz pool = (Some pb, pool') ->
  pb.(pb_size) = req_sz ∧
  pool_block_wf s pb ∧
  pb.(pb_loc) ∉ map pb_loc pool' ∧
  large_pool_wf s pool' ∧
  pool_total_bytes pool' + req_sz = pool_total_bytes pool.
Proof.
  revert pool'. induction pool as [|hd tl IH]; intros pool' [Hnd Hfa] Heq; simpl in Heq.
  - discriminate.
  - inversion Hnd as [|? ? Hhd_notin Hnd_tl]; subst.
    inversion Hfa as [|? ? Hhd_wf Hfa_tl]; subst.
    destruct (decide (hd.(pb_size) = req_sz)) as [Hsz | Hne].
    + injection Heq as <- <-.
      split; [exact Hsz|].
      split; [exact Hhd_wf|].
      split; [exact Hhd_notin|].
      split; [split; assumption | simpl; lia].
    + destruct (pool_alloc_exact req_sz tl) as [res rest'] eqn:Hrec.
      injection Heq as Hres <-. subst res.
      destruct (IH rest' (conj Hnd_tl Hfa_tl) eq_refl)
        as (Hpb_sz & Hpb_wf & Hpb_notin & [Hnd_r Hfa_r] & Hbytes).
      assert (Hsub : forall res0 rest0,
        pool_alloc_exact req_sz tl = (res0, rest0) ->
        forall x, x ∈ map pb_loc rest0 -> x ∈ map pb_loc tl).
      { clear. induction tl as [|a r IHr]; intros res0 rest0 Hrec x Hx; simpl in Hrec.
        - injection Hrec as _ <-. inversion Hx.
        - destruct (decide (a.(pb_size) = req_sz)).
          + injection Hrec as _ <-. right; exact Hx.
          + destruct (pool_alloc_exact req_sz r) as [res1 r1] eqn:Hr1.
            injection Hrec as _ <-. simpl in Hx.
            apply elem_of_cons in Hx as [-> | Hxr];
              [left; reflexivity | right; exact (IHr res1 r1 eq_refl x Hxr)]. }
      assert (Hpb_in_tl : forall rest0,
        pool_alloc_exact req_sz tl = (Some pb, rest0) ->
        pb.(pb_loc) ∈ map pb_loc tl).
      { clear. induction tl as [|a r IHr]; intros rest0 Hrec; simpl in Hrec; [discriminate|].
        destruct (decide (a.(pb_size) = req_sz)).
        - injection Hrec as <- _. left; reflexivity.
        - destruct (pool_alloc_exact req_sz r) as [res1 r1] eqn:Hr1.
          injection Hrec as Hres1 _. subst res1.
          right. exact (IHr r1 eq_refl). }
      split; [exact Hpb_sz|].
      split; [exact Hpb_wf|].
      split.
      * simpl. intros Hin. apply elem_of_cons in Hin as [Heq_loc | Hrest].
        -- apply Hhd_notin. rewrite -Heq_loc. exact (Hpb_in_tl rest' Hrec).
        -- contradiction.
      * split.
        -- split.
           ++ simpl. constructor;
                [intros Hin; apply Hhd_notin; exact (Hsub (Some pb) rest' Hrec _ Hin) | exact Hnd_r].
           ++ constructor; assumption.
        -- simpl. lia.
Qed.

Lemma pool_trim_spec s keep pool :
  large_pool_wf s pool ->
  large_pool_wf s (pool_trim keep pool) ∧
  (pool_total_bytes (pool_trim keep pool) <= pool_total_bytes pool)%nat.
Proof.
  revert keep. induction pool as [|hd tl IH]; intros keep [Hnd Hfa].
  - unfold pool_trim. rewrite firstn_nil. split; [split; constructor | simpl; lia].
  - destruct keep as [|k].
    + unfold pool_trim; simpl. split; [split; constructor | lia].
    + inversion Hnd as [|? ? Hnotin Hnd_tl]; subst.
      inversion Hfa as [|? ? Hhd_wf Hfa_tl]; subst.
      destruct (IH k (conj Hnd_tl Hfa_tl)) as ([Hnd_k Hfa_k] & Hbytes_k).
      unfold pool_trim in *. simpl.
      split; [split|].
      * constructor; [|exact Hnd_k].
        intros Hin. apply Hnotin.
        apply list_elem_of_fmap in Hin as (x & -> & Hx).
        apply list_elem_of_fmap. exists x. split; [reflexivity|].
        rewrite -(firstn_skipn k tl). apply elem_of_app. left; exact Hx.
      * constructor; assumption.
      * lia.
Qed.

Theorem fv3a_large_block_pool_sound :
  (* 1. Every pooled block is 0xDE-poisoned and disjoint from live old_head, nursery & reachable graph *)
  (forall s pool pb,
     gc_wf s -> large_pool_wf s pool -> pb ∈ pool ->
     pb.(pb_kind) = KEEL_POISON_BYTE ∧
     pb.(pb_flags) = KEEL_POISON_BYTE ∧
     pb.(pb_loc) ∉ dom s.(gc_old) ∧
     pb.(pb_loc) ∉ dom s.(gc_nursery) ∧
     ~ reachable s pb.(pb_loc)) ∧
  (* 2. Sweeping an unreachable dead old block into the pool preserves large_pool_wf & byte sum *)
  (forall s1 pool l sz,
     gc_wf s1 -> s1.(gc_nursery) = ∅ ->
     large_pool_wf s1 pool ->
     let s2 := major_gc_on_old s1 in
     l ∈ dom s1.(gc_old) ->
     l ∉ dom s2.(gc_old) ->
     (sz > 0)%nat -> (sz mod 8 = 0)%nat ->
     ~ reachable s1 l ∧
     l ∉ map pb_loc pool ∧
     large_pool_wf s2 (pool_push_swept l sz pool) ∧
     pool_total_bytes (pool_push_swept l sz pool) = (sz + pool_total_bytes pool)%nat) ∧
  (* 3. Exact-size unlink preserves list integrity, non-aliasing, byte count, and reuse safety *)
  (forall s pool req_sz pb pool',
     gc_wf s -> large_pool_wf s pool ->
     pool_alloc_exact req_sz pool = (Some pb, pool') ->
     pb.(pb_size) = req_sz ∧
     pb.(pb_kind) = KEEL_POISON_BYTE ∧
     pb.(pb_flags) = KEEL_POISON_BYTE ∧
     pb.(pb_loc) ∉ map pb_loc pool' ∧
     pb.(pb_loc) ∉ dom s.(gc_nursery) ∪ dom s.(gc_old) ∧
     large_pool_wf s pool' ∧
     (pool_total_bytes pool' + req_sz)%nat = pool_total_bytes pool ∧
     (forall kind fields s',
        alloc_old_leaf_step s pb.(pb_loc) kind fields s' ->
        gc_wf s' ∧ large_pool_wf s' pool')) ∧
  (* 4. Pool trim & drain preserve large_pool_wf without growing retained bytes *)
  (forall s pool keep,
     large_pool_wf s pool ->
     large_pool_wf s (pool_trim keep pool) ∧
     (pool_total_bytes (pool_trim keep pool) <= pool_total_bytes pool)%nat ∧
     large_pool_wf s (pool_drain pool) ∧
     pool_total_bytes (pool_drain pool) = 0%nat).
Proof.
  apply conj; [|apply conj; [|apply conj]].
  - intros s pool pb Hwf [_ Hfa] Hin.
    rewrite Forall_forall in Hfa.
    destruct (Hfa pb Hin) as (Hk & Hfl & _ & _ & Hdisj).
    repeat split; try assumption; [set_solver | set_solver|].
    intros Hrc. apply Hdisj. apply (reachable_in_heap_dom s pb.(pb_loc) Hwf Hrc).
  - intros s1 pool l sz Hwf1 Hn1 [Hnd1 Hfa1] s2 Hl1 Hl2 Hsz_pos Hsz_al.
    pose proof (major_gc_on_old_wf_and_iso s1 Hwf1 Hn1) as (Hwf2 & Hn2 & _ & _ & Hrecl).
    fold s2 in Hwf2, Hn2, Hrecl.
    assert (Hnot_in_pool : l ∉ map pb_loc pool).
    { intros Hin. apply list_elem_of_fmap in Hin as (pb & Hloc & Hpb).
      rewrite Forall_forall in Hfa1. destruct (Hfa1 pb Hpb) as (_ & _ & _ & _ & Hdisj).
      subst l. set_solver. }
    assert (Hdom_sub : dom s2.(gc_old) ⊆ dom s1.(gc_old)).
    { intros x Hx. unfold s2, major_gc_on_old in Hx.
      destruct (mark_frames s1.(gc_old) ∅ [] s1.(gc_frames)) as [m0 wl0].
      simpl in Hx. unfold sweep_old in Hx.
      apply elem_of_dom in Hx as [o Ho].
      apply map_lookup_filter_Some in Ho as [Hmap _].
      apply lookup_fmap_Some in Hmap as (o0 & _ & Ho0).
      apply elem_of_dom; eauto. }
    split; [exact (Hrecl l Hl1 Hl2)|].
    split; [exact Hnot_in_pool|].
    split; [|reflexivity].
    split.
    + simpl. constructor; assumption.
    + constructor.
      * repeat split; try assumption. rewrite Hn2 dom_empty_L. set_solver.
      * eapply Forall_impl; [exact Hfa1|].
        intros pb (Hk & Hfl & Hp & Ha & Hdisj).
        repeat split; try assumption. rewrite Hn2 dom_empty_L. set_solver.
  - intros s pool req_sz pb pool' Hwf Hpwf Heq.
    destruct (pool_alloc_exact_spec s req_sz pool pb pool' Hpwf Heq)
      as (Hsz & (Hk & Hfl & _ & _ & Hdisj) & Hnotin & [Hnd' Hfa'] & Hbytes).
    split; [exact Hsz|].
    split; [exact Hk|].
    split; [exact Hfl|].
    split; [exact Hnotin|].
    split; [exact Hdisj|].
    split; [split; assumption|].
    split; [exact Hbytes|].
    intros kind fields s' Hleaf.
    split; [eapply alloc_old_leaf_preserves_wf; eauto|].
    destruct Hleaf as (_ & _ & ->).
    split; [exact Hnd'|].
    apply Forall_forall. intros x Hxin.
    rewrite Forall_forall in Hfa'.
    destruct (Hfa' x Hxin) as (Hxk & Hxfl & Hxp & Hxa & Hxdisj).
    assert (Hx_ne : x.(pb_loc) ≠ pb.(pb_loc)).
    { intros Heql. apply Hnotin. rewrite -Heql.
      apply list_elem_of_fmap. exists x. split; [reflexivity | exact Hxin]. }
    repeat split; try assumption.
    simpl. rewrite dom_insert_L. set_solver.
  - intros s pool keep Hpwf.
    destruct (pool_trim_spec s keep pool Hpwf) as [Htwf Htb].
    split; [exact Htwf|].
    split; [exact Htb|].
    split; [split; constructor | reflexivity].
Qed.
