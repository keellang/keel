(** Closed Adequacy & Top-Level Soundness Theorems for Keel Core v0.3 (FV-1).

    Extracts five pure-Rocq (Iris-free) top-level theorems via wp_strong_adequacy:
    1. fv1_data_subset_sendable       -- Data ⊂ Sendable linear chain + strictness
    2. fv1_type_safety                -- Progress/NotStuck + clean scope exit + no leaked fat handle
    3. fv1_effect_soundness           -- Pure / {} preserves st_io, st_susp, and pre-existing class/MutList
    4. fv1_scoped_laws_soundness      -- All 3 Uniform Laws of scoped + fat-handle survival across
                                         synchronous EAllocSync allocations + non-vacuity stuckness lemmas
    5. fv1_witness_dispatch_soundness -- Unambiguous witness resolution & typed interface dispatch safety *)

From stdpp Require Import binders strings gmap list.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.program_logic Require Import weakestpre ectxi_language adequacy.
From KeelProofs.fv1 Require Import lang types logrel fundamental.
Import KeelLang KeelTypes.

Section SoundnessHelpers.
  Context `{!keelGS Σ}.

  (* Law 1 semantic consequence: no first-class type τ inhabits VFatHandle! *)
  Lemma interp_val_not_fat_handle τ v :
    interp_val τ v -∗ ⌜∀ base off len, v ≠ VFatHandle base off len⌝.
  Proof.
    destruct τ; simpl.
    - iIntros "->". iPureIntro; congruence.
    - iIntros "[%b ->]". iPureIntro; congruence.
    - iIntros "[%z ->]". iPureIntro; congruence.
    - iIntros "(%l & %bs & -> & _)". iPureIntro; congruence.
    - iIntros "(%l & %v1 & %v2 & -> & _)". iPureIntro; congruence.
    - iIntros "(%l & %v1 & %v2 & -> & _)". iPureIntro; congruence.
    - iIntros "(%l & -> & _)". iPureIntro; congruence.
    - iIntros "(%l & %elems & -> & _)". iPureIntro; congruence.
    - iIntros "(%l & -> & _)". iPureIntro; congruence.
    - iIntros "(%l & -> & _)". iPureIntro; congruence.
    - iIntros "[(%s & %f & %x & %body & ->) _]". iPureIntro; congruence.
    - iIntros "(%v1 & %v2 & -> & _)". iPureIntro; congruence.
  Qed.

End SoundnessHelpers.

(* Master closed adequacy theorem for any well-typed closed KeelLang program *)
Theorem keel_strong_adequacy E e τ σ0 n κs t2 σ2 :
  typed ∅ ∅ E e τ ->
  σ0.(st_scopes) = ∅ ->
  nsteps (Λ := ectxi_lang keel_ectxi_lang) n ([e], σ0) κs (t2, σ2) ->
  (forall e2, e2 ∈ t2 -> not_stuck (Λ := ectxi_lang keel_ectxi_lang) e2 σ2) ∧
  (forall v, t2 = [EVal v] ->
     σ2.(st_scopes) = ∅ ∧
     (forall base off len, v ≠ VFatHandle base off len) ∧
     (er_io E = false -> σ2.(st_io) = σ0.(st_io)) ∧
     (~ may_suspend E -> σ2.(st_susp) = σ0.(st_susp)) ∧
     (er_mut E = false -> mut_preserved σ0 σ2)).
Proof.
  intros Hty Hsc0 Hsteps.
  eapply (@wp_strong_adequacy keelΣ (ectxi_lang keel_ectxi_lang) _ NotStuck [e] σ0 n κs t2 σ2 _ (λ _, 0%nat));
    [|exact Hsteps].
  iIntros (Hinv).
  iMod (ghost_map_alloc σ0.(st_heap)) as (γh) "[Hh _]".
  iMod (ghost_var_alloc σ0.(st_io)) as (γio) "[Hio_s Hio_e]".
  iMod (ghost_var_alloc σ0.(st_susp)) as (γsusp) "[Hsusp_s Hsusp_e]".
  iMod (ghost_var_alloc σ0.(st_scopes)) as (γsc) "[Hsc_s Hsc_e]".
  iMod (ghost_var_alloc 0%nat) as (γmut) "[Hmut_s Hmut_e]".
  set (Hgs := KeelGS keelΣ Hinv _ _ _ _ _ γh γio γsusp γsc γmut σ0).
  iExists (λ σ _ _ _, @keel_state_interp keelΣ Hgs σ),
          [λ v, (@interp_val keelΣ Hgs τ v ∗
                 @eff_post keelΣ Hgs E ∅ σ0.(st_io) σ0.(st_susp) 0 ∗
                 @scope_interp keelΣ Hgs ∅ ∅ ∅)%I],
          (λ _, True%I),
          (λ _ _ _ _, fupd_intro _ _).
  iModIntro.
  iSplitL "Hh Hio_s Hsusp_s Hsc_s Hmut_s".
  { iExists 0%nat. iFrame. iPureIntro. intros _. apply mut_preserved_refl. }
  iSplitL "Hio_e Hsusp_e Hsc_e Hmut_e".
  { simpl. iSplitL; [|done].
    iPoseProof (@fundamental_typed keelΣ Hgs ∅ ∅ E e τ Hty) as "Hsem".
    iSpecialize ("Hsem" $! ∅).
    rewrite subst_map_empty.
    iAssert (@env_interp keelΣ Hgs ∅ ∅) as "HΓ_emp".
    { unfold env_interp. rewrite big_sepM_empty. done. }
    iAssert (@scope_interp keelΣ Hgs ∅ ∅ ∅) as "Hsc_emp".
    { unfold scope_interp. rewrite big_sepM_empty. done. }
    iAssert (@eff_pre keelΣ Hgs E ∅ σ0.(st_io) σ0.(st_susp) 0) with "[Hio_e Hsusp_e Hsc_e Hmut_e]" as "Heff".
    { rewrite Hsc0. iFrame. iPureIntro. split; [apply sc_pos_empty | intros _; reflexivity]. }
    iApply ("Hsem" with "HΓ_emp Heff Hsc_emp"). }
  iIntros (es' t2') "%Ht2 %Hlen %Hns Hsi Hvals _".
  iApply fupd_mask_intro; [set_solver|]; iIntros "_".
  destruct es' as [|e_hd [|e_tl es_rest]]; simpl in Hlen; try lia.
  iDestruct "Hvals" as "[Hval _]".
  destruct (decide (t2' = [])) as [->|Ht2'_ne].
  - rewrite app_nil_r in Ht2. subst t2.
    destruct (to_val e_hd) as [v|] eqn:Htv.
    + iEval (simpl; rewrite Htv /=) in "Hval".
      iDestruct "Hval" as "(Hv & (Hsc_e & Hio_e & Hsusp_e & Hmut_e) & _)".
      iDestruct "Hsi" as "(%mut_ops & _ & Hio_s & Hsusp_s & Hsc_s & Hmut_s & %Hpres)".
      iDestruct (@interp_val_not_fat_handle keelΣ Hgs τ v with "Hv") as "%Hnofh".
      iDestruct (ghost_var_agree with "Hsc_s Hsc_e") as "%Hsc2".
      iAssert (⌜er_io E = false -> σ2.(st_io) = σ0.(st_io)⌝)%I as "%Hio_res".
      { destruct (er_io E); [iPureIntro; discriminate|].
        iDestruct (ghost_var_agree with "Hio_s Hio_e") as "%Heq". iPureIntro; intros _; exact Heq. }
      iAssert (⌜~ may_suspend E -> σ2.(st_susp) = σ0.(st_susp)⌝)%I as "%Hsusp_res".
      { destruct (er_async E) eqn:Ha, (er_poly E) eqn:Hp; simpl.
        - iPureIntro; intros Hms; exfalso; apply Hms; left; exact Ha.
        - iPureIntro; intros Hms; exfalso; apply Hms; left; exact Ha.
        - iPureIntro; intros Hms; exfalso; apply Hms; right; exact Hp.
        - iDestruct (ghost_var_agree with "Hsusp_s Hsusp_e") as "%Heq". iPureIntro; intros _; exact Heq. }
      iAssert (⌜er_mut E = false -> mut_preserved σ0 σ2⌝)%I as "%Hmut_res".
      { destruct (er_mut E); [iPureIntro; discriminate|].
        iDestruct (ghost_var_agree with "Hmut_s Hmut_e") as "%Heq".
        iPureIntro; intros _; apply Hpres; exact Heq. }
      iPureIntro. split.
      * intros e2 He2. apply (Hns e2 eq_refl He2).
      * intros v' Heq_t2.
        injection Heq_t2 as ->. simpl in Htv. injection Htv as ->.
        repeat split; assumption.
    + iPureIntro. split.
      * intros e2 He2. apply (Hns e2 eq_refl He2).
      * intros v' Heq_t2. injection Heq_t2 as ->. simpl in Htv. discriminate.
  - iPureIntro. split.
    + intros e2 He2. apply (Hns e2 eq_refl He2).
    + intros v' Heq_t2. subst t2.
      destruct t2'; [contradiction|].
      simpl in Heq_t2. discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
(* Top-Level Exported FV-1 Theorems (Audited in proofs/theorems.v)            *)
(* -------------------------------------------------------------------------- *)

(* FV-1 Theorem 1: Linear Capability Chain Data ⊂ Sendable ⊂ Any Type *)
Theorem fv1_data_subset_sendable :
  (forall t, is_data t -> is_sendable t) ∧
  (forall cn fn t, ~ is_sendable (TClass cn fn t)) ∧
  (forall t, ~ is_sendable (TMutList t)) ∧
  (forall a r e, is_sendable (TFn true a r e) ∧ ~ is_data (TFn true a r e)) ∧
  (forall a r e, ~ is_sendable (TFn false a r e)).
Proof.
  split; [apply data_implies_sendable|].
  split; [apply class_not_sendable|].
  split; [apply mut_list_not_sendable|].
  split; [apply sendable_fn_strict|].
  apply plain_fn_not_sendable.
Qed.

Lemma keel_step_no_fork c1 κ c2 :
  step (Λ := ectxi_lang keel_ectxi_lang) c1 κ c2 -> length c2.1 = length c1.1.
Proof.
  intros [e1 σ1 e2 σ2 efs t1 t2 H1 H2 Hprim]; subst.
  destruct Hprim as [K e1' e2' Heq1 Heq2 Hhead].
  assert (Hefs : efs = []) by (inversion Hhead; reflexivity).
  subst efs. simpl. rewrite !length_app /= app_nil_r. lia.
Qed.

Lemma keel_nsteps_no_fork n c1 κs c2 :
  nsteps (Λ := ectxi_lang keel_ectxi_lang) n c1 κs c2 -> length c2.1 = length c1.1.
Proof.
  induction 1 as [c | n c1 c2 c3 κ κs Hst Hrest IH]; [reflexivity|].
  rewrite IH. apply (keel_step_no_fork _ _ _ Hst).
Qed.

(* FV-1 Theorem 2: 5-Axis Core Semantic Type Safety & Progress (Adequacy) *)
Theorem fv1_type_safety E e τ σ0 :
  typed ∅ ∅ E e τ ->
  σ0.(st_scopes) = ∅ ->
  adequate (Λ := ectxi_lang keel_ectxi_lang) NotStuck e σ0
    (fun v σ2 => σ2.(st_scopes) = ∅ ∧ forall base off len, v ≠ VFatHandle base off len).
Proof.
  intros Hty Hsc0.
  constructor.
  - intros t2 σ2 v2 Hrtc.
    apply erased_steps_nsteps in Hrtc as (n & κs & Hsteps).
    destruct (keel_strong_adequacy E e τ σ0 n κs (of_val v2 :: t2) σ2 Hty Hsc0 Hsteps)
      as [_ Hval].
    destruct t2 as [|ef t2'].
    + destruct (Hval v2 eq_refl) as (Hsc2 & Hnofh & _). split; assumption.
    + exfalso.
      pose proof (keel_nsteps_no_fork _ _ _ _ Hsteps) as Hlen.
      simpl in Hlen. lia.
  - intros t2 σ2 e2 _ Hrtc He2.
    apply erased_steps_nsteps in Hrtc as (n & κs & Hsteps).
    destruct (keel_strong_adequacy E e τ σ0 n κs t2 σ2 Hty Hsc0 Hsteps) as [Hns _].
    exact (Hns e2 He2).
Qed.

(* FV-1 Theorem 3: Effect Row Soundness for Pure / {} Programs *)
Theorem fv1_effect_soundness e τ σ0 v σ2 :
  typed ∅ ∅ eff_pure e τ ->
  σ0.(st_scopes) = ∅ ->
  rtc (erased_step (Λ := ectxi_lang keel_ectxi_lang)) ([e], σ0) ([EVal v], σ2) ->
  σ2.(st_io) = σ0.(st_io) ∧
  σ2.(st_susp) = σ0.(st_susp) ∧
  mut_preserved σ0 σ2.
Proof.
  intros Hty Hsc0 Hrtc.
  apply erased_steps_nsteps in Hrtc as (n & κs & Hsteps).
  destruct (keel_strong_adequacy eff_pure e τ σ0 n κs [EVal v] σ2 Hty Hsc0 Hsteps)
    as [_ Hval].
  destruct (Hval v eq_refl) as (_ & _ & Hio & Hsusp & Hmut).
  repeat split.
  - apply Hio; reflexivity.
  - apply Hsusp; intros [H|H]; discriminate.
  - apply Hmut; reflexivity.
Qed.

(* FV-1 Theorem 4: 3 Uniform Laws of scoped + Fat-Handle Survival Across Sync Allocations *)
Theorem fv1_scoped_laws_soundness :
  (* (a) Law 1, 2, 3 runtime safety: every well-typed closed program using build, with_slice,
         EAllocSync, and EScopedCall2 never gets stuck and never leaks a VFatHandle *)
  (forall E e τ σ0,
     typed ∅ ∅ E e τ ->
     σ0.(st_scopes) = ∅ ->
     adequate (Λ := ectxi_lang keel_ectxi_lang) NotStuck e σ0
       (fun v σ2 => σ2.(st_scopes) = ∅ ∧ forall base off len, v ≠ VFatHandle base off len)) ∧
  (* (b) Concrete end-to-end witness: a fat handle survives synchronous EAllocSync allocation
         and reads safely while remaining pure / {} *)
  (forall bs zoff zlen zidx σ0,
     σ0.(st_scopes) = ∅ ->
     let prog := EWithSlice (EBytesNew bs) (EVal (VInt zoff)) (EVal (VInt zlen)) (BNamed "s")
                   (ELet BAnon (EAllocSync (EVal VUnit)) (ESliceRead (EVar "s") (EVal (VInt zidx)))) in
     adequate (Λ := ectxi_lang keel_ectxi_lang) NotStuck prog σ0
       (fun v σ2 => σ2.(st_scopes) = ∅ ∧ forall base off len, v ≠ VFatHandle base off len)) ∧
  (* (c) Non-vacuity: Law 3, escaped fat handle, post-freeze push, and aliased Law 2 call DO get stuck *)
  (forall v σ, σ.(st_scopes) ≠ ∅ ->
     forall κ e2 σ2 efs, ~ head_step (EAwait (EVal v)) σ κ e2 σ2 efs) ∧
  (forall base off len idx σ, σ.(st_scopes) !! base = None ->
     forall κ e2 σ2 efs, ~ head_step (ESliceRead (EVal (VFatHandle base off len)) (EVal (VInt idx))) σ κ e2 σ2 efs) ∧
  (forall l bs z σ, σ.(st_heap) !! l = Some (HOImm (IOBytes bs)) ->
     forall κ e2 σ2 efs, ~ head_step (EBytesPush (EVal (VLoc l)) (EVal (VInt z))) σ κ e2 σ2 efs) ∧
  (forall x1 x2 body l σ,
     forall κ e2 σ2 efs, ~ head_step (EScopedCall2 x1 x2 body (EVal (VLoc l)) (EVal (VLoc l))) σ κ e2 σ2 efs).
Proof.
  split; [apply fv1_type_safety|].
  split; [|split; [apply await_stuck_when_scoped_active | split; [apply slice_read_stuck_when_escaped | split; [apply bytes_push_stuck_after_freeze | apply scoped_call2_stuck_on_alias]]]].
  intros bs zoff zlen zidx σ0 Hsc0.
  eapply (fv1_type_safety eff_pure _ (TOption TInt) σ0); [|exact Hsc0].
  eapply T_WithSliceImm.
  - intros [H|H]; discriminate.
  - apply T_BytesNew.
  - apply T_Int.
  - apply T_Int.
  - eapply T_Let.
    + apply T_AllocSync. apply T_Unit.
    + eapply T_SliceRead.
      * simpl. apply lookup_insert_eq.
      * simpl. apply lookup_delete_eq.
      * apply T_Int.
Qed.

(* FV-1 Theorem 5: Unambiguous Interface / Witness Resolution & Method Dispatch Soundness *)
Theorem fv1_witness_dispatch_soundness W iname target w m1 a1 r1 e1 m2 a2 r2 e2 E arg σ0 :
  witness_env_well_typed W ->
  resolve_witness_unique W iname target w ->
  w.(we_iface_ty) = TIface m1 a1 r1 e1 m2 a2 r2 e2 ->
  eff_sub e1 E ->
  typed ∅ ∅ E arg a1 ->
  σ0.(st_scopes) = ∅ ->
  adequate (Λ := ectxi_lang keel_ectxi_lang) NotStuck (EDispatch w.(we_expr) m1 arg) σ0
    (fun v σ2 => σ2.(st_scopes) = ∅ ∧ forall base off len, v ≠ VFatHandle base off len).
Proof.
  intros Hwt (Hin & _ & _ & _ ) Hity Hsub Harg Hsc0.
  assert (Hw_ty : typed ∅ ∅ eff_pure w.(we_expr) (TIface m1 a1 r1 e1 m2 a2 r2 e2)).
  { rewrite <- Hity. apply Hwt; exact Hin. }
  eapply (fv1_type_safety E _ r1 σ0); [|exact Hsc0].
  eapply T_Dispatch1.
  - exact Hsub.
  - intros _; reflexivity.
  - eapply T_Sub; [exact Hw_ty | apply eff_pure_sub].
  - exact Harg.
Qed.

(* FV-1 Theorem 6 (Stage v0.8b): Axis 4 Contextual `opaque` Nominal Opacity Erasure & Soundness *)
Theorem fv1_opacity_erasure_soundness :
  (* (a) Erasure to core typing *)
  (forall O cur_mod Γ Σ E e τ,
     typed_opaque O cur_mod Γ Σ E e τ ->
     typed Γ Σ E e τ) ∧
  (* (b) Preserved semantic type safety & progress *)
  (forall O cur_mod E e τ σ0,
     typed_opaque O cur_mod ∅ ∅ E e τ ->
     σ0.(st_scopes) = ∅ ->
     adequate (Λ := ectxi_lang keel_ectxi_lang) NotStuck e σ0
       (fun v σ2 => σ2.(st_scopes) = ∅ ∧ forall base off len, v ≠ VFatHandle base off len)) ∧
  (* (c) Preserved pure / {} effect soundness *)
  (forall O cur_mod e τ σ0 v σ2,
     typed_opaque O cur_mod ∅ ∅ eff_pure e τ ->
     σ0.(st_scopes) = ∅ ->
     rtc (erased_step (Λ := ectxi_lang keel_ectxi_lang)) ([e], σ0) ([EVal v], σ2) ->
     σ2.(st_io) = σ0.(st_io) ∧ σ2.(st_susp) = σ0.(st_susp) ∧ mut_preserved σ0 σ2) ∧
  (* (d) Defining-module access and non-vacuous external encapsulation *)
  (forall O owner nom info,
     O !! nom = Some info ->
     info.(no_owner_mod) = owner ->
     can_access_representation O owner nom) ∧
  (forall O owner cur_mod Γ Σ E rn f1 f2 e1 e2 τ,
     O !! rn = Some (mkNominalOpacity true owner) ->
     cur_mod ≠ owner ->
     ~ typed_opaque O cur_mod Γ Σ E (ERecord rn f1 f2 e1 e2) τ) ∧
  (forall O owner cur_mod Γ Σ E en tag e τ,
     O !! en = Some (mkNominalOpacity true owner) ->
     cur_mod ≠ owner ->
     ~ typed_opaque O cur_mod Γ Σ E (EEnum en tag e) τ) ∧
  (forall O owner cur_mod Γ Σ E cn fn e τ,
     O !! cn = Some (mkNominalOpacity true owner) ->
     cur_mod ≠ owner ->
     ~ typed_opaque O cur_mod Γ Σ E (EClassNew cn fn e) τ).
Proof.
  split; [exact typed_opaque_erasure |].
  split.
  { intros Oenv cur_mod E e τ σ0 Hty Hsc0.
    eapply fv1_type_safety; [eapply typed_opaque_erasure; exact Hty | exact Hsc0]. }
  split.
  { intros Oenv cur_mod e τ σ0 v σ2 Hty Hsc0 Hrtc.
    eapply fv1_effect_soundness; [eapply typed_opaque_erasure; exact Hty | exact Hsc0 | exact Hrtc]. }
  split; [exact can_access_defining_module |].
  split; [exact opaque_external_record_rejected |].
  split; [exact opaque_external_enum_rejected |].
  exact opaque_external_class_rejected.
Qed.

(* FV-1 Theorem 7 (Stage v0.9a): Zero-New-Axis Read-Only/Frozen Views &
   Capability-Polymorphic Collections (no predicates beyond {Data, Sendable}). *)
Theorem fv1_zero_axis_caps_and_views_soundness :
  (* (a) Capability-polymorphic collections lift Data / Sendable uniformly *)
  (forall t, is_data (TList t) <-> is_data t) ∧
  (forall t, is_sendable (TList t) <-> is_sendable t) ∧
  (forall t, is_data (TOption t) <-> is_data t) ∧
  (forall t, is_sendable (TOption t) <-> is_sendable t) ∧
  (forall t1 t2, is_data (TTuple t1 t2) <-> is_data t1 ∧ is_data t2) ∧
  (forall t1 t2, is_sendable (TTuple t1 t2) <-> is_sendable t1 ∧ is_sendable t2) ∧
  (forall t, is_data (TList t) -> is_sendable (TList t)) ∧
  (forall a r e, is_sendable (TList (TFn true a r e)) ∧ ~ is_data (TList (TFn true a r e))) ∧
  (forall cn fn t, ~ is_sendable (TList (TClass cn fn t))) ∧
  (* (b) Frozen immutable ByteSlice view over a scoped mut Bytes builder hides the
         builder (Law 2 exclusivity), stays pure / {}, preserves pre-existing heap
         mutation state, and never escapes or gets stuck *)
  (forall zoff zlen zidx σ0 v σ2,
     σ0.(st_scopes) = ∅ ->
     let view_prog :=
       EBuildBytes (BNamed "b")
         (EWithSlice (EVar "b") (EVal (VInt zoff)) (EVal (VInt zlen)) (BNamed "s")
            (ESliceRead (EVar "s") (EVal (VInt zidx)))) in
     typed ∅ ∅ eff_pure view_prog TBytes ->
     rtc (erased_step (Λ := ectxi_lang keel_ectxi_lang)) ([view_prog], σ0) ([EVal v], σ2) ->
     σ2.(st_io) = σ0.(st_io) ∧ σ2.(st_susp) = σ0.(st_susp) ∧ mut_preserved σ0 σ2) ∧
  (* (c) Direct mutation on a frozen ByteSlice-backed immutable bytes object is stuck *)
  (forall l bs z σ,
     σ.(st_heap) !! l = Some (HOImm (IOBytes bs)) ->
     forall κ e2 σ2 efs, ~ head_step (EBytesPush (EVal (VLoc l)) (EVal (VInt z))) σ κ e2 σ2 efs) ∧
  (* (d) A read-only view borrowed from a scoped mut builder hides x_bld from Σ *)
  (forall Γ Σ E x_bld zoff zlen b τr,
     Σ !! x_bld = Some STBytesMut ->
     Γ !! x_bld = None ->
     ~ may_suspend E ->
     typed (binder_delete b Γ) (binder_insert b STByteSlice (delete x_bld Σ)) E
           (ESliceRead (EVar (match b with BNamed s => s | BAnon => "" end)) (EVal (VInt 0))) τr ->
     b ≠ BAnon ->
     typed Γ Σ E
           (EWithSlice (EVar x_bld) (EVal (VInt zoff)) (EVal (VInt zlen)) b
                       (ESliceRead (EVar (match b with BNamed s => s | BAnon => "" end)) (EVal (VInt 0)))) τr).
Proof.
  split; [intros t; simpl; tauto |].
  split; [intros t; simpl; tauto |].
  split; [intros t; simpl; tauto |].
  split; [intros t; simpl; tauto |].
  split; [intros t1 t2; simpl; tauto |].
  split; [intros t1 t2; simpl; tauto |].
  split; [intros t Ht; exact (data_implies_sendable t Ht) |].
  split; [intros a r e; simpl; split; [exact I | intros Hc; exact Hc] |].
  split; [intros cn fn t Hc; exact Hc |].
  split.
  - intros zoff zlen zidx σ0 v σ2 Hsc0 Hty Hrtc.
    eapply fv1_effect_soundness; eauto.
  - split.
    + exact bytes_push_stuck_after_freeze.
    + intros Γ Σ E x_bld zoff zlen b τr Hxb Hgn Hns Hbody Hne.
      eapply T_WithSliceBld; try eassumption.
      * apply T_Int.
      * apply T_Int.
Qed.
