(** Fundamental Theorem of the Iris 4.5.0 Logical Relation for Keel Core v0.3 (FV-1).

    Proves every typing rule of the 5-Axis Core (KeelTypes.typed) semantically sound:
    - Axis 1: Tuples, nominal records (+ .copy), nominal enums (+ match),
              immutable List/Bytes, mutable class/MutList, scoped mut Bytes
              builders (O(1) freeze, zero / Mut), scoped ByteSlice fat handles
              (from both immutable Bytes and borrowed builders, surviving EAllocSync),
              Law 1 (Non-Escape), Law 2 (Exclusivity via ghost_map_elem_ne and
              fractional 1/2 borrowing), Law 3 (Synchronous-Only).
    - Axis 2: Data ⊂ Sendable closure capture rules.
    - Axis 3: Effect row subsumption, / IO, / Async (explicit EAwait with st_scopes = ∅),
              and / Mut write tracking.
    - Axis 4: Interface witness dictionary construction and typed dispatch. *)

From stdpp Require Import binders strings gmap list.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.program_logic Require Import weakestpre ectxi_language ectx_lifting.
From KeelProofs.fv1 Require Import lang types logrel.
Import KeelLang KeelTypes.

Section Fundamental.
  Context `{!keelGS Σ}.

  Local Instance into_val_keel v : @IntoVal (ectxi_lang keel_ectxi_lang) (EVal v) v := eq_refl.
  Local Instance val_inhabited : Inhabited val := populate VUnit.

  (* ------------------------------------------------------------------------ *)
  (* Bind & Environment Helpers                                               *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_bind_eff Ki Σs vs E τ1 e1 sc io0 susp0 mut0 Φ :
    eff_pre E sc io0 susp0 mut0 -∗
    scope_interp Σs vs sc -∗
    interp_expr Σs vs E τ1 e1 -∗
    (∀ v1 io1 susp1 mut1,
       interp_val τ1 v1 -∗
       eff_pre E sc io1 susp1 mut1 -∗
       scope_interp Σs vs sc -∗
       (eff_post E sc io1 susp1 mut1 -∗ eff_post E sc io0 susp0 mut0) -∗
       WP fill_item Ki (EVal v1) {{ Φ }}) -∗
    WP fill_item Ki e1 {{ Φ }}.
  Proof.
    iIntros "Heff Hsc He1 Hk".
    iAssert (⌜sc_pos sc ∧ (may_suspend E -> sc = ∅)⌝)%I as "(%Hpos & %Hms)".
    { iDestruct "Heff" as "(_ & %Hp & %Hm & _)". iPureIntro; split; assumption. }
    iApply (wp_bind (fill [Ki])).
    iSpecialize ("He1" with "Heff Hsc").
    iApply (wp_wand with "He1").
    iIntros (v1) "(#Hv1 & Hpost & Hsc)".
    iDestruct (eff_post_to_pre with "Hpost") as "(%io1 & %s1 & %m1 & Heff1 & Hback)";
      [exact Hpos | exact Hms |].
    iApply ("Hk" with "Hv1 Heff1 Hsc Hback").
  Qed.

  Lemma eff_pre_to_post E sc io0 susp0 mut0 :
    eff_pre E sc io0 susp0 mut0 -∗ eff_post E sc io0 susp0 mut0.
  Proof.
    unfold eff_pre, eff_post.
    iIntros "(Hsc & _ & _ & Hio & Hsusp & Hmut)".
    iFrame "Hsc".
    iSplitL "Hio"; [destruct (er_io E); [iExists io0|]; done|].
    iSplitL "Hsusp"; [destruct (er_async E || er_poly E)%bool; [iExists susp0|]; done|].
    destruct (er_mut E); [iExists mut0|]; done.
  Qed.

  Lemma env_interp_binder_insert Γ vs b τ v :
    env_interp Γ vs -∗
    interp_val τ v -∗
    env_interp (binder_insert b τ Γ) (binder_insert b v vs).
  Proof.
    iIntros "#HΓ #Hv".
    destruct b as [|x]; simpl; [done|].
    rewrite -(insert_delete_eq Γ x τ).
    iApply big_sepM_insert; [apply lookup_delete_eq|].
    iSplitR.
    - iExists v. iSplitR; [iPureIntro; apply lookup_insert_eq | done].
    - iApply (big_sepM_impl with "[HΓ]").
      + destruct (Γ !! x) as [τ_old|] eqn:Hlk.
        * iDestruct (big_sepM_delete _ Γ x τ_old with "HΓ") as "[_ Hdel]"; [exact Hlk|]. done.
        * rewrite delete_id //.
      + iIntros "!>" (k τk Hlk) "(%vk & %Hvk & #Hvk_val)".
        destruct (decide (k = x)) as [->|Hne]; [rewrite lookup_delete_eq in Hlk; discriminate|].
        iExists vk. iSplitR; [iPureIntro; rewrite lookup_insert_ne // | done].
  Qed.

  Lemma env_interp_binder_insert_2 Γ vs b1 τ1 v1 b2 τ2 v2 :
    env_interp Γ vs -∗
    interp_val τ1 v1 -∗
    interp_val τ2 v2 -∗
    env_interp (binder_insert b1 τ1 (binder_insert b2 τ2 Γ))
               (binder_insert b1 v1 (binder_insert b2 v2 vs)).
  Proof.
    iIntros "#HΓ #Hv1 #Hv2".
    iApply (env_interp_binder_insert _ _ b1 τ1 v1 with "[] Hv1").
    iApply (env_interp_binder_insert _ _ b2 τ2 v2 with "HΓ Hv2").
  Qed.

  Lemma env_interp_delete Γ vs b :
    env_interp Γ vs -∗ env_interp (binder_delete b Γ) vs.
  Proof.
    iIntros "H". destruct b as [|x]; simpl; [done|].
    destruct (Γ !! x) as [τ|] eqn:Hlk.
    - iDestruct (big_sepM_delete _ Γ x τ with "H") as "[_ Hdel]"; [exact Hlk|].
      done.
    - rewrite delete_id //.
  Qed.

  (* Frame out an optionally shadowed scoped binding b from Σs, run with binder_delete b Σs,
     and restore the original Σs afterwards. *)
  Lemma scope_interp_split_binder Σs vs b sc :
    scope_interp Σs vs sc -∗
    scope_interp (binder_delete b Σs) vs sc ∗
    (scope_interp (binder_delete b Σs) vs sc -∗ scope_interp Σs vs sc).
  Proof.
    iIntros "H".
    destruct b as [|x]; simpl; [iFrame; iIntros "$"|].
    destruct (Σs !! x) as [st|] eqn:Hlk.
    - iDestruct (big_sepM_delete _ Σs x st with "H") as "[Hx Hdel]"; [exact Hlk|].
      iFrame "Hdel". iIntros "Hdel'".
      iApply (big_sepM_delete _ Σs x st); [exact Hlk|]. iFrame.
    - rewrite delete_id //. iFrame. iIntros "$".
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Atomic Step WP Lemmas                                                    *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_read_imm_val l ov e v_res Φ :
    to_val e = None ->
    (∀ σ, σ.(st_heap) !! l = Some (HOImm ov) -> head_step e σ [] (EVal v_res) σ []) ->
    (∀ σ κ e' σ' efs, σ.(st_heap) !! l = Some (HOImm ov) ->
      head_step e σ κ e' σ' efs -> κ = [] ∧ e' = EVal v_res ∧ σ' = σ ∧ efs = []) ->
    l ↪[keel_heap_name]□ HOImm ov -∗
    Φ v_res -∗
    WP e {{ Φ }}.
  Proof.
    iIntros (Hnv Hfwd Hinv) "#Hl HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [exact Hnv|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hrest)".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iModIntro. iSplit.
    - iPureIntro. eexists [], (EVal v_res), σ1, []. apply Hfwd; exact Hlk.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      destruct (Hinv _ _ _ _ _ Hlk Hstep) as (-> & -> & -> & ->).
      iModIntro. iSplitR; [done|]. iSplitR "HΦ"; [iExists mut_ops; iFrame|].
      simpl. done.
  Qed.

  Lemma wp_copy_imm l ov ov' e Φ :
    to_val e = None ->
    (∀ σ l', σ.(st_heap) !! l = Some (HOImm ov) -> σ.(st_heap) !! l' = None ->
      head_step e σ [] (EVal (VLoc l'))
        (mkState (<[l' := HOImm ov']> σ.(st_heap)) σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []) ->
    (∀ σ κ e' σ' efs, σ.(st_heap) !! l = Some (HOImm ov) ->
      head_step e σ κ e' σ' efs ->
      ∃ l', σ.(st_heap) !! l' = None ∧ κ = [] ∧ e' = EVal (VLoc l') ∧ efs = [] ∧
            σ' = mkState (<[l' := HOImm ov']> σ.(st_heap)) σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) ->
    l ↪[keel_heap_name]□ HOImm ov -∗
    (∀ l', l' ↪[keel_heap_name]□ HOImm ov' -∗ Φ (VLoc l')) -∗
    WP e {{ Φ }}.
  Proof.
    iIntros (Hnv Hfwd Hinv) "#Hl HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [exact Hnv|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iModIntro. iSplit.
    - iPureIntro.
      set (l' := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l' = None) by (apply not_elem_of_dom, is_fresh).
      eexists [], _, _, []. apply (Hfwd σ1 l' Hlk Hnone).
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      destruct (Hinv _ _ _ _ _ Hlk Hstep) as (l' & Hnone & -> & -> & -> & ->).
      iMod (ghost_map_insert l' (HOImm ov') with "Hh") as "[Hh Hl']"; [exact Hnone|].
      iMod (ghost_map_elem_persist with "Hl'") as "#Hl'".
      iModIntro. iSplitR; [done|].
      iSplitR "HΦ".
      + iExists mut_ops. iFrame. iPureIntro.
        intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | exact Hnone].
      + simpl. by iApply "HΦ".
  Qed.

  Lemma wp_match_step l en t1 t2 x1 b1 x2 b2 ov_tag v_pay Φ :
    t2 ≠ t1 ->
    (ov_tag = t1 ∨ ov_tag = t2) ->
    l ↪[keel_heap_name]□ HOImm (IOEnum en ov_tag v_pay) -∗
    ▷ WP (if decide (ov_tag = t1) then subst' x1 v_pay b1 else subst' x2 v_pay b2) {{ Φ }} -∗
    WP EMatch (EVal (VLoc l)) t1 x1 b1 t2 x2 b2 {{ Φ }}.
  Proof.
    iIntros (Hne Htag) "#Hl Hwp".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hrest)".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hclose".
    iSplit.
    - iPureIntro. destruct Htag as [->| ->].
      + eexists [], _, σ1, []. eapply StepMatch1; exact Hlk.
      + eexists [], _, σ1, []. eapply StepMatch2; [exact Hlk | exact Hne].
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hclose" as "_". iModIntro.
      inversion Hstep; subst; simplify_eq.
      + rewrite decide_True //. simpl. iSplitL "Hh Hrest"; [iExists mut_ops; iFrame|]. iFrame "Hwp".
      + rewrite decide_False //. simpl. iSplitL "Hh Hrest"; [iExists mut_ops; iFrame|]. iFrame "Hwp".
  Qed.

  Lemma wp_list_get l elems z τ Φ :
    l ↪[keel_heap_name]□ HOImm (IOList elems) -∗
    ([∗ list] x ∈ elems, interp_val τ x) -∗
    (∀ v, interp_val (TOption τ) v -∗ Φ v) -∗
    WP EListGet (EVal (VLoc l)) (EVal (VInt z)) {{ Φ }}.
  Proof.
    iIntros "#Hl #Helems HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iModIntro. iSplit.
    - iPureIntro.
      set (l' := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l' = None) by (apply not_elem_of_dom, is_fresh).
      destruct (decide (0 <= z)%Z) as [Hz|Hz].
      + destruct (elems !! Z.to_nat z) as [v|] eqn:Hget.
        * eexists [], _, _, []. eapply StepListGetSome; eauto.
        * eexists [], _, _, []. eapply StepListGetNone; eauto.
      + eexists [], _, _, []. eapply StepListGetNone; [exact Hlk | left; lia | exact Hnone].
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst; simplify_eq.
      + iMod (ghost_map_insert l' (HOImm (IOEnum "Option" "Some" v)) with "Hh") as "[Hh Hl']"; [done|].
        iMod (ghost_map_elem_persist with "Hl'") as "#Hl'".
        iModIntro. iSplitR; [done|].
        iSplitR "HΦ".
        * iExists mut_ops. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
        * simpl. iApply "HΦ". iExists l'. iSplitR; [done|]. iLeft. iExists v. iFrame "Hl'".
          iDestruct (big_sepL_lookup with "Helems") as "$"; done.
      + iMod (ghost_map_insert l' (HOImm (IOEnum "Option" "None" VUnit)) with "Hh") as "[Hh Hl']"; [done|].
        iMod (ghost_map_elem_persist with "Hl'") as "#Hl'".
        iModIntro. iSplitR; [done|].
        iSplitR "HΦ".
        * iExists mut_ops. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
        * simpl. iApply "HΦ". iExists l'. iSplitR; [done|]. iRight. iExists VUnit. iFrame "Hl'". done.
  Qed.

  Lemma wp_mut_list_new τ Φ :
    (∀ v, interp_val (TMutList τ) v -∗ Φ v) -∗
    WP EMutListNew {{ Φ }}.
  Proof.
    iIntros "HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iModIntro. iSplit.
    - iPureIntro.
      set (l := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l = None) by (apply not_elem_of_dom, is_fresh).
      eexists [], _, _, []. apply StepMutListNew; exact Hnone.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst.
      iMod (ghost_map_insert l (HOMutList []) with "Hh") as "[Hh Hl]"; [done|].
      iMod (inv_alloc (keelN .@ l) _
             (∃ elems, l ↪[keel_heap_name] HOMutList elems ∗ [∗ list] x ∈ elems, interp_val τ x)%I
             with "[Hl]") as "#Hinv".
      { iNext. iExists []. iFrame. done. }
      iModIntro. iSplitR; [done|].
      iSplitR "HΦ".
      + iExists mut_ops. iFrame. iPureIntro.
        intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
      + simpl. iApply "HΦ". iExists l. iSplitR; [done|]. done.
  Qed.

  Lemma wp_mut_list_push l τ v (mut0 : nat) Φ :
    inv (keelN .@ l) (∃ elems, l ↪[keel_heap_name] HOMutList elems ∗ [∗ list] x ∈ elems, interp_val τ x) -∗
    interp_val τ v -∗
    ghost_var keel_mut_name (1/2) mut0 -∗
    (∀ mut1 : nat, ghost_var keel_mut_name (1/2) mut1 -∗ Φ VUnit) -∗
    WP EMutListPush (EVal (VLoc l)) (EVal v) {{ Φ }}.
  Proof.
    iIntros "#Hinv #Hv Hmut0 HΦ".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iInv "Hinv" as "(%elems & >Hl & #Helems)" "Hclose".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], (EVal VUnit), _, []. eapply StepMutListPush; exact Hlk.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iMod (ghost_map_update (HOMutList (elems ++ [v])) with "Hh Hl") as "[Hh Hl]".
      iDestruct (ghost_var_agree with "Hmut Hmut0") as "->".
      iMod (ghost_var_update_halves (S mut0) with "Hmut Hmut0") as "[Hmut Hmut0]".
      iMod ("Hclose" with "[Hl]") as "_".
      { iNext. iExists (elems ++ [v]). iFrame. iApply big_sepL_app. iFrame "Helems". simpl; iFrame "Hv"; done. }
      iModIntro. simpl.
      iSplitR "Hmut0 HΦ".
      + iExists (S mut0). iFrame. iPureIntro. discriminate.
      + iSplitL; [|done]. iApply wp_value. by iApply "HΦ".
  Qed.

  Lemma wp_mut_list_get l τ z Φ :
    inv (keelN .@ l) (∃ elems, l ↪[keel_heap_name] HOMutList elems ∗ [∗ list] x ∈ elems, interp_val τ x) -∗
    (∀ v, interp_val (TOption τ) v -∗ Φ v) -∗
    WP EMutListGet (EVal (VLoc l)) (EVal (VInt z)) {{ Φ }}.
  Proof.
    iIntros "#Hinv HΦ".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iInv "Hinv" as "(%elems & >Hl & #Helems)" "Hclose".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro.
      set (l' := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l' = None) by (apply not_elem_of_dom, is_fresh).
      destruct (decide (0 <= z)%Z) as [Hz|Hz].
      + destruct (elems !! Z.to_nat z) as [v|] eqn:Hget.
        * eexists [], _, _, []. eapply StepMutListGetSome; eauto.
        * eexists [], _, _, []. eapply StepMutListGetNone; eauto.
      + eexists [], _, _, []. eapply StepMutListGetNone; [exact Hlk | left; lia | exact Hnone].
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      + iMod (ghost_map_insert l' (HOImm (IOEnum "Option" "Some" v)) with "Hh") as "[Hh Hl']"; [done|].
        iMod (ghost_map_elem_persist with "Hl'") as "#Hl'".
        iMod ("Hclose" with "[Hl]") as "_".
        { iNext. iExists elems. iFrame "Hl Helems". }
        iModIntro. simpl.
        iSplitR "HΦ".
        * iExists mut_ops. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
        * iSplitL; [|done]. iApply wp_value. iApply "HΦ". iExists l'. iSplitR; [done|]. iLeft. iExists v. iFrame "Hl'".
          iDestruct (big_sepL_lookup with "Helems") as "$"; done.
      + iMod (ghost_map_insert l' (HOImm (IOEnum "Option" "None" VUnit)) with "Hh") as "[Hh Hl']"; [done|].
        iMod (ghost_map_elem_persist with "Hl'") as "#Hl'".
        iMod ("Hclose" with "[Hl]") as "_".
        { iNext. iExists elems. iFrame "Hl Helems". }
        iModIntro. simpl.
        iSplitR "HΦ".
        * iExists mut_ops. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
        * iSplitL; [|done]. iApply wp_value. iApply "HΦ". iExists l'. iSplitR; [done|]. iRight. iExists VUnit. iFrame "Hl'". done.
  Qed.

  Lemma wp_class_new cn fn τ v Φ :
    interp_val τ v -∗
    (∀ vc, interp_val (TClass cn fn τ) vc -∗ Φ vc) -∗
    WP EClassNew cn fn (EVal v) {{ Φ }}.
  Proof.
    iIntros "#Hv HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iModIntro. iSplit.
    - iPureIntro.
      set (l := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l = None) by (apply not_elem_of_dom, is_fresh).
      eexists [], _, _, []. apply StepClassNew; exact Hnone.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst.
      iMod (ghost_map_insert l (HOClass cn fn v) with "Hh") as "[Hh Hl]"; [done|].
      iMod (inv_alloc (keelN .@ l) _
             (∃ fv, l ↪[keel_heap_name] HOClass cn fn fv ∗ interp_val τ fv)%I
             with "[Hl]") as "#Hinv".
      { iNext. iExists v. iFrame "Hl Hv". }
      iModIntro. iSplitR; [done|].
      iSplitR "HΦ".
      + iExists mut_ops. iFrame. iPureIntro.
        intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
      + simpl. iApply "HΦ". iExists l. iSplitR; [done|]. done.
  Qed.

  Lemma wp_class_get l cn fn τ Φ :
    inv (keelN .@ l) (∃ fv, l ↪[keel_heap_name] HOClass cn fn fv ∗ interp_val τ fv) -∗
    (∀ fv, interp_val τ fv -∗ Φ fv) -∗
    WP EClassGet (EVal (VLoc l)) fn {{ Φ }}.
  Proof.
    iIntros "#Hinv HΦ".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hrest)".
    iInv "Hinv" as "(%fv & >Hl & #Hfv)" "Hclose".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], (EVal fv), σ1, []. eapply StepClassGet; exact Hlk.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iMod ("Hclose" with "[Hl]") as "_".
      { iNext. iExists fv. iFrame "Hl Hfv". }
      iModIntro. simpl.
      iSplitR "HΦ"; [iExists mut_ops; iFrame|].
      iSplitL; [|done]. iApply wp_value. by iApply "HΦ".
  Qed.

  Lemma wp_class_set l cn fn τ v' (mut0 : nat) Φ :
    inv (keelN .@ l) (∃ fv, l ↪[keel_heap_name] HOClass cn fn fv ∗ interp_val τ fv) -∗
    interp_val τ v' -∗
    ghost_var keel_mut_name (1/2) mut0 -∗
    (∀ mut1 : nat, ghost_var keel_mut_name (1/2) mut1 -∗ Φ VUnit) -∗
    WP EClassSet (EVal (VLoc l)) fn (EVal v') {{ Φ }}.
  Proof.
    iIntros "#Hinv #Hv' Hmut0 HΦ".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iInv "Hinv" as "(%fv & >Hl & _)" "Hclose".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], (EVal VUnit), _, []. eapply StepClassSet; exact Hlk.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iMod (ghost_map_update (HOClass cn fn v') with "Hh Hl") as "[Hh Hl]".
      iDestruct (ghost_var_agree with "Hmut Hmut0") as "->".
      iMod (ghost_var_update_halves (S mut0) with "Hmut Hmut0") as "[Hmut Hmut0]".
      iMod ("Hclose" with "[Hl]") as "_".
      { iNext. iExists v'. iFrame "Hl Hv'". }
      iModIntro. simpl.
      iSplitR "Hmut0 HΦ".
      + iExists (S mut0). iFrame. iPureIntro. discriminate.
      + iSplitL; [|done]. iApply wp_value. by iApply "HΦ".
  Qed.

  Lemma wp_bytes_push l bs z (sc : gmap loc nat) Φ :
    sc !! l ≠ None ->
    l ↪[keel_heap_name] HOByteBuilder true bs -∗
    ghost_var keel_scopes_name (1/2) sc -∗
    (l ↪[keel_heap_name] HOByteBuilder true (bs ++ [z]) -∗
     ghost_var keel_scopes_name (1/2) sc -∗ Φ VUnit) -∗
    WP EBytesPush (EVal (VLoc l)) (EVal (VInt z)) {{ Φ }}.
  Proof.
    iIntros (Hsc_ne) "Hl Hsc0 HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iDestruct (ghost_var_agree with "Hsc Hsc0") as "%Hsc_eq".
    iModIntro. iSplit.
    - iPureIntro. eexists [], (EVal VUnit), _, [].
      eapply StepBytesPush; [exact Hlk | rewrite Hsc_eq; exact Hsc_ne].
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst; simplify_eq.
      iMod (ghost_map_update (HOByteBuilder true (bs ++ [z])) with "Hh Hl") as "[Hh Hl]".
      iModIntro. iSplitR; [done|].
      iSplitR "Hl Hsc0 HΦ".
      + iExists mut_ops. iFrame. iPureIntro.
        intros Hm0. eapply mut_preserved_update_builder; [apply Hpres; exact Hm0 | exact Hlk].
      + simpl. by iApply ("HΦ" with "Hl Hsc0").
  Qed.

  Lemma wp_bytes_len_bld l bs (sc : gmap loc nat) Φ :
    sc !! l ≠ None ->
    l ↪[keel_heap_name] HOByteBuilder true bs -∗
    ghost_var keel_scopes_name (1/2) sc -∗
    (l ↪[keel_heap_name] HOByteBuilder true bs -∗
     ghost_var keel_scopes_name (1/2) sc -∗ Φ (VInt (Z.of_nat (length bs)))) -∗
    WP EBytesLen (EVal (VLoc l)) {{ Φ }}.
  Proof.
    iIntros (Hsc_ne) "Hl Hsc0 HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iDestruct (ghost_map_lookup with "Hh Hl") as "%Hlk".
    iDestruct (ghost_var_agree with "Hsc Hsc0") as "%Hsc_eq".
    iModIntro. iSplit.
    - iPureIntro. eexists [], _, σ1, [].
      eapply StepBytesLenBld; [exact Hlk | rewrite Hsc_eq; exact Hsc_ne].
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst; simplify_eq.
      iModIntro. iSplitR; [done|].
      iSplitR "Hl Hsc0 HΦ"; [iExists mut_ops; iFrame; done|].
      simpl. by iApply ("HΦ" with "Hl Hsc0").
  Qed.

  Lemma wp_slice_read base off len bs z (sc : gmap loc nat) Φ :
    sc !! base ≠ None ->
    (off + len <= length bs)%nat ->
    (base ↪[keel_heap_name]□ HOImm (IOBytes bs) ∨
     base ↪[keel_heap_name]{#1/2} HOByteBuilder true bs) -∗
    ghost_var keel_scopes_name (1/2) sc -∗
    ((base ↪[keel_heap_name]□ HOImm (IOBytes bs) ∨
      base ↪[keel_heap_name]{#1/2} HOByteBuilder true bs) -∗
     ghost_var keel_scopes_name (1/2) sc -∗
     ∀ v, interp_val (TOption TInt) v -∗ Φ v) -∗
    WP ESliceRead (EVal (VFatHandle base off len)) (EVal (VInt z)) {{ Φ }}.
  Proof.
    iIntros (Hsc_ne Hbnd) "Hbase Hsc0 HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iDestruct (ghost_var_agree with "Hsc Hsc0") as "%Hsc_eq".
    iAssert (⌜σ1.(st_heap) !! base = Some (HOImm (IOBytes bs)) ∨
              σ1.(st_heap) !! base = Some (HOByteBuilder true bs)⌝ ∗
             (base ↪[keel_heap_name]□ HOImm (IOBytes bs) ∨
              base ↪[keel_heap_name]{#1/2} HOByteBuilder true bs) ∗
             ghost_map_auth keel_heap_name 1 σ1.(st_heap))%I
      with "[Hh Hbase]" as "(%Hlk_disj & Hbase & Hh)".
    { iDestruct "Hbase" as "[#Himm | Hbld]".
      - iDestruct (ghost_map_lookup with "Hh Himm") as "%Hlk".
        iFrame "Hh". iSplitR; [iPureIntro; left; exact Hlk|]. iLeft; done.
      - iDestruct (ghost_map_lookup with "Hh Hbld") as "%Hlk".
        iFrame "Hh". iSplitR; [iPureIntro; right; exact Hlk|]. iRight; done. }
    iModIntro. iSplit.
    - iPureIntro.
      set (l' := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l' = None) by (apply not_elem_of_dom, is_fresh).
      destruct (decide (0 <= z)%Z) as [Hz|Hz].
      + destruct (decide (Z.to_nat z < len)%nat) as [Hlt|Hge].
        * assert (Hlt_bs : (off + Z.to_nat z < length bs)%nat) by lia.
          destruct (lookup_lt_is_Some_2 bs (off + Z.to_nat z) Hlt_bs) as [byte Hget].
          eexists [], _, _, []. eapply StepSliceReadSome; [rewrite Hsc_eq; exact Hsc_ne | exact Hlk_disj | exact Hbnd | exact Hz | exact Hlt | exact Hget | exact Hnone].
        * eexists [], _, _, []. eapply StepSliceReadNone; [rewrite Hsc_eq; exact Hsc_ne | exact Hlk_disj | exact Hbnd | right; lia | exact Hnone].
      + eexists [], _, _, []. eapply StepSliceReadNone; [rewrite Hsc_eq; exact Hsc_ne | exact Hlk_disj | exact Hbnd | left; lia | exact Hnone].
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst.
      + iMod (ghost_map_insert l' (HOImm (IOEnum "Option" "Some" (VInt byte))) with "Hh") as "[Hh Hl']"; [done|].
        iMod (ghost_map_elem_persist with "Hl'") as "#Hl'".
        iModIntro. iSplitR; [done|].
        iSplitR "Hbase Hsc0 HΦ".
        * iExists mut_ops. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
        * simpl. iApply ("HΦ" with "Hbase Hsc0"). iExists l'. iSplitR; [done|].
          iLeft. iExists (VInt byte). iFrame "Hl'". iExists byte; done.
      + iMod (ghost_map_insert l' (HOImm (IOEnum "Option" "None" VUnit)) with "Hh") as "[Hh Hl']"; [done|].
        iMod (ghost_map_elem_persist with "Hl'") as "#Hl'".
        iModIntro. iSplitR; [done|].
        iSplitR "Hbase Hsc0 HΦ".
        * iExists mut_ops. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
        * simpl. iApply ("HΦ" with "Hbase Hsc0"). iExists l'. iSplitR; [done|].
          iRight. iExists VUnit. iFrame "Hl'". done.
  Qed.

  Lemma wp_io z (io0 : list Z) Φ :
    ghost_var keel_io_name (1/2) io0 -∗
    (ghost_var keel_io_name (1/2) (io0 ++ [z]) -∗ Φ VUnit) -∗
    WP EIo (EVal (VInt z)) {{ Φ }}.
  Proof.
    iIntros "Hio0 HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iDestruct (ghost_var_agree with "Hio Hio0") as "%Hio_eq".
    iModIntro. iSplit.
    - iPureIntro. eexists [], (EVal VUnit), _, []. apply StepIo.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst.
      iMod (ghost_var_update_halves (σ1.(st_io) ++ [z]) with "Hio Hio0") as "[Hio Hio0]".
      iModIntro. iSplitR; [done|].
      iSplitR "Hio0 HΦ".
      + iExists mut_ops. simpl. iFrame. iPureIntro.
        intros Hm0. apply mut_preserved_same_heap, Hpres; exact Hm0.
      + simpl. by iApply "HΦ".
  Qed.

  Lemma wp_await v (susp0 : nat) Φ :
    ghost_var keel_scopes_name (1/2) (∅ : gmap loc nat) -∗
    ghost_var keel_susp_name (1/2) susp0 -∗
    (ghost_var keel_scopes_name (1/2) (∅ : gmap loc nat) -∗
     ghost_var keel_susp_name (1/2) (S susp0) -∗ Φ v) -∗
    WP EAwait (EVal v) {{ Φ }}.
  Proof.
    iIntros "Hsc0 Hsusp0 HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iDestruct (ghost_var_agree with "Hsc Hsc0") as "%Hsc_empty".
    iDestruct (ghost_var_agree with "Hsusp Hsusp0") as "%Hsusp_eq".
    iModIntro. iSplit.
    - iPureIntro. eexists [], (EVal v), _, []. apply StepAwait; exact Hsc_empty.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst.
      iMod (ghost_var_update_halves (S σ1.(st_susp)) with "Hsusp Hsusp0") as "[Hsusp Hsusp0]".
      iModIntro. iSplitR; [done|].
      iSplitR "Hsc0 Hsusp0 HΦ".
      + iExists mut_ops. simpl. iFrame. iPureIntro.
        intros Hm0. apply mut_preserved_same_heap, Hpres; exact Hm0.
      + simpl. by iApply ("HΦ" with "Hsc0 Hsusp0").
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Fundamental Theorem: Static Typing Implies Iris Semantic Typing          *)
  (* ------------------------------------------------------------------------ *)

  Theorem fundamental_typed Γ Σs E e τ :
    typed Γ Σs E e τ ->
    ⊢ sem_typed Γ Σs E e τ.
  Proof.
    induction 1 as [
      (* T_Sub *) Γ Σs E1 E2 e τ Hty IH Hsub
    | (* T_Unit *) Γ Σs E
    | (* T_Bool *) Γ Σs E b
    | (* T_Int *) Γ Σs E z
    | (* T_Var *) Γ Σs E x τ Hlk Hnone
    | (* T_Let *) Γ Σs E b e1 e2 τ1 τ2 Hty1 IH1 Hty2 IH2
    | (* T_If *) Γ Σs E c t f τ Htyc IHc Htyt IHt Htyf IHf
    | (* T_BinOpAdd *) Γ Σs E e1 e2 Hty1 IH1 Hty2 IH2
    | (* T_BinOpLt *) Γ Σs E e1 e2 Hty1 IH1 Hty2 IH2
    | (* T_BinOpEqInt *) Γ Σs E e1 e2 Hty1 IH1 Hty2 IH2
    | (* T_BinOpEqBool *) Γ Σs E e1 e2 Hty1 IH1 Hty2 IH2
    | (* T_BinOpEqUnit *) Γ Σs E e1 e2 Hty1 IH1 Hty2 IH2
    | (* T_Tuple *) Γ Σs E e1 e2 τ1 τ2 Hty1 IH1 Hty2 IH2
    | (* T_Proj0 *) Γ Σs E e τ1 τ2 Hty IH
    | (* T_Proj1 *) Γ Σs E e τ1 τ2 Hty IH
    | (* T_Record *) Γ Σs E rn f1 f2 e1 e2 τ1 τ2 Hne Hty1 IH1 Hty2 IH2
    | (* T_Field1 *) Γ Σs E e rn f1 f2 τ1 τ2 Hty IH
    | (* T_Field2 *) Γ Σs E e rn f1 f2 τ1 τ2 Hne Hty IH
    | (* T_Copy1 *) Γ Σs E e v rn f1 f2 τ1 τ2 Hty1 IH1 Hty2 IH2
    | (* T_Copy2 *) Γ Σs E e v rn f1 f2 τ1 τ2 Hne Hty1 IH1 Hty2 IH2
    | (* T_Enum1 *) Γ Σs E en t1 t2 e τ1 τ2 Hne Hty IH
    | (* T_Enum2 *) Γ Σs E en t1 t2 e τ1 τ2 Hne Hty IH
    | (* T_Match *) Γ Σs E scrut en t1 t2 x1 b1 x2 b2 τ1 τ2 τr Hne Htysc IHsc Hty1 IH1 Hty2 IH2
    | (* T_ListNil *) Γ Σs E τ
    | (* T_ListCons *) Γ Σs E hd tl τ Hty1 IH1 Hty2 IH2
    | (* T_ListGet *) Γ Σs E lst idx τ Hty1 IH1 Hty2 IH2
    | (* T_BytesNew *) Γ Σs E bs
    | (* T_BytesLenImm *) Γ Σs E e Hty IH
    | (* T_BytesLenScoped *) Γ Σs E x Hlk Hnone
    | (* T_MutListNew *) Γ Σs E τ
    | (* T_MutListPush *) Γ Σs E lst v τ Hmut Hty1 IH1 Hty2 IH2
    | (* T_MutListGet *) Γ Σs E lst idx τ Hty1 IH1 Hty2 IH2
    | (* T_ClassNew *) Γ Σs E cn fn e τ Hty IH
    | (* T_ClassGet *) Γ Σs E e cn fn τ Hty IH
    | (* T_ClassSet *) Γ Σs E e v cn fn τ Hmut Hty1 IH1 Hty2 IH2
    | (* T_Lam *) Γ Σs E sendable f x body τa τr Ef Hsend Hty IH
    | (* T_App *) Γ Σs E sendable e1 e2 τa τr Ef Hsub Hms_empty Hty1 IH1 Hty2 IH2
    | (* T_BuildBytes *) Γ Σs E b body τ_body Hnosusp Hty IH
    | (* T_BytesPush *) Γ Σs E x byte Hlk Hnone Hty IH
    | (* T_WithSliceImm *) Γ Σs E src eoff elen b body τr Hnosusp Htys IHs Htyo IHo Htyl IHl Htyb IHb
    | (* T_WithSliceBld *) Γ Σs E x_bld eoff elen b body τr Hnosusp Hlk Hnone Htyo IHo Htyl IHl Htyb IHb
    | (* T_SliceRead *) Γ Σs E x idx Hlk Hnone Hty IH
    | (* T_ScopedCall2 *) Γ Σs E x1 x2 body a1 a2 τr Hnosusp Ha_ne Hx_ne Hlk1 Hlk2 Hgn1 Hgn2 Htyb IHb
    | (* T_AllocSync *) Γ Σs E e τ Hty IH
    | (* T_Io *) Γ Σs E e Hio Hty IH
    | (* T_Await *) Γ E e τ Hasync Hty IH
    | (* T_Dict2 *) Γ Σs E m1 e1 a1 r1 ef1 sb1 m2 e2 a2 r2 ef2 sb2 Hne Hty1 IH1 Hty2 IH2
    | (* T_Dispatch1 *) Γ Σs E dict arg m1 a1 r1 ef1 m2 a2 r2 ef2 Hsub Hms_empty Hty1 IH1 Hty2 IH2
    | (* T_Dispatch2 *) Γ Σs E dict arg m1 a1 r1 ef1 m2 a2 r2 ef2 Hne Hsub Hms_empty Hty1 IH1 Hty2 IH2
    ].

    - (* T_Sub *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc".
      iDestruct (eff_pre_sub _ _ _ _ _ _ Hsub with "Heff") as "Heff".
      iPoseProof (IH with "HΓ Heff Hsc") as "Hwp".
      iApply (wp_wand with "Hwp").
      iIntros (v) "(Hv & Hpost & Hsc)".
      iFrame "Hv Hsc". by iApply eff_post_sub.

    - (* T_Unit *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply wp_value. iFrame "Hsc". iSplitR; [done|]. by iApply eff_pre_to_post.

    - (* T_Bool *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply wp_value. iFrame "Hsc". iSplitR; [iExists b; done|]. by iApply eff_pre_to_post.

    - (* T_Int *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply wp_value. iFrame "Hsc". iSplitR; [iExists z; done|]. by iApply eff_pre_to_post.

    - (* T_Var *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iDestruct (big_sepM_lookup _ Γ x τ with "HΓ") as "(%v & %Hv & #Hval)"; [exact Hlk|].
      rewrite Hv. iApply wp_value. iFrame "Hval Hsc". by iApply eff_pre_to_post.

    - (* T_Let *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (LetCtx b _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "#Hv1 Heff1 Hsc Hback". simpl.
      iApply wp_let. iNext.
      rewrite <- subst_map_binder_insert.
      iDestruct (scope_interp_split_binder _ _ b with "Hsc") as "[Hsc_del Hsc_rest]".
      iDestruct (scope_interp_binder_insert_irrel _ _ b v1 with "Hsc_del") as "Hsc_in".
      iPoseProof (env_interp_binder_insert _ _ b τ1 v1 with "HΓ Hv1") as "#HΓ'".
      iPoseProof (IH2 with "HΓ' Heff1 Hsc_in") as "Hwp2".
      iApply (wp_wand with "Hwp2").
      iIntros (v2) "(Hv2 & Hpost1 & Hsc_out)".
      iFrame "Hv2". iSplitL "Hback Hpost1"; [by iApply "Hback"|].
      iApply "Hsc_rest". iApply (scope_interp_binder_insert_back with "Hsc_out").

    - (* T_If *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (IfCtx _ _) with "Heff Hsc [HΓ]"); [by iApply IHc|].
      iIntros (vc io1 s1 m1) "(%b & ->) Heff1 Hsc Hback". simpl.
      destruct b.
      + iApply wp_pure_step; [done | intros σ; apply StepIfTrue | intros ? ? ? ? ? Hs; inversion Hs; auto |].
        iNext. iApply (wp_wand with "[HΓ Heff1 Hsc]"); [by iApply (IHt with "HΓ Heff1 Hsc")|].
        iIntros (vr) "(Hvr & Hpost1 & Hsc)". iFrame "Hvr Hsc". by iApply "Hback".
      + iApply wp_pure_step; [done | intros σ; apply StepIfFalse | intros ? ? ? ? ? Hs; inversion Hs; auto |].
        iNext. iApply (wp_wand with "[HΓ Heff1 Hsc]"); [by iApply (IHf with "HΓ Heff1 Hsc")|].
        iIntros (vr) "(Hvr & Hpost1 & Hsc)". iFrame "Hvr Hsc". by iApply "Hback".

    - (* T_BinOpAdd *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (BinOpLCtx OpAdd _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "(%z1 & ->) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (BinOpRCtx OpAdd _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2) "(%z2 & ->) Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepBinOp; reflexivity | intros ? ? ? ? ? Hs; inversion Hs; simpl in *; simplify_eq; auto |].
      iNext. iApply wp_value. iFrame "Hsc". iSplitR; [iExists (z1 + z2)%Z; done|].
      iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_BinOpLt *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (BinOpLCtx OpLt _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "(%z1 & ->) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (BinOpRCtx OpLt _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2) "(%z2 & ->) Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepBinOp; reflexivity | intros ? ? ? ? ? Hs; inversion Hs; simpl in *; simplify_eq; auto |].
      iNext. iApply wp_value. iFrame "Hsc". iSplitR; [iExists (bool_decide (z1 < z2)%Z); done|].
      iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_BinOpEqInt *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (BinOpLCtx OpEq _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "(%z1 & ->) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (BinOpRCtx OpEq _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2) "(%z2 & ->) Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepBinOp; reflexivity | intros ? ? ? ? ? Hs; inversion Hs; simpl in *; simplify_eq; auto |].
      iNext. iApply wp_value. iFrame "Hsc". iSplitR; [iExists (bool_decide (z1 = z2)); done|].
      iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_BinOpEqBool *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (BinOpLCtx OpEq _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "(%b1 & ->) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (BinOpRCtx OpEq _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2) "(%b2 & ->) Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepBinOp; reflexivity | intros ? ? ? ? ? Hs; inversion Hs; simpl in *; simplify_eq; auto |].
      iNext. iApply wp_value. iFrame "Hsc". iSplitR; [iExists (bool_decide (b1 = b2)); done|].
      iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_BinOpEqUnit *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (BinOpLCtx OpEq _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "-> Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (BinOpRCtx OpEq _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2) "-> Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepBinOp; reflexivity | intros ? ? ? ? ? Hs; inversion Hs; simpl in *; simplify_eq; auto |].
      iNext. iApply wp_value. iFrame "Hsc". iSplitR; [iExists true; done|].
      iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_Tuple *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (TupleLCtx _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "#Hv1 Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (TupleRCtx _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2) "#Hv2 Heff2 Hsc Hback2". simpl.
      iApply (wp_alloc_imm (IOTuple v1 v2));
        [intros σ l Hl; apply StepTuple; exact Hl
        | intros σ κ e' σ' efs Hs; inversion Hs; subst; eexists l; repeat split; done
        | done |].
      iIntros (l) "#Hl". iFrame "Hsc".
      iSplitR "Heff2 Hback1 Hback2".
      + iExists l, v1, v2. iFrame "Hl Hv1 Hv2". done.
      + iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_Proj0 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (ProjCtx 0) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "(%l & %v1 & %v2 & -> & #Hl & #Hv1 & #Hv2) Heff1 Hsc Hback". simpl.
      iApply (wp_read_imm_val l (IOTuple v1 v2) _ v1 with "Hl");
        [done
        | intros σ Hlk; eapply StepProj0; exact Hlk
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; auto |].
      iFrame "Hv1 Hsc". iApply "Hback". by iApply eff_pre_to_post.

    - (* T_Proj1 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (ProjCtx 1) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "(%l & %v1 & %v2 & -> & #Hl & #Hv1 & #Hv2) Heff1 Hsc Hback". simpl.
      iApply (wp_read_imm_val l (IOTuple v1 v2) _ v2 with "Hl");
        [done
        | intros σ Hlk; eapply StepProj1; exact Hlk
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; auto |].
      iFrame "Hv2 Hsc". iApply "Hback". by iApply eff_pre_to_post.

    - (* T_Record *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (RecordLCtx rn f1 f2 _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1) "#Hv1 Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (RecordRCtx rn f1 f2 _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2) "#Hv2 Heff2 Hsc Hback2". simpl.
      iApply (wp_alloc_imm (IORecord rn f1 v1 f2 v2));
        [intros σ l Hl; apply StepRecord; exact Hl
        | intros σ κ e' σ' efs Hs; inversion Hs; subst; eexists l; repeat split; done
        | done |].
      iIntros (l) "#Hl". iFrame "Hsc".
      iSplitR "Heff2 Hback1 Hback2".
      + iExists l, v1, v2. iFrame "Hl Hv1 Hv2". done.
      + iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_Field1 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (FieldCtx f1) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "(%l & %v1 & %v2 & -> & #Hl & #Hv1 & #Hv2) Heff1 Hsc Hback". simpl.
      iApply (wp_read_imm_val l (IORecord rn f1 v1 f2 v2) _ v1 with "Hl");
        [done
        | intros σ Hlk; eapply StepField1; exact Hlk
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; try contradiction; auto |].
      iFrame "Hv1 Hsc". iApply "Hback". by iApply eff_pre_to_post.

    - (* T_Field2 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (FieldCtx f2) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "(%l & %v1 & %v2 & -> & #Hl & #Hv1 & #Hv2) Heff1 Hsc Hback". simpl.
      iApply (wp_read_imm_val l (IORecord rn f1 v1 f2 v2) _ v2 with "Hl");
        [done
        | intros σ Hlk; eapply StepField2; [exact Hlk | exact Hne]
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; try contradiction; auto |].
      iFrame "Hv2 Hsc". iApply "Hback". by iApply eff_pre_to_post.

    - (* T_Copy1 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (CopyLCtx f1 _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vr io1 s1 m1) "(%l & %v1 & %v2 & -> & #Hl & #Hv1 & #Hv2) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (CopyRCtx _ f1) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v' io2 s2 m2) "#Hv' Heff2 Hsc Hback2". simpl.
      iApply (wp_copy_imm l (IORecord rn f1 v1 f2 v2) (IORecord rn f1 v' f2 v2) with "Hl");
        [done
        | intros σ l' Hlk Hnone; eapply StepCopy1; eauto
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; try contradiction; eexists l'; repeat split; done |].
      iIntros (l') "#Hl'". iFrame "Hsc".
      iSplitR "Heff2 Hback1 Hback2".
      + iExists l', v', v2. iFrame "Hl' Hv' Hv2". done.
      + iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_Copy2 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (CopyLCtx f2 _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vr io1 s1 m1) "(%l & %v1 & %v2 & -> & #Hl & #Hv1 & #Hv2) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (CopyRCtx _ f2) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v' io2 s2 m2) "#Hv' Heff2 Hsc Hback2". simpl.
      iApply (wp_copy_imm l (IORecord rn f1 v1 f2 v2) (IORecord rn f1 v1 f2 v') with "Hl");
        [done
        | intros σ l' Hlk Hnone; eapply StepCopy2; eauto
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; try contradiction; eexists l'; repeat split; done |].
      iIntros (l') "#Hl'". iFrame "Hsc".
      iSplitR "Heff2 Hback1 Hback2".
      + iExists l', v1, v'. iFrame "Hl' Hv1 Hv'". done.
      + iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_Enum1 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (EnumCtx en t1) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "#Hv Heff1 Hsc Hback". simpl.
      iApply (wp_alloc_imm (IOEnum en t1 v));
        [intros σ l Hl; apply StepEnum; exact Hl
        | intros σ κ e' σ' efs Hs; inversion Hs; subst; eexists l; repeat split; done
        | done |].
      iIntros (l) "#Hl". iFrame "Hsc".
      iSplitR "Heff1 Hback".
      + iExists l. iSplitR; [done|]. iLeft. iExists v. iFrame "Hl Hv".
      + iApply "Hback". by iApply eff_pre_to_post.

    - (* T_Enum2 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (EnumCtx en t2) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "#Hv Heff1 Hsc Hback". simpl.
      iApply (wp_alloc_imm (IOEnum en t2 v));
        [intros σ l Hl; apply StepEnum; exact Hl
        | intros σ κ e' σ' efs Hs; inversion Hs; subst; eexists l; repeat split; done
        | done |].
      iIntros (l) "#Hl". iFrame "Hsc".
      iSplitR "Heff1 Hback".
      + iExists l. iSplitR; [done|]. iRight. iExists v. iFrame "Hl Hv".
      + iApply "Hback". by iApply eff_pre_to_post.

    - (* T_Match *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (MatchCtx t1 x1 _ t2 x2 _) with "Heff Hsc [HΓ]"); [by iApply IHsc|].
      iIntros (v io1 s1 m1) "(%l & -> & [(%v1 & #Hl & #Hv1) | (%v2 & #Hl & #Hv2)]) Heff1 Hsc Hback"; simpl.
      + iApply (wp_match_step l en t1 t2 x1 _ x2 _ t1 v1 with "Hl"); [exact Hne | left; reflexivity |].
        rewrite decide_True //. iNext.
        rewrite <- subst_map_binder_insert.
        iDestruct (scope_interp_split_binder _ _ x1 with "Hsc") as "[Hsc_del Hsc_rest]".
        iDestruct (scope_interp_binder_insert_irrel _ _ x1 v1 with "Hsc_del") as "Hsc_in".
        iPoseProof (env_interp_binder_insert _ _ x1 τ1 v1 with "HΓ Hv1") as "#HΓ'".
        iApply (wp_wand with "[Heff1 Hsc_in]"); [by iApply (IH1 with "HΓ' Heff1 Hsc_in")|].
        iIntros (vr) "(Hvr & Hpost1 & Hsc_out)".
        iFrame "Hvr". iSplitL "Hback Hpost1"; [by iApply "Hback"|].
        iApply "Hsc_rest". iApply (scope_interp_binder_insert_back with "Hsc_out").
      + iApply (wp_match_step l en t1 t2 x1 _ x2 _ t2 v2 with "Hl"); [exact Hne | right; reflexivity |].
        rewrite decide_False //. iNext.
        rewrite <- subst_map_binder_insert.
        iDestruct (scope_interp_split_binder _ _ x2 with "Hsc") as "[Hsc_del Hsc_rest]".
        iDestruct (scope_interp_binder_insert_irrel _ _ x2 v2 with "Hsc_del") as "Hsc_in".
        iPoseProof (env_interp_binder_insert _ _ x2 τ2 v2 with "HΓ Hv2") as "#HΓ'".
        iApply (wp_wand with "[Heff1 Hsc_in]"); [by iApply (IH2 with "HΓ' Heff1 Hsc_in")|].
        iIntros (vr) "(Hvr & Hpost1 & Hsc_out)".
        iFrame "Hvr". iSplitL "Hback Hpost1"; [by iApply "Hback"|].
        iApply "Hsc_rest". iApply (scope_interp_binder_insert_back with "Hsc_out").

    - (* T_ListNil *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_alloc_imm (IOList []));
        [intros σ l Hl; apply StepListNil; exact Hl
        | intros σ κ e' σ' efs Hs; inversion Hs; subst; eexists l; repeat split; done
        | done |].
      iIntros (l) "#Hl". iFrame "Hsc".
      iSplitR "Heff".
      + iExists l, []. iSplitR; [done|]. iFrame "Hl". done.
      + by iApply eff_pre_to_post.

    - (* T_ListCons *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (ListConsLCtx _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vhd io1 s1 m1) "#Hvhd Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (ListConsRCtx _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (vtl io2 s2 m2) "(%ltl & %elems & -> & #Hltl & #Helems) Heff2 Hsc Hback2". simpl.
      iApply (wp_copy_imm ltl (IOList elems) (IOList (vhd :: elems)) with "Hltl");
        [done
        | intros σ l' Hlk Hnone; eapply StepListCons; eauto
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; eexists l; repeat split; done |].
      iIntros (l') "#Hl'". iFrame "Hsc".
      iSplitR "Heff2 Hback1 Hback2".
      + iExists l', (vhd :: elems). iFrame "Hl'". simpl. iFrame "Hvhd Helems". done.
      + iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_ListGet *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (ListGetLCtx _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vl io1 s1 m1) "(%l & %elems & -> & #Hl & #Helems) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (ListGetRCtx _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (vz io2 s2 m2) "(%z & ->) Heff2 Hsc Hback2". simpl.
      iApply (wp_list_get l elems z τ with "Hl Helems").
      iIntros (vr) "Hvr". iFrame "Hvr Hsc".
      iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_BytesNew *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_alloc_imm (IOBytes bs));
        [intros σ l Hl; apply StepBytesNew; exact Hl
        | intros σ κ e' σ' efs Hs; inversion Hs; subst; eexists l; repeat split; done
        | done |].
      iIntros (l) "#Hl". iFrame "Hsc".
      iSplitR "Heff".
      + iExists l, bs. iFrame "Hl". done.
      + by iApply eff_pre_to_post.

    - (* T_BytesLenImm *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff BytesLenCtx with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "(%l & %bs & -> & #Hl) Heff1 Hsc Hback". simpl.
      iApply (wp_read_imm_val l (IOBytes bs) _ (VInt (Z.of_nat (length bs))) with "Hl");
        [done
        | intros σ Hlk; eapply StepBytesLenImm; exact Hlk
        | intros σ κ e' σ' efs Hlk Hs; inversion Hs; subst; simplify_eq; auto |].
      iFrame "Hsc". iSplitR; [iExists _; done|]. iApply "Hback". by iApply eff_pre_to_post.

    - (* T_BytesLenScoped *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iDestruct (big_sepM_delete _ Σs x STBytesMut with "Hsc") as "[(%v & %Hv & %l & %bs & -> & Hl & %Hsc_ne) Hsc_del]";
        [exact Hlk|].
      rewrite Hv.
      iDestruct "Heff" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut)".
      iApply (wp_bytes_len_bld l bs sc with "Hl Hsc_var"); [exact Hsc_ne|].
      iIntros "Hl Hsc_var".
      iSplitR; [iExists _; done|].
      iSplitL "Hsc_var Hio Hsusp Hmut".
      + iApply eff_pre_to_post. iFrame. done.
      + iApply (big_sepM_delete _ Σs x STBytesMut); [exact Hlk|].
        iFrame "Hsc_del". iExists (VLoc l). iSplitR; [done|].
        iExists l, bs. iFrame. done.

    - (* T_MutListNew *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_mut_list_new τ).
      iIntros (v) "Hv". iFrame "Hv Hsc". by iApply eff_pre_to_post.

    - (* T_MutListPush *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (MutListPushLCtx _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vl io1 s1 m1) "(%l & -> & #Hinv) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (MutListPushRCtx _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (vv io2 s2 m2) "#Hvv Heff2 Hsc Hback2". simpl.
      iDestruct "Heff2" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut2)".
      iApply (wp_mut_list_push l τ vv m2 with "Hinv Hvv Hmut2").
      iIntros (m3) "Hmut3".
      iFrame "Hsc". iSplitR; [done|].
      iApply "Hback1". iApply "Hback2".
      unfold eff_post. rewrite Hmut.
      iFrame "Hsc_var".
      iSplitL "Hio"; [destruct (er_io E); [iExists io2|]; done|].
      iSplitL "Hsusp"; [destruct (er_async E || er_poly E)%bool; [iExists s2|]; done|].
      iExists m3. done.

    - (* T_MutListGet *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (MutListGetLCtx _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vl io1 s1 m1) "(%l & -> & #Hinv) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (MutListGetRCtx _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (vz io2 s2 m2) "(%z & ->) Heff2 Hsc Hback2". simpl.
      iApply (wp_mut_list_get l τ z with "Hinv").
      iIntros (vr) "Hvr". iFrame "Hvr Hsc".
      iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_ClassNew *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (ClassNewCtx cn fn) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (vv io1 s1 m1) "#Hvv Heff1 Hsc Hback". simpl.
      iApply (wp_class_new cn fn τ vv with "Hvv").
      iIntros (vc) "Hvc". iFrame "Hvc Hsc". iApply "Hback". by iApply eff_pre_to_post.

    - (* T_ClassGet *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (ClassGetCtx fn) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (vc io1 s1 m1) "(%l & -> & #Hinv) Heff1 Hsc Hback". simpl.
      iApply (wp_class_get l cn fn τ with "Hinv").
      iIntros (fv) "Hfv". iFrame "Hfv Hsc". iApply "Hback". by iApply eff_pre_to_post.

    - (* T_ClassSet *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (ClassSetLCtx fn _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vc io1 s1 m1) "(%l & -> & #Hinv) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (ClassSetRCtx _ fn) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (vv io2 s2 m2) "#Hvv Heff2 Hsc Hback2". simpl.
      iDestruct "Heff2" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut2)".
      iApply (wp_class_set l cn fn τ vv m2 with "Hinv Hvv Hmut2").
      iIntros (m3) "Hmut3".
      iFrame "Hsc". iSplitR; [done|].
      iApply "Hback1". iApply "Hback2".
      unfold eff_post. rewrite Hmut.
      iFrame "Hsc_var".
      iSplitL "Hio"; [destruct (er_io E); [iExists io2|]; done|].
      iSplitL "Hsusp"; [destruct (er_async E || er_poly E)%bool; [iExists s2|]; done|].
      iExists m3. done.

    - (* T_Lam *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      set (v_clos := VClosure sendable f x (subst_map (binder_delete x (binder_delete f vs)) body)).
      iApply wp_pure_step; [done | intros σ; apply StepLam | intros ? ? ? ? ? Hs; inversion Hs; auto |].
      iNext. iApply wp_value. iFrame "Hsc".
      iSplitR "Heff".
      + simpl. unfold interp_fn_spec.
        iSplitR; [iExists _, _, _, _; done|].
        iLöb as "IHrec".
        iModIntro.
        iIntros (v_arg sc' io' s' m') "#Hv_arg Heff'".
        iApply wp_pure_step; [done | intros σ; apply StepApp | intros ? ? ? ? ? Hs; inversion Hs; auto |].
        iNext.
        iAssert (interp_val (TFn sendable τa τr Ef) v_clos) as "#Hself".
        { simpl. unfold interp_fn_spec. iSplitR; [iExists _, _, _, _; done|]. iExact "IHrec". }
        replace (subst' f v_clos (subst' x v_arg (subst_map (binder_delete x (binder_delete f vs)) body)))
          with (subst_map (binder_insert x v_arg (binder_insert f v_clos vs)) body)
          by (rewrite subst_map_binder_insert_2 (binder_delete_commute f x); reflexivity).
        iPoseProof (env_interp_binder_insert_2 _ _ x τa v_arg f (TFn sendable τa τr Ef) v_clos
                      with "HΓ Hv_arg Hself") as "#HΓ'".
        iAssert (scope_interp ∅ (binder_insert x v_arg (binder_insert f v_clos vs)) sc') as "Hsc_emp".
        { unfold scope_interp. rewrite big_sepM_empty. done. }
        iPoseProof (IH with "HΓ' Heff' Hsc_emp") as "Hwp_body".
        iApply (wp_wand with "Hwp_body").
        iIntros (vr) "(Hvr & Hpost' & _)". iFrame.
      + by iApply eff_pre_to_post.

    - (* T_App *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (AppLCtx _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vf io1 s1 m1) "[_ #Hvf] Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (AppRCtx _) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (va io2 s2 m2) "#Hva Heff2 Hsc Hback2". simpl.
      iDestruct (eff_pre_sub Ef E with "Heff2") as "Heff_f"; [exact Hsub|].
      iPoseProof ("Hvf" with "Hva Heff_f") as "Hwp_app".
      iApply (wp_wand with "Hwp_app").
      iIntros (vr) "(Hvr & Hpost_f)".
      iFrame "Hvr Hsc". iApply "Hback1". iApply "Hback2".
      by iApply eff_post_sub.

    - (* T_BuildBytes: O(1) freeze on build exit, zero / Mut needed *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iDestruct (scope_interp_dom_valid with "Hsc") as "(%Hdom & Hsc)".
      iDestruct "Heff" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut)".
      iApply wp_lift_base_step; [done|].
      iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio_s & Hsusp_s & Hsc_s & Hmut_s & %Hpres)".
      iDestruct (ghost_var_agree with "Hsc_s Hsc_var") as "%Hsc_eq".
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hclose".
      iSplit.
      + iPureIntro.
        set (l := fresh (dom σ1.(st_heap) ∪ dom σ1.(st_scopes))).
        assert (Hl_h : σ1.(st_heap) !! l = None).
        { apply not_elem_of_dom. pose proof (is_fresh (dom σ1.(st_heap) ∪ dom σ1.(st_scopes))). set_solver. }
        assert (Hl_s : σ1.(st_scopes) !! l = None).
        { apply not_elem_of_dom. pose proof (is_fresh (dom σ1.(st_heap) ∪ dom σ1.(st_scopes))). set_solver. }
        eexists [], _, _, []. apply (StepBuildBytesEnter _ _ l σ1 Hl_h Hl_s).
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hclose" as "_".
        revert Hsc_eq; inversion Hstep; subst; intros Hsc_eq.
        iMod (ghost_map_insert l (HOByteBuilder true []) with "Hh") as "[Hh Hl]"; [done|].
        iMod (ghost_var_update_halves (scope_inc l sc) with "Hsc_s Hsc_var") as "[Hsc_s Hsc_var]".
        iModIntro. simpl.
        iSplitL "Hh Hio_s Hsusp_s Hsc_s Hmut_s".
        { iExists mut_ops. rewrite Hsc_eq. iFrame. iPureIntro.
          intros Hm0.
          intros k hok Hmut_k Hlk0. simpl.
          pose proof (Hpres Hm0 k hok Hmut_k Hlk0) as Hlk_k.
          destruct (decide (k = l)) as [->|Hne]; [congruence | rewrite lookup_insert_ne //]. }
        clear Hsc_eq.
        iSplitL; [|done].
        rewrite <- subst_map_binder_insert.
        iDestruct (scope_interp_split_binder _ _ b with "Hsc") as "[Hsc_del Hsc_rest]".
        iDestruct (scope_interp_binder_insert_irrel _ _ b (VLoc l) with "Hsc_del") as "Hsc_del_in".
        iDestruct (scope_interp_inc l with "Hsc_del_in") as "Hsc_del_inc".
        iPoseProof (env_interp_delete _ _ b with "HΓ") as "#HΓ_del".
        iPoseProof (env_interp_binder_insert_irrel _ _ b (VLoc l) with "HΓ_del") as "#HΓ_in".
        iAssert (eff_pre E (scope_inc l sc) io0 susp0 mut0) with "[Hsc_var Hio Hsusp Hmut]" as "Heff_in".
        { iFrame. iPureIntro. split; [apply sc_pos_inc; exact Hpos | intros Hm; exfalso; exact (Hnosusp Hm)]. }
        iApply (wp_bind (fill [BuildBytesEndCtx l])).
        destruct b as [|yb].
        * (* BAnon: builder l is anonymous, frame Hl across body *)
          simpl in *.
          iPoseProof (IH with "HΓ_in Heff_in Hsc_del_inc") as "Hwp_body".
          iApply (wp_wand with "Hwp_body").
          iIntros (vb) "(_ & (Hsc_var & Hio & Hsusp & Hmut) & Hsc_out)". simpl.
          iApply wp_lift_atomic_base_step_no_fork; [done|].
          iIntros (σ3 ns3 κ3 κs3 nt3) "(%m3 & Hh3 & Hio3 & Hsusp3 & Hsc3 & Hmut3 & %Hpres3)".
          iDestruct (ghost_map_lookup with "Hh3 Hl") as "%Hlk3".
          iDestruct (ghost_var_agree with "Hsc3 Hsc_var") as "%Hsc3_eq".
          iModIntro. iSplit.
          { iPureIntro. eexists [], (EVal (VLoc l)), _, [].
            eapply StepBuildBytesExit; [exact Hlk3 | rewrite Hsc3_eq; apply scope_inc_lookup_self]. }
          iIntros "!>" (e4 σ4 efs4 Hstep4) "_".
          revert Hsc3_eq; inversion Hstep4; subst; simplify_eq; intros Hsc3_eq.
          iMod (ghost_map_update (HOImm (IOBytes [])) with "Hh3 Hl") as "[Hh3 Hl]".
          iMod (ghost_map_elem_persist with "Hl") as "#Hl".
          iMod (ghost_var_update_halves sc with "Hsc3 Hsc_var") as "[Hsc3 Hsc_var]".
          iModIntro. iSplitR; [done|].
          iSplitL "Hh3 Hio3 Hsusp3 Hsc3 Hmut3".
          { iExists m3. simpl. rewrite Hsc3_eq scope_dec_inc //. iFrame. iPureIntro.
            intros Hm0. eapply mut_preserved_update_builder; [apply Hpres3; exact Hm0 | exact Hlk3]. }
          simpl. iSplitR.
          { iExists l, []. iFrame "Hl". done. }
          iSplitL "Hsc_var Hio Hsusp Hmut"; [iFrame|].
          iApply "Hsc_rest".
          iApply (scope_interp_change_sc _ _ (scope_inc l sc) sc with "Hsc_out"); exact Hdom.
        * (* BNamed yb: insert yb ↦ STBytesMut into scope_interp *)
          simpl in *.
          iAssert (scope_interp (<[yb := STBytesMut]> Σs) (<[yb := VLoc l]> vs) (scope_inc l sc))
            with "[Hl Hsc_del_inc]" as "Hsc_in".
          { rewrite -(insert_delete_eq Σs yb STBytesMut).
            iApply big_sepM_insert; [apply lookup_delete_eq|].
            iFrame "Hsc_del_inc". iExists (VLoc l). iSplitR; [iPureIntro; apply lookup_insert_eq|].
            iExists l, []. iFrame "Hl". iPureIntro; split; [done | apply scope_inc_lookup_self]. }
          iPoseProof (IH with "HΓ_in Heff_in Hsc_in") as "Hwp_body".
          iApply (wp_wand with "Hwp_body").
          iIntros (vb) "(_ & (Hsc_var & Hio & Hsusp & Hmut) & Hsc_out)". simpl.
          rewrite -(insert_delete_eq Σs yb STBytesMut).
          iDestruct (big_sepM_insert with "Hsc_out") as "[(%vl & %Hvl & %l' & %bs & %Heql & Hl & %Hne_l) Hsc_out_del]";
            [apply lookup_delete_eq|].
          rewrite lookup_insert_eq in Hvl. injection Hvl as <-. injection Heql as <-.
          iApply wp_lift_atomic_base_step_no_fork; [done|].
          iIntros (σ3 ns3 κ3 κs3 nt3) "(%m3 & Hh3 & Hio3 & Hsusp3 & Hsc3 & Hmut3 & %Hpres3)".
          iDestruct (ghost_map_lookup with "Hh3 Hl") as "%Hlk3".
          iDestruct (ghost_var_agree with "Hsc3 Hsc_var") as "%Hsc3_eq".
          iModIntro. iSplit.
          { iPureIntro. eexists [], (EVal (VLoc l)), _, [].
            eapply StepBuildBytesExit; [exact Hlk3 | rewrite Hsc3_eq; apply scope_inc_lookup_self]. }
          iIntros "!>" (e4 σ4 efs4 Hstep4) "_".
          revert Hsc3_eq; inversion Hstep4; subst; simplify_eq; intros Hsc3_eq.
          iMod (ghost_map_update (HOImm (IOBytes bs)) with "Hh3 Hl") as "[Hh3 Hl]".
          iMod (ghost_map_elem_persist with "Hl") as "#Hl".
          iMod (ghost_var_update_halves sc with "Hsc3 Hsc_var") as "[Hsc3 Hsc_var]".
          iModIntro. iSplitR; [done|].
          iSplitL "Hh3 Hio3 Hsusp3 Hsc3 Hmut3".
          { iExists m3. simpl. rewrite Hsc3_eq scope_dec_inc //. iFrame. iPureIntro.
            intros Hm0. eapply mut_preserved_update_builder; [apply Hpres3; exact Hm0 | exact Hlk3]. }
          simpl. iSplitR.
          { iExists l, bs. iFrame "Hl". done. }
          iSplitL "Hsc_var Hio Hsusp Hmut"; [iFrame|].
          iApply "Hsc_rest".
          iDestruct (scope_interp_binder_insert_back _ _ (BNamed yb) (VLoc l) with "Hsc_out_del") as "Hsc_back".
          iApply (scope_interp_change_sc _ _ (scope_inc l sc) sc with "Hsc_back").
          intros x0 st0 v0 l0 Hlk0 Hv0 Hloc0.
          destruct (decide (x0 = yb)) as [->|Hne0]; [rewrite lookup_delete_eq in Hlk0; discriminate|].
          rewrite lookup_delete_ne in Hlk0; [|done]. eapply Hdom; eauto.

    - (* T_BytesPush: zero / Mut needed! *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iDestruct (big_sepM_delete _ Σs x STBytesMut with "Hsc") as "[(%vx & %Hvx & %l & %bs & -> & Hl & %Hsc_ne) Hsc_del]";
        [exact Hlk|].
      rewrite Hvx.
      (* Reassemble Hsc for evaluating byte expression *)
      iAssert (scope_interp Σs vs sc) with "[Hl Hsc_del]" as "Hsc".
      { iApply (big_sepM_delete _ Σs x STBytesMut); [exact Hlk|].
        iFrame "Hsc_del". iExists (VLoc l). iSplitR; [done|]. iExists l, bs. iFrame; done. }
      iApply (wp_bind_eff (BytesPushRCtx (VLoc l)) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (vz io1 s1 m1) "(%z & ->) Heff1 Hsc Hback". simpl.
      iDestruct (big_sepM_delete _ Σs x STBytesMut with "Hsc") as "[(%vx' & %Hvx' & %l' & %bs' & %Heq & Hl & %Hsc_ne') Hsc_del]";
        [exact Hlk|].
      rewrite Hvx in Hvx'. injection Hvx' as <-. injection Heq as <-.
      iDestruct "Heff1" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut)".
      iApply (wp_bytes_push l bs' z sc with "Hl Hsc_var"); [exact Hsc_ne'|].
      iIntros "Hl Hsc_var".
      iSplitR; [done|].
      iSplitL "Hback Hsc_var Hio Hsusp Hmut".
      + iApply "Hback". iApply eff_pre_to_post. iFrame. done.
      + iApply (big_sepM_delete _ Σs x STBytesMut); [exact Hlk|].
        iFrame "Hsc_del". iExists (VLoc l). iSplitR; [done|]. iExists l, (bs' ++ [z]). iFrame; done.

    - (* T_WithSliceImm: Fat-Handle ByteSlice from immutable Bytes *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (WithSliceSrcCtx _ _ b _) with "Heff Hsc [HΓ]"); [by iApply IHs|].
      iIntros (vsrc io1 s1 m1) "(%base & %bs & -> & #Hbase) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (WithSliceOffCtx (VLoc base) _ b _) with "Heff1 Hsc [HΓ]"); [by iApply IHo|].
      iIntros (voff io2 s2 m2) "(%zoff & ->) Heff2 Hsc Hback2". simpl.
      iApply (wp_bind_eff (WithSliceLenCtx (VLoc base) (VInt zoff) b _) with "Heff2 Hsc [HΓ]"); [by iApply IHl|].
      iIntros (vlen io3 s3 m3) "(%zlen & ->) Heff3 Hsc Hback3". simpl.
      iDestruct (scope_interp_dom_valid with "Hsc") as "(%Hdom & Hsc)".
      iDestruct "Heff3" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut)".
      set (off := if decide (0 <= zoff)%Z then Nat.min (Z.to_nat zoff) (length bs) else 0%nat).
      set (len := if decide (0 <= zlen)%Z then Nat.min (Z.to_nat zlen) (length bs - off) else 0%nat).
      assert (Hbnd : (off + len <= length bs)%nat) by (unfold off, len; destruct (decide _), (decide _); lia).
      iApply wp_lift_base_step; [done|].
      iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio_s & Hsusp_s & Hsc_s & Hmut_s & %Hpres)".
      iDestruct (ghost_map_lookup with "Hh Hbase") as "%Hlk_base".
      iDestruct (ghost_var_agree with "Hsc_s Hsc_var") as "%Hsc_eq".
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hclose".
      iSplit.
      + iPureIntro. eexists [], _, _, []. eapply StepWithSliceImm; exact Hlk_base.
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hclose" as "_".
        revert Hsc_eq; inversion Hstep; subst; simplify_eq; intros Hsc_eq.
        iMod (ghost_var_update_halves (scope_inc base sc) with "Hsc_s Hsc_var") as "[Hsc_s Hsc_var]".
        iModIntro. simpl.
        iSplitL "Hh Hio_s Hsusp_s Hsc_s Hmut_s".
        { iExists mut_ops. rewrite Hsc_eq. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_same_heap, Hpres; exact Hm0. }
        clear Hsc_eq.
        iSplitL; [|done].
        fold off len.
        rewrite <- subst_map_binder_insert.
        iDestruct (scope_interp_split_binder _ _ b with "Hsc") as "[Hsc_del Hsc_rest]".
        iDestruct (scope_interp_binder_insert_irrel _ _ b (VFatHandle base off len) with "Hsc_del") as "Hsc_del_in".
        iDestruct (scope_interp_inc base with "Hsc_del_in") as "Hsc_del_inc".
        iPoseProof (env_interp_delete _ _ b with "HΓ") as "#HΓ_del".
        iPoseProof (env_interp_binder_insert_irrel _ _ b (VFatHandle base off len) with "HΓ_del") as "#HΓ_in".
        iAssert (eff_pre E (scope_inc base sc) io3 s3 m3) with "[Hsc_var Hio Hsusp Hmut]" as "Heff_in".
        { iFrame. iPureIntro. split; [apply sc_pos_inc; exact Hpos | intros Hm; exfalso; exact (Hnosusp Hm)]. }
        iAssert (scope_interp (binder_insert b STByteSlice Σs) (binder_insert b (VFatHandle base off len) vs) (scope_inc base sc))
          with "[Hsc_del_inc]" as "Hsc_in".
        { destruct b as [|yb]; simpl; [done|].
          rewrite -(insert_delete_eq Σs yb STByteSlice).
          iApply big_sepM_insert; [apply lookup_delete_eq|].
          iFrame "Hsc_del_inc". iExists (VFatHandle base off len).
          iSplitR; [iPureIntro; apply lookup_insert_eq|].
          iExists base, off, len, bs. iSplitR; [done|].
          iSplitR; [iPureIntro; apply scope_inc_lookup_self|].
          iSplitR; [done|]. iLeft; done. }
        iApply (wp_bind (fill [WithSliceEndCtx base])).
        iPoseProof (IHb with "HΓ_in Heff_in Hsc_in") as "Hwp_body".
        iApply (wp_wand with "Hwp_body").
        iIntros (vr) "(Hvr & (Hsc_var & Hio & Hsusp & Hmut) & Hsc_out)". simpl.
        iApply wp_lift_atomic_base_step_no_fork; [done|].
        iIntros (σ3 ns3 κ3 κs3 nt3) "(%m_end & Hh3 & Hio3 & Hsusp3 & Hsc3 & Hmut3 & %Hpres3)".
        iDestruct (ghost_var_agree with "Hsc3 Hsc_var") as "%Hsc3_eq".
        iModIntro. iSplit.
        { iPureIntro. eexists [], (EVal vr), _, [].
          eapply StepWithSliceExit. rewrite Hsc3_eq. apply scope_inc_lookup_self. }
        iIntros "!>" (e4 σ4 efs4 Hstep4) "_".
        revert Hsc3_eq; inversion Hstep4; subst; intros Hsc3_eq.
        iMod (ghost_var_update_halves sc with "Hsc3 Hsc_var") as "[Hsc3 Hsc_var]".
        iModIntro. iSplitR; [done|].
        iSplitL "Hh3 Hio3 Hsusp3 Hsc3 Hmut3".
        { iExists m_end. rewrite Hsc3_eq scope_dec_inc //. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_same_heap, Hpres3; exact Hm0. }
        simpl. iFrame "Hvr".
        iSplitL "Hback1 Hback2 Hback3 Hsc_var Hio Hsusp Hmut".
        { iApply "Hback1". iApply "Hback2". iApply "Hback3". iFrame. }
        iApply "Hsc_rest".
        destruct b as [|yb]; simpl.
        * iApply (scope_interp_change_sc _ _ (scope_inc base sc) sc with "Hsc_out"); exact Hdom.
        * rewrite -(insert_delete_eq Σs yb STByteSlice).
          iDestruct (big_sepM_insert with "Hsc_out") as "[_ Hsc_out_del]"; [apply lookup_delete_eq|].
          iDestruct (scope_interp_binder_insert_back _ _ (BNamed yb) (VFatHandle base off len) with "Hsc_out_del") as "Hsc_back".
          iApply (scope_interp_change_sc _ _ (scope_inc base sc) sc with "Hsc_back").
          intros x0 st0 v0 l0 Hlk0 Hv0 Hloc0.
          destruct (decide (x0 = yb)) as [->|Hne0]; [rewrite lookup_delete_eq in Hlk0; discriminate|].
          rewrite lookup_delete_ne in Hlk0; [|done]. eapply Hdom; eauto.

    - (* T_WithSliceBld: Law 2 fractional 1/2 borrowing of active scoped mut Bytes! *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iDestruct (big_sepM_delete _ Σs x_bld STBytesMut with "Hsc")
        as "[(%vx & %Hvx & %base & %bs0 & -> & Hbase0 & %Hsc_base0) Hsc_del0]"; [exact Hlk|].
      rewrite Hvx.
      iAssert (scope_interp Σs vs sc) with "[Hbase0 Hsc_del0]" as "Hsc".
      { iApply (big_sepM_delete _ Σs x_bld STBytesMut); [exact Hlk|].
        iFrame "Hsc_del0". iExists (VLoc base). iSplitR; [done|]. iExists base, bs0. iFrame; done. }
      iApply (wp_bind_eff (WithSliceOffCtx (VLoc base) _ b _) with "Heff Hsc [HΓ]"); [by iApply IHo|].
      iIntros (voff io1 s1 m1) "(%zoff & ->) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (WithSliceLenCtx (VLoc base) (VInt zoff) b _) with "Heff1 Hsc [HΓ]"); [by iApply IHl|].
      iIntros (vlen io2 s2 m2) "(%zlen & ->) Heff2 Hsc Hback2". simpl.
      iDestruct (scope_interp_dom_valid with "Hsc") as "(%Hdom & Hsc)".
      iDestruct (big_sepM_delete _ Σs x_bld STBytesMut with "Hsc")
        as "[(%vx' & %Hvx' & %base' & %bs & %Heq & Hbase_full & %Hsc_base) Hsc_wo_bld]"; [exact Hlk|].
      rewrite Hvx in Hvx'. injection Hvx' as <-. injection Heq as <-.
      iDestruct "Hbase_full" as "[Hbase_keep Hbase_lend]".
      iDestruct "Heff2" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut)".
      set (off := if decide (0 <= zoff)%Z then Nat.min (Z.to_nat zoff) (length bs) else 0%nat).
      set (len := if decide (0 <= zlen)%Z then Nat.min (Z.to_nat zlen) (length bs - off) else 0%nat).
      assert (Hbnd : (off + len <= length bs)%nat) by (unfold off, len; destruct (decide _), (decide _); lia).
      iApply wp_lift_base_step; [done|].
      iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio_s & Hsusp_s & Hsc_s & Hmut_s & %Hpres)".
      iDestruct (ghost_map_lookup with "Hh Hbase_keep") as "%Hlk_base".
      iDestruct (ghost_var_agree with "Hsc_s Hsc_var") as "%Hsc_eq".
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hclose".
      iSplit.
      + iPureIntro. eexists [], _, _, [].
        eapply StepWithSliceBld; [exact Hlk_base | rewrite Hsc_eq; exact Hsc_base].
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hclose" as "_".
        revert Hsc_eq; inversion Hstep; subst; simplify_eq; intros Hsc_eq.
        iMod (ghost_var_update_halves (scope_inc base sc) with "Hsc_s Hsc_var") as "[Hsc_s Hsc_var]".
        iModIntro. simpl.
        iSplitL "Hh Hio_s Hsusp_s Hsc_s Hmut_s".
        { iExists mut_ops. rewrite Hsc_eq. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_same_heap, Hpres; exact Hm0. }
        clear Hsc_eq.
        iSplitL; [|done].
        fold off len.
        rewrite <- subst_map_binder_insert.
        iDestruct (scope_interp_split_binder _ _ b with "Hsc_wo_bld") as "[Hsc_del Hsc_rest]".
        iDestruct (scope_interp_binder_insert_irrel _ _ b (VFatHandle base off len) with "Hsc_del") as "Hsc_del_in".
        iDestruct (scope_interp_inc base with "Hsc_del_in") as "Hsc_del_inc".
        iPoseProof (env_interp_delete _ _ b with "HΓ") as "#HΓ_del".
        iPoseProof (env_interp_binder_insert_irrel _ _ b (VFatHandle base off len) with "HΓ_del") as "#HΓ_in".
        iAssert (eff_pre E (scope_inc base sc) io2 s2 m2) with "[Hsc_var Hio Hsusp Hmut]" as "Heff_in".
        { iFrame. iPureIntro. split; [apply sc_pos_inc; exact Hpos | intros Hm; exfalso; exact (Hnosusp Hm)]. }
        iApply (wp_bind (fill [WithSliceEndCtx base])).
        destruct b as [|yb].
        * (* BAnon: keep both halves framed outside *)
          simpl in *.
          iPoseProof (IHb with "HΓ_in Heff_in Hsc_del_inc") as "Hwp_body".
          iApply (wp_wand with "Hwp_body").
          iIntros (vr) "(Hvr & (Hsc_var & Hio & Hsusp & Hmut) & Hsc_out)". simpl.
          iApply wp_lift_atomic_base_step_no_fork; [done|].
          iIntros (σ3 ns3 κ3 κs3 nt3) "(%m_end & Hh3 & Hio3 & Hsusp3 & Hsc3 & Hmut3 & %Hpres3)".
          iDestruct (ghost_var_agree with "Hsc3 Hsc_var") as "%Hsc3_eq".
          iModIntro. iSplit.
          { iPureIntro. eexists [], (EVal vr), _, [].
            eapply StepWithSliceExit. rewrite Hsc3_eq. apply scope_inc_lookup_self. }
          iIntros "!>" (e4 σ4 efs4 Hstep4) "_".
          revert Hsc3_eq; inversion Hstep4; subst; simplify_eq; intros Hsc3_eq.
          iMod (ghost_var_update_halves sc with "Hsc3 Hsc_var") as "[Hsc3 Hsc_var]".
          iModIntro. iSplitR; [done|].
          iSplitL "Hh3 Hio3 Hsusp3 Hsc3 Hmut3".
          { iExists m_end. rewrite Hsc3_eq scope_dec_inc //. iFrame. iPureIntro.
            intros Hm0. apply mut_preserved_same_heap, Hpres3; exact Hm0. }
          simpl. iFrame "Hvr".
          iSplitL "Hback1 Hback2 Hsc_var Hio Hsusp Hmut".
          { iApply "Hback1". iApply "Hback2". iFrame. }
          iCombine "Hbase_keep Hbase_lend" as "Hbase_full".
          iApply (big_sepM_delete _ Σs x_bld STBytesMut); [exact Hlk|].
          iSplitL "Hbase_full".
          { iExists (VLoc base). iSplitR; [done|]. iExists base, bs. iFrame; done. }
          iApply "Hsc_rest".
          iApply (scope_interp_change_sc _ _ (scope_inc base sc) sc with "Hsc_out").
          intros x0 st0 v0 l0 Hlk0 Hv0 Hloc0.
          destruct (decide (x0 = x_bld)) as [->|Hne0]; [rewrite lookup_delete_eq in Hlk0; discriminate|].
          rewrite lookup_delete_ne in Hlk0; [|done]. eapply Hdom; eauto.
        * (* BNamed yb: lend Hbase_lend into yb ↦ STByteSlice, recombine upon exit! *)
          simpl in *.
          iAssert (scope_interp (<[yb := STByteSlice]> (delete x_bld Σs)) (<[yb := VFatHandle base off len]> vs) (scope_inc base sc))
            with "[Hbase_lend Hsc_del_inc]" as "Hsc_in".
          { rewrite -(insert_delete_eq (delete x_bld Σs) yb STByteSlice).
            iApply big_sepM_insert; [apply lookup_delete_eq|].
            iFrame "Hsc_del_inc". iExists (VFatHandle base off len).
            iSplitR; [iPureIntro; apply lookup_insert_eq|].
            iExists base, off, len, bs. iSplitR; [done|].
            iSplitR; [iPureIntro; apply scope_inc_lookup_self|].
            iSplitR; [done|]. iRight; done. }
          iPoseProof (IHb with "HΓ_in Heff_in Hsc_in") as "Hwp_body".
          iApply (wp_wand with "Hwp_body").
          iIntros (vr) "(Hvr & (Hsc_var & Hio & Hsusp & Hmut) & Hsc_out)". simpl.
          rewrite -(insert_delete_eq (delete x_bld Σs) yb STByteSlice).
          iDestruct (big_sepM_insert with "Hsc_out")
            as "[(%vfh & %Hvfh & %base2 & %off2 & %len2 & %bs2 & %Heqfh & _ & _ & Hbase_disj) Hsc_out_del]";
            [apply lookup_delete_eq|].
          rewrite lookup_insert_eq in Hvfh. injection Hvfh as <-. injection Heqfh as <- <- <-.
          iDestruct "Hbase_disj" as "[Himm_abs | Hbase_back]".
          { (* Impossible: Hbase_keep proves HOByteBuilder, contradicting HOImm! *)
            iExFalso. iDestruct (ghost_map_elem_agree with "Hbase_keep Himm_abs") as "%Hcon". discriminate. }
          iDestruct (ghost_map_elem_agree with "Hbase_keep Hbase_back") as "%Hbs_eq".
          injection Hbs_eq as <-.
          iCombine "Hbase_keep Hbase_back" as "Hbase_full".
          iApply wp_lift_atomic_base_step_no_fork; [done|].
          iIntros (σ3 ns3 κ3 κs3 nt3) "(%m_end & Hh3 & Hio3 & Hsusp3 & Hsc3 & Hmut3 & %Hpres3)".
          iDestruct (ghost_var_agree with "Hsc3 Hsc_var") as "%Hsc3_eq".
          iModIntro. iSplit.
          { iPureIntro. eexists [], (EVal vr), _, [].
            eapply StepWithSliceExit. rewrite Hsc3_eq. apply scope_inc_lookup_self. }
          iIntros "!>" (e4 σ4 efs4 Hstep4) "_".
          revert Hsc3_eq; inversion Hstep4; subst; simplify_eq; intros Hsc3_eq.
          iMod (ghost_var_update_halves sc with "Hsc3 Hsc_var") as "[Hsc3 Hsc_var]".
          iModIntro. iSplitR; [done|].
          iSplitL "Hh3 Hio3 Hsusp3 Hsc3 Hmut3".
          { iExists m_end. rewrite Hsc3_eq scope_dec_inc //. iFrame. iPureIntro.
            intros Hm0. apply mut_preserved_same_heap, Hpres3; exact Hm0. }
          simpl. iFrame "Hvr".
          iSplitL "Hback1 Hback2 Hsc_var Hio Hsusp Hmut".
          { iApply "Hback1". iApply "Hback2". iFrame. }
          iApply (big_sepM_delete _ Σs x_bld STBytesMut); [exact Hlk|].
          iSplitL "Hbase_full".
          { iExists (VLoc base). iSplitR; [done|]. iExists base, bs. iFrame; done. }
          iApply "Hsc_rest".
          iDestruct (scope_interp_binder_insert_back _ _ (BNamed yb) (VFatHandle base off len) with "Hsc_out_del") as "Hsc_back".
          iApply (scope_interp_change_sc _ _ (scope_inc base sc) sc with "Hsc_back").
          intros x0 st0 v0 l0 Hlk0 Hv0 Hloc0.
          destruct (decide (x0 = yb)) as [->|Hne0]; [rewrite lookup_delete_eq in Hlk0; discriminate|].
          rewrite lookup_delete_ne in Hlk0; [|done].
          destruct (decide (x0 = x_bld)) as [->|Hne1]; [rewrite lookup_delete_eq in Hlk0; discriminate|].
          rewrite lookup_delete_ne in Hlk0; [|done]. eapply Hdom; eauto.

    - (* T_SliceRead *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iDestruct (big_sepM_delete _ Σs x STByteSlice with "Hsc")
        as "[(%vx & %Hvx & %base & %off & %len & %bs & -> & %Hsc_ne & %Hbnd & Hbase) Hsc_del]";
        [exact Hlk|].
      rewrite Hvx.
      iAssert (scope_interp Σs vs sc) with "[Hbase Hsc_del]" as "Hsc".
      { iApply (big_sepM_delete _ Σs x STByteSlice); [exact Hlk|].
        iFrame "Hsc_del". iExists (VFatHandle base off len). iSplitR; [done|].
        iExists base, off, len, bs. iFrame; done. }
      iApply (wp_bind_eff (SliceReadRCtx (VFatHandle base off len)) with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (vz io1 s1 m1) "(%z & ->) Heff1 Hsc Hback". simpl.
      iDestruct (big_sepM_delete _ Σs x STByteSlice with "Hsc")
        as "[(%vx' & %Hvx' & %base' & %off' & %len' & %bs' & %Heq & %Hsc_ne' & %Hbnd' & Hbase) Hsc_del]";
        [exact Hlk|].
      rewrite Hvx in Hvx'. injection Hvx' as <-. injection Heq as <- <- <-.
      iDestruct "Heff1" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut)".
      iApply (wp_slice_read base off len bs' z sc with "Hbase Hsc_var"); [exact Hsc_ne' | exact Hbnd' |].
      iIntros "Hbase Hsc_var" (vr) "Hvr".
      iFrame "Hvr".
      iSplitL "Hback Hsc_var Hio Hsusp Hmut".
      + iApply "Hback". iApply eff_pre_to_post. iFrame. done.
      + iApply (big_sepM_delete _ Σs x STByteSlice); [exact Hlk|].
        iFrame "Hsc_del". iExists (VFatHandle base off len). iSplitR; [done|].
        iExists base, off, len, bs'. iFrame; done.

    - (* T_ScopedCall2: Law 2 Exclusivity — ghost_map_elem_ne proves l1 ≠ l2! *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iDestruct (big_sepM_delete _ Σs a1 STBytesMut with "Hsc")
        as "[(%v1 & %Hv1 & %l1 & %bs1 & -> & Hl1 & %Hsc1) Hsc_d1]"; [exact Hlk1|].
      assert (Hlk2' : (delete a1 Σs) !! a2 = Some STBytesMut) by (rewrite lookup_delete_ne //).
      iDestruct (big_sepM_delete _ (delete a1 Σs) a2 STBytesMut with "Hsc_d1")
        as "[(%v2 & %Hv2 & %l2 & %bs2 & -> & Hl2 & %Hsc2) Hsc_d12]"; [exact Hlk2'|].
      rewrite Hv1 Hv2.
      iDestruct (ghost_map_elem_ne with "Hl1 Hl2") as "%Hl_ne".
      iDestruct "Heff" as "(Hsc_var & %Hpos & %Hms & Hio & Hsusp & Hmut)".
      iApply wp_lift_base_step; [done|].
      iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio_s & Hsusp_s & Hsc_s & Hmut_s & %Hpres)".
      iDestruct (ghost_var_agree with "Hsc_s Hsc_var") as "%Hsc_eq".
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hclose".
      iSplit.
      + iPureIntro. eexists [], _, σ1, [].
        eapply StepScopedCall2; [exact Hl_ne | rewrite Hsc_eq; exact Hsc1 | rewrite Hsc_eq; exact Hsc2].
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hclose" as "_".
        revert Hsc_eq; inversion Hstep; subst; intros Hsc_eq.
        clear Hsc_eq.
        iModIntro. simpl.
        iSplitL "Hh Hio_s Hsusp_s Hsc_s Hmut_s"; [iExists mut_ops; iFrame; done|].
        iSplitL; [|done].
        rewrite <- subst_map_binder_insert_2.
        assert (Hins_comm :
          binder_insert x1 (VLoc l1) (binder_insert x2 (VLoc l2) vs) =
          binder_insert x2 (VLoc l2) (binder_insert x1 (VLoc l1) vs)).
        { destruct x1 as [|y1], x2 as [|y2]; simpl; try reflexivity.
          rewrite insert_insert_ne; [reflexivity | congruence]. }
        rewrite Hins_comm.
        set (Σ_rem := delete a2 (delete a1 Σs)).
        set (vs_in := binder_insert x2 (VLoc l2) (binder_insert x1 (VLoc l1) vs)).
        iDestruct (scope_interp_split_binder Σ_rem vs x1 sc with "Hsc_d12") as "[Hsc_r1 Hrest1]".
        iDestruct (scope_interp_split_binder (binder_delete x1 Σ_rem) vs x2 sc with "Hsc_r1") as "[Hsc_r12 Hrest2]".
        iAssert (scope_interp (binder_delete x2 (binder_delete x1 Σ_rem)) vs_in sc)
          with "[Hsc_r12]" as "Hsc_rem_in".
        { iApply (big_sepM_impl with "Hsc_r12").
          iIntros "!>" (k st Hlk_k) "(%vk & %Hvk & Hres)".
          iExists vk. iFrame "Hres". iPureIntro. unfold vs_in.
          destruct x2 as [|y2], x1 as [|y1]; simpl in *; try exact Hvk.
          - destruct (decide (k = y1)) as [->|Hn1]; [rewrite lookup_delete_eq in Hlk_k; discriminate | rewrite lookup_insert_ne //].
          - destruct (decide (k = y2)) as [->|Hn2]; [rewrite lookup_delete_eq in Hlk_k; discriminate | rewrite lookup_insert_ne //].
          - destruct (decide (k = y2)) as [->|Hn2]; [rewrite lookup_delete_eq in Hlk_k; discriminate|].
            rewrite lookup_delete_ne in Hlk_k; [|done].
            destruct (decide (k = y1)) as [->|Hn1]; [rewrite lookup_delete_eq in Hlk_k; discriminate|].
            rewrite lookup_insert_ne // lookup_insert_ne //. }
        iPoseProof (env_interp_delete _ _ x1 with "HΓ") as "#HΓ1".
        iPoseProof (env_interp_delete _ _ x2 with "HΓ1") as "#HΓ12".
        iAssert (env_interp (binder_delete x2 (binder_delete x1 Γ)) vs_in) as "#HΓ_in".
        { iApply (big_sepM_impl with "HΓ12").
          iIntros "!>" (k τk Hlk_k) "(%vk & %Hvk & #Hval)".
          iExists vk. iFrame "Hval". iPureIntro. unfold vs_in.
          destruct x2 as [|y2], x1 as [|y1]; simpl in *; try exact Hvk.
          - destruct (decide (k = y1)) as [->|Hn1]; [rewrite lookup_delete_eq in Hlk_k; discriminate | rewrite lookup_insert_ne //].
          - destruct (decide (k = y2)) as [->|Hn2]; [rewrite lookup_delete_eq in Hlk_k; discriminate | rewrite lookup_insert_ne //].
          - destruct (decide (k = y2)) as [->|Hn2]; [rewrite lookup_delete_eq in Hlk_k; discriminate|].
            rewrite lookup_delete_ne in Hlk_k; [|done].
            destruct (decide (k = y1)) as [->|Hn1]; [rewrite lookup_delete_eq in Hlk_k; discriminate|].
            rewrite lookup_insert_ne // lookup_insert_ne //. }
        iAssert (eff_pre E sc io0 susp0 mut0) with "[Hsc_var Hio Hsusp Hmut]" as "Heff_in";
          [iFrame; done|].
        destruct x1 as [|y1], x2 as [|y2].
        * (* BAnon, BAnon: contradiction with x1 ≠ x2 *)
          exfalso; exact (Hx_ne eq_refl).
        * (* BAnon, BNamed y2 *)
          simpl in *.
          iAssert (scope_interp (<[y2 := STBytesMut]> Σ_rem) vs_in sc) with "[Hl2 Hsc_rem_in]" as "Hsc_in".
          { rewrite -(insert_delete_eq Σ_rem y2 STBytesMut).
            iApply big_sepM_insert; [apply lookup_delete_eq|].
            iFrame "Hsc_rem_in". iExists (VLoc l2). iSplitR; [iPureIntro; apply lookup_insert_eq|].
            iExists l2, bs2. iFrame; done. }
          iApply (wp_wand with "[Heff_in Hsc_in]"); [by iApply (IHb with "HΓ_in Heff_in Hsc_in")|].
          iIntros (vr) "(Hvr & Hpost & Hsc_out)".
          rewrite -(insert_delete_eq Σ_rem y2 STBytesMut).
          iDestruct (big_sepM_insert with "Hsc_out") as "[(%v2' & %Hv2' & %l2' & %bs2' & %Heq2 & Hl2 & %Hsc2') Hrem_out]";
            [apply lookup_delete_eq|].
          unfold vs_in in Hv2'. rewrite lookup_insert_eq in Hv2'. injection Hv2' as <-. injection Heq2 as <-.
          iFrame "Hvr Hpost".
          iApply (big_sepM_delete _ Σs a1 STBytesMut); [exact Hlk1|].
          iSplitL "Hl1"; [iExists (VLoc l1); iSplitR; [done|]; iExists l1, bs1; iFrame; done|].
          iApply (big_sepM_delete _ (delete a1 Σs) a2 STBytesMut); [exact Hlk2'|].
          iSplitL "Hl2"; [iExists (VLoc l2); iSplitR; [done|]; iExists l2, bs2'; iFrame; done|].
          iApply "Hrest1". iApply "Hrest2".
          iApply (big_sepM_impl with "Hrem_out").
          iIntros "!>" (k st Hlk_k) "(%vk & %Hvk & Hres)".
          iExists vk. iFrame "Hres". iPureIntro. unfold vs_in in Hvk.
          destruct (decide (k = y2)) as [->|Hn2]; [rewrite lookup_delete_eq in Hlk_k; discriminate | rewrite lookup_insert_ne in Hvk; done].
        * (* BNamed y1, BAnon *)
          simpl in *.
          iAssert (scope_interp (<[y1 := STBytesMut]> Σ_rem) vs_in sc) with "[Hl1 Hsc_rem_in]" as "Hsc_in".
          { rewrite -(insert_delete_eq Σ_rem y1 STBytesMut).
            iApply big_sepM_insert; [apply lookup_delete_eq|].
            iFrame "Hsc_rem_in". iExists (VLoc l1). iSplitR; [iPureIntro; apply lookup_insert_eq|].
            iExists l1, bs1. iFrame; done. }
          iApply (wp_wand with "[Heff_in Hsc_in]"); [by iApply (IHb with "HΓ_in Heff_in Hsc_in")|].
          iIntros (vr) "(Hvr & Hpost & Hsc_out)".
          rewrite -(insert_delete_eq Σ_rem y1 STBytesMut).
          iDestruct (big_sepM_insert with "Hsc_out") as "[(%v1' & %Hv1' & %l1' & %bs1' & %Heq1 & Hl1 & %Hsc1') Hrem_out]";
            [apply lookup_delete_eq|].
          unfold vs_in in Hv1'. rewrite lookup_insert_eq in Hv1'. injection Hv1' as <-. injection Heq1 as <-.
          iFrame "Hvr Hpost".
          iApply (big_sepM_delete _ Σs a1 STBytesMut); [exact Hlk1|].
          iSplitL "Hl1"; [iExists (VLoc l1); iSplitR; [done|]; iExists l1, bs1'; iFrame; done|].
          iApply (big_sepM_delete _ (delete a1 Σs) a2 STBytesMut); [exact Hlk2'|].
          iSplitL "Hl2"; [iExists (VLoc l2); iSplitR; [done|]; iExists l2, bs2; iFrame; done|].
          iApply "Hrest1". iApply "Hrest2".
          iApply (big_sepM_impl with "Hrem_out").
          iIntros "!>" (k st Hlk_k) "(%vk & %Hvk & Hres)".
          iExists vk. iFrame "Hres". iPureIntro. unfold vs_in in Hvk.
          destruct (decide (k = y1)) as [->|Hn1]; [rewrite lookup_delete_eq in Hlk_k; discriminate | rewrite lookup_insert_ne in Hvk; done].
        * (* BNamed y1, BNamed y2 with y1 ≠ y2 *)
          assert (Hy_ne : y1 ≠ y2) by congruence.
          simpl in *.
          assert (Hmap_eq : <[y2 := STBytesMut]> (<[y1 := STBytesMut]> Σ_rem) =
                            <[y2 := STBytesMut]> (<[y1 := STBytesMut]> (delete y2 (delete y1 Σ_rem)))).
          { rewrite -(insert_delete_eq Σ_rem y1 STBytesMut).
            rewrite insert_insert_ne; [|symmetry; exact Hy_ne].
            rewrite -(insert_delete_eq (delete y1 Σ_rem) y2 STBytesMut).
            rewrite insert_insert_ne; [reflexivity | exact Hy_ne]. }
          iAssert (scope_interp (<[y2 := STBytesMut]> (<[y1 := STBytesMut]> Σ_rem)) vs_in sc)
            with "[Hl1 Hl2 Hsc_rem_in]" as "Hsc_in".
          { rewrite Hmap_eq.
            iApply big_sepM_insert; [rewrite lookup_insert_ne; [apply lookup_delete_eq | done]|].
            iSplitL "Hl2".
            { iExists (VLoc l2). iSplitR; [iPureIntro; unfold vs_in; apply lookup_insert_eq|].
              iExists l2, bs2. iFrame; done. }
            iApply big_sepM_insert; [rewrite lookup_delete_ne; [apply lookup_delete_eq | done]|].
            iSplitL "Hl1".
            { iExists (VLoc l1). iSplitR; [iPureIntro; unfold vs_in; rewrite lookup_insert_ne; [apply lookup_insert_eq | done]|].
              iExists l1, bs1. iFrame; done. }
            done. }
          iApply (wp_wand with "[Heff_in Hsc_in]"); [by iApply (IHb with "HΓ_in Heff_in Hsc_in")|].
          iIntros (vr) "(Hvr & Hpost & Hsc_out)".
          rewrite Hmap_eq.
          iDestruct (big_sepM_insert with "Hsc_out") as "[(%v2' & %Hv2' & %l2' & %bs2' & %Heq2 & Hl2 & %Hsc2') Hsc_out1]";
            [rewrite lookup_insert_ne; [apply lookup_delete_eq | done]|].
          iDestruct (big_sepM_insert with "Hsc_out1") as "[(%v1' & %Hv1' & %l1' & %bs1' & %Heq1 & Hl1 & %Hsc1') Hrem_out]";
            [rewrite lookup_delete_ne; [apply lookup_delete_eq | done]|].
          unfold vs_in in Hv2', Hv1'.
          rewrite lookup_insert_eq in Hv2'. injection Hv2' as <-. injection Heq2 as <-.
          rewrite lookup_insert_ne in Hv1'; [|done].
          rewrite lookup_insert_eq in Hv1'. injection Hv1' as <-. injection Heq1 as <-.
          iFrame "Hvr Hpost".
          iApply (big_sepM_delete _ Σs a1 STBytesMut); [exact Hlk1|].
          iSplitL "Hl1"; [iExists (VLoc l1); iSplitR; [done|]; iExists l1, bs1'; iFrame; done|].
          iApply (big_sepM_delete _ (delete a1 Σs) a2 STBytesMut); [exact Hlk2'|].
          iSplitL "Hl2"; [iExists (VLoc l2); iSplitR; [done|]; iExists l2, bs2'; iFrame; done|].
          iApply "Hrest1". iApply "Hrest2".
          iApply (big_sepM_impl with "Hrem_out").
          iIntros "!>" (k st Hlk_k) "(%vk & %Hvk & Hres)".
          iExists vk. iFrame "Hres". iPureIntro. unfold vs_in in Hvk.
          destruct (decide (k = y2)) as [->|Hn2]; [rewrite lookup_delete_eq in Hlk_k; discriminate|].
          rewrite lookup_delete_ne in Hlk_k; [|done].
          destruct (decide (k = y1)) as [->|Hn1]; [rewrite lookup_delete_eq in Hlk_k; discriminate|].
          rewrite lookup_insert_ne in Hvk; [|done].
          rewrite lookup_insert_ne in Hvk; done.

    - (* T_AllocSync: Synchronous allocation preserves ALL live scoped handles & fat handles *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff AllocSyncCtx with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "#Hv Heff1 Hsc Hback". simpl.
      iApply wp_lift_atomic_base_step_no_fork; [done|].
      iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc_s & Hmut & %Hpres)".
      iModIntro. iSplit.
      + iPureIntro.
        set (l := fresh (dom σ1.(st_heap))).
        assert (Hnone : σ1.(st_heap) !! l = None) by (apply not_elem_of_dom, is_fresh).
        eexists [], (EVal v), _, []. apply StepAllocSync; exact Hnone.
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        inversion Hstep; subst e2 σ2 efs; simplify_eq.
        iMod (ghost_map_insert l (HOImm (IOBytes [])) with "Hh") as "[Hh _]"; [done|].
        iModIntro. iSplitR; [done|].
        iSplitL "Hh Hio Hsusp Hsc_s Hmut".
        * iExists mut_ops. iFrame. iPureIntro.
          intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
        * simpl. iFrame "Hv Hsc". iApply "Hback". by iApply eff_pre_to_post.

    - (* T_Io *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff IoCtx with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (vz io1 s1 m1) "(%z & ->) Heff1 Hsc Hback". simpl.
      iDestruct "Heff1" as "(Hsc_var & %Hpos & %Hms & Hio1 & Hsusp1 & Hmut1)".
      iApply (wp_io z io1 with "Hio1").
      iIntros "Hio2". iFrame "Hsc". iSplitR; [done|].
      iApply "Hback". unfold eff_post. rewrite Hio.
      iFrame "Hsc_var".
      iSplitL "Hio2"; [iExists (io1 ++ [z]); done|].
      iSplitL "Hsusp1"; [destruct (er_async E || er_poly E)%bool; [iExists s1|]; done|].
      destruct (er_mut E); [iExists m1|]; done.

    - (* T_Await: Law 3 — er_async E = true implies sc = ∅! *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff AwaitCtx with "Heff Hsc [HΓ]"); [by iApply IH|].
      iIntros (v io1 s1 m1) "#Hv Heff1 Hsc Hback". simpl.
      iDestruct "Heff1" as "(Hsc_var & %Hpos & %Hms & Hio1 & Hsusp1 & Hmut1)".
      assert (Hsc_emp : sc = ∅) by (apply Hms; left; exact Hasync).
      subst sc.
      iApply (wp_await v s1 with "Hsc_var Hsusp1").
      iIntros "Hsc_var Hsusp2".
      iFrame "Hv Hsc". iApply "Hback".
      unfold eff_post. rewrite Hasync. simpl.
      iFrame "Hsc_var".
      iSplitL "Hio1"; [destruct (er_io E); [iExists io1|]; done|].
      iSplitL "Hsusp2"; [iExists (S s1); done|].
      destruct (er_mut E); [iExists m1|]; done.

    - (* T_Dict2 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (Dict2LCtx m1 m2 _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (v1 io1 s1 m1') "#Hv1 Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (Dict2RCtx m1 v1 m2) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (v2 io2 s2 m2') "#Hv2 Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepDict2 | intros ? ? ? ? ? Hs; inversion Hs; auto |].
      iNext. iApply wp_value. iFrame "Hsc".
      iSplitR "Heff2 Hback1 Hback2".
      + iExists v1, v2. iFrame "Hv1 Hv2". done.
      + iApply "Hback1". iApply "Hback2". by iApply eff_pre_to_post.

    - (* T_Dispatch1 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (DispatchLCtx m1 _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vd io1 s1 m1') "(%v1 & %v2 & -> & [_ #Hv1] & #Hv2) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (DispatchRCtx (VDict m1 v1 m2 v2) m1) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (va io2 s2 m2') "#Hva Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepDispatch1 | intros ? ? ? ? ? Hs; inversion Hs; simplify_eq; try contradiction; auto |].
      iNext.
      iDestruct (eff_pre_sub ef1 E with "Heff2") as "Heff_f"; [exact Hsub|].
      iPoseProof ("Hv1" with "Hva Heff_f") as "Hwp_m".
      iApply (wp_wand with "Hwp_m").
      iIntros (vr) "(Hvr & Hpost_f)".
      iFrame "Hvr Hsc". iApply "Hback1". iApply "Hback2".
      by iApply eff_post_sub.

    - (* T_Dispatch2 *)
      iIntros (vs) "#HΓ". iIntros (sc io0 susp0 mut0) "Heff Hsc". simpl.
      iApply (wp_bind_eff (DispatchLCtx m2 _) with "Heff Hsc [HΓ]"); [by iApply IH1|].
      iIntros (vd io1 s1 m1') "(%v1 & %v2 & -> & #Hv1 & [_ #Hv2]) Heff1 Hsc Hback1". simpl.
      iApply (wp_bind_eff (DispatchRCtx (VDict m1 v1 m2 v2) m2) with "Heff1 Hsc [HΓ]"); [by iApply IH2|].
      iIntros (va io2 s2 m2') "#Hva Heff2 Hsc Hback2". simpl.
      iApply wp_pure_step; [done | intros σ; apply StepDispatch2; exact Hne | intros ? ? ? ? ? Hs; inversion Hs; simplify_eq; try contradiction; auto |].
      iNext.
      iDestruct (eff_pre_sub ef2 E with "Heff2") as "Heff_f"; [exact Hsub|].
      iPoseProof ("Hv2" with "Hva Heff_f") as "Hwp_m".
      iApply (wp_wand with "Hwp_m").
      iIntros (vr) "(Hvr & Hpost_f)".
      iFrame "Hvr Hsc". iApply "Hback1". iApply "Hback2".
      by iApply eff_post_sub.
  Qed.

End Fundamental.
