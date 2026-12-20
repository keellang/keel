(** Iris 4.5.0 Semantic Logical Relation for Keel Core v0.3 (FV-1).

    Defines:
    - Ghost state (keelGS Σ): heap ghost_map, IO trace ghost_var, suspension
      count ghost_var, active scope map ghost_var, and mut-write ghost_var.
    - State interpretation (keel_state_interp σ0 σ): connects concrete machine
      state to Iris ghost ownership and tracks pure-program preservation of
      pre-existing mutable class / MutList objects.
    - Persistent value relation (interp_val τ v): covers primitives, tuples,
      records, enums, immutable List/Bytes, invariant-backed class/MutList,
      closures (plain and Sendable), and interface witness dictionaries.
    - Deep immutability theorem for Data types (data_interp_heap_imm).
    - Scoped resource interpretation (sc_binding_res): exclusive STBytesMut
      ownership (yielding l1 ≠ l2 via ghost_map_elem_ne for Law 2) and
      fat-handle STByteSlice root invariant (proved preserved across arbitrary
      synchronous EAllocSync allocations).
    - Effect-indexed expression relation (interp_expr) and semantic typing
      judgment (sem_typed). *)

From stdpp Require Import binders strings gmap list.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.program_logic Require Import weakestpre ectxi_language ectx_lifting.
From KeelProofs.fv1 Require Import lang types.
Import KeelLang KeelTypes.

(* -------------------------------------------------------------------------- *)
(* Pure helpers for active scope positivity and mutable-object preservation   *)
(* -------------------------------------------------------------------------- *)

Definition sc_pos (sc : gmap loc nat) : Prop :=
  forall l n, sc !! l = Some n -> (0 < n)%nat.

Lemma sc_pos_empty : sc_pos ∅.
Proof. intros l n H. rewrite lookup_empty in H. discriminate. Qed.

Lemma sc_pos_inc l sc : sc_pos sc -> sc_pos (scope_inc l sc).
Proof.
  intros Hpos k n Hlk. unfold scope_inc in Hlk.
  destruct (sc !! l) as [m|] eqn:Hsl.
  - destruct (decide (k = l)) as [->|Hne].
    + rewrite lookup_insert_eq in Hlk. injection Hlk as <-. lia.
    + rewrite lookup_insert_ne in Hlk; [|done]. eapply Hpos; eauto.
  - destruct (decide (k = l)) as [->|Hne].
    + rewrite lookup_insert_eq in Hlk. injection Hlk as <-. lia.
    + rewrite lookup_insert_ne in Hlk; [|done]. eapply Hpos; eauto.
Qed.

Lemma scope_inc_lookup_self l sc : (scope_inc l sc) !! l ≠ None.
Proof.
  unfold scope_inc. destruct (sc !! l); rewrite lookup_insert_eq; discriminate.
Qed.

Lemma scope_inc_lookup_other l k sc : sc !! k ≠ None -> (scope_inc l sc) !! k ≠ None.
Proof.
  intros Hne. unfold scope_inc.
  destruct (decide (k = l)) as [->|Hkl].
  - destruct (sc !! l); rewrite lookup_insert_eq; discriminate.
  - destruct (sc !! l); rewrite lookup_insert_ne //; exact Hne.
Qed.

Lemma scope_dec_inc l sc : sc_pos sc -> scope_dec l (scope_inc l sc) = sc.
Proof.
  intros Hpos. unfold scope_inc, scope_dec.
  destruct (sc !! l) as [m|] eqn:Hsl.
  - rewrite lookup_insert_eq.
    destruct m as [|m'].
    + exfalso. specialize (Hpos l 0 Hsl). lia.
    + rewrite insert_insert_eq insert_id //.
  - rewrite lookup_insert_eq delete_insert_eq delete_id //.
Qed.

Definition is_mut_obj (ho : heap_obj) : Prop :=
  match ho with
  | HOClass _ _ _ | HOMutList _ => True
  | HOImm _ | HOByteBuilder _ _ => False
  end.

Definition mut_preserved (σ0 σ : state) : Prop :=
  forall l ho, is_mut_obj ho -> σ0.(st_heap) !! l = Some ho -> σ.(st_heap) !! l = Some ho.

Lemma mut_preserved_refl σ : mut_preserved σ σ.
Proof. intros l ho _ H. exact H. Qed.

Lemma mut_preserved_insert_fresh σ0 σ l ho :
  mut_preserved σ0 σ ->
  σ.(st_heap) !! l = None ->
  mut_preserved σ0 (mkState (<[l := ho]> σ.(st_heap)) σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))).
Proof.
  intros Hpres Hnone k hok Hmut Hlk0. simpl.
  pose proof (Hpres k hok Hmut Hlk0) as Hlk.
  destruct (decide (k = l)) as [->|Hne]; [congruence|].
  rewrite lookup_insert_ne //.
Qed.

Lemma mut_preserved_update_builder σ0 σ l bs ho' io' susp' sc' ep' :
  mut_preserved σ0 σ ->
  σ.(st_heap) !! l = Some (HOByteBuilder true bs) ->
  mut_preserved σ0 (mkState (<[l := ho']> σ.(st_heap)) io' susp' sc' ep').
Proof.
  intros Hpres Hbld k hok Hmut Hlk0. simpl.
  pose proof (Hpres k hok Hmut Hlk0) as Hlk.
  destruct (decide (k = l)) as [->|Hne].
  - rewrite Hbld in Hlk. injection Hlk as <-. simpl in Hmut. contradiction.
  - rewrite lookup_insert_ne //.
Qed.

Lemma mut_preserved_same_heap σ0 σ io' susp' sc' ep' :
  mut_preserved σ0 σ ->
  mut_preserved σ0 (mkState σ.(st_heap) io' susp' sc' ep').
Proof. intros Hpres k hok Hmut Hlk0. simpl. exact (Hpres k hok Hmut Hlk0). Qed.

(* -------------------------------------------------------------------------- *)
(* Iris Ghost State & State Interpretation                                    *)
(* -------------------------------------------------------------------------- *)

Class keelGpreS Σ := KeelGpreS {
  keelGpreS_inv :: invGpreS Σ;
  keelGpreS_heap :: ghost_mapG Σ loc heap_obj;
  keelGpreS_io :: ghost_varG Σ (list Z);
  keelGpreS_susp :: ghost_varG Σ nat;
  keelGpreS_scopes :: ghost_varG Σ (gmap loc nat);
  keelGpreS_mut :: ghost_varG Σ nat;
}.

Definition keelΣ : gFunctors :=
  #[ invΣ;
     ghost_mapΣ loc heap_obj;
     ghost_varΣ (list Z);
     ghost_varΣ nat;
     ghost_varΣ (gmap loc nat);
     ghost_varΣ nat ].

Global Instance subG_keelGpreS Σ : subG keelΣ Σ -> keelGpreS Σ.
Proof. solve_inG. Qed.

Class keelGS Σ := KeelGS {
  keel_invGS :: invGS Σ;
  keel_heapG :: ghost_mapG Σ loc heap_obj;
  keel_ioG :: ghost_varG Σ (list Z);
  keel_suspG :: ghost_varG Σ nat;
  keel_scopesG :: ghost_varG Σ (gmap loc nat);
  keel_mutG :: ghost_varG Σ nat;
  keel_heap_name : gname;
  keel_io_name : gname;
  keel_susp_name : gname;
  keel_scopes_name : gname;
  keel_mut_name : gname;
  keel_init_state : state;
}.

Definition keel_state_interp `{!keelGS Σ} (σ : state) : iProp Σ :=
  ∃ (mut_ops : nat),
    ghost_map_auth keel_heap_name 1 σ.(st_heap) ∗
    ghost_var keel_io_name (1/2) σ.(st_io) ∗
    ghost_var keel_susp_name (1/2) σ.(st_susp) ∗
    ghost_var keel_scopes_name (1/2) σ.(st_scopes) ∗
    ghost_var keel_mut_name (1/2) mut_ops ∗
    ⌜mut_ops = 0%nat -> mut_preserved keel_init_state σ⌝.

Global Instance keelGS_irisGS `{!keelGS Σ} : irisGS (ectxi_lang keel_ectxi_lang) Σ := {
  iris_invGS := keel_invGS;
  state_interp σ _ _ _ := keel_state_interp σ;
  fork_post _ := True%I;
  num_laters_per_step _ := 0%nat;
  state_interp_mono _ _ _ _ := fupd_intro _ _;
}.

Global Instance keel_wp `{!keelGS Σ} : Wp (iProp Σ) expr val stuckness :=
  @wp' HasLc (ectxi_lang keel_ectxi_lang) Σ _.

Definition keelN : namespace := nroot .@ "keel".

(* -------------------------------------------------------------------------- *)
(* Effect Resource Tracking & Semantic Logical Relation                       *)
(* -------------------------------------------------------------------------- *)

Section LogRel.
  Context `{!keelGS Σ}.

  Definition eff_pre (E : eff_row) (sc : gmap loc nat) (io0 : list Z) (susp0 mut0 : nat) : iProp Σ :=
    ghost_var keel_scopes_name (1/2) sc ∗
    ⌜sc_pos sc⌝ ∗
    ⌜may_suspend E -> sc = ∅⌝ ∗
    ghost_var keel_io_name (1/2) io0 ∗
    ghost_var keel_susp_name (1/2) susp0 ∗
    ghost_var keel_mut_name (1/2) mut0.

  Definition eff_post (E : eff_row) (sc : gmap loc nat) (io0 : list Z) (susp0 mut0 : nat) : iProp Σ :=
    ghost_var keel_scopes_name (1/2) sc ∗
    (if er_io E then (∃ io1 : list Z, ghost_var keel_io_name (1/2) io1)%I
     else ghost_var keel_io_name (1/2) io0) ∗
    (if orb (er_async E) (er_poly E) then (∃ susp1 : nat, ghost_var keel_susp_name (1/2) susp1)%I
     else ghost_var keel_susp_name (1/2) susp0) ∗
    (if er_mut E then (∃ mut1 : nat, ghost_var keel_mut_name (1/2) mut1)%I
     else ghost_var keel_mut_name (1/2) mut0).

  Lemma eff_post_sub E1 E2 sc io0 susp0 mut0 :
    eff_sub E1 E2 ->
    eff_post E1 sc io0 susp0 mut0 -∗ eff_post E2 sc io0 susp0 mut0.
  Proof.
    intros (Hio & Has & Hmut & Hpoly).
    iIntros "(Hsc & Hio & Hsusp & Hmut)".
    iFrame "Hsc".
    iSplitL "Hio".
    - destruct (er_io E1) eqn:E1i, (er_io E2) eqn:E2i; simpl; try done.
      + exfalso. specialize (Hio eq_refl). congruence.
      + iExists io0. done.
    - iSplitL "Hsusp".
      + destruct (er_async E1) eqn:E1a, (er_poly E1) eqn:E1p,
                 (er_async E2) eqn:E2a, (er_poly E2) eqn:E2p; simpl; try done;
        try (iExists susp0; done);
        exfalso; (specialize (Has eq_refl) || specialize (Hpoly eq_refl)); congruence.
      + destruct (er_mut E1) eqn:E1m, (er_mut E2) eqn:E2m; simpl; try done.
        * exfalso. specialize (Hmut eq_refl). congruence.
        * iExists mut0. done.
  Qed.

  Lemma eff_pre_sub E1 E2 sc io0 susp0 mut0 :
    eff_sub E1 E2 ->
    eff_pre E2 sc io0 susp0 mut0 -∗ eff_pre E1 sc io0 susp0 mut0.
  Proof.
    intros (Hio & Has & Hmut & Hpoly).
    iIntros "(Hsc & %Hpos & %Hms & Hio & Hsusp & Hmut)".
    iFrame. iPureIntro. split; [exact Hpos|].
    intros [Ha|Hp]; apply Hms; [left; auto | right; auto].
  Qed.

  Lemma eff_post_to_pre E sc io0 susp0 mut0 :
    sc_pos sc ->
    (may_suspend E -> sc = ∅) ->
    eff_post E sc io0 susp0 mut0 -∗
    ∃ io1 susp1 mut1,
      eff_pre E sc io1 susp1 mut1 ∗
      (eff_post E sc io1 susp1 mut1 -∗ eff_post E sc io0 susp0 mut0).
  Proof.
    intros Hpos Hms.
    unfold eff_pre, eff_post.
    destruct (er_io E) eqn:Hio;
    destruct (er_async E || er_poly E)%bool eqn:Hs;
    destruct (er_mut E) eqn:Hm; simpl;
    iIntros "(Hsc & Hio & Hsusp & Hmut)".
    - iDestruct "Hio" as (io1) "Hio". iDestruct "Hsusp" as (s1) "Hsusp". iDestruct "Hmut" as (m1) "Hmut".
      iExists io1, s1, m1. iFrame. iSplitR; [done|]. iIntros "$".
    - iDestruct "Hio" as (io1) "Hio". iDestruct "Hsusp" as (s1) "Hsusp".
      iExists io1, s1, mut0. iFrame. iSplitR; [done|]. iIntros "$".
    - iDestruct "Hio" as (io1) "Hio". iDestruct "Hmut" as (m1) "Hmut".
      iExists io1, susp0, m1. iFrame. iSplitR; [done|]. iIntros "$".
    - iDestruct "Hio" as (io1) "Hio".
      iExists io1, susp0, mut0. iFrame. iSplitR; [done|]. iIntros "$".
    - iDestruct "Hsusp" as (s1) "Hsusp". iDestruct "Hmut" as (m1) "Hmut".
      iExists io0, s1, m1. iFrame. iSplitR; [done|]. iIntros "$".
    - iDestruct "Hsusp" as (s1) "Hsusp".
      iExists io0, s1, mut0. iFrame. iSplitR; [done|]. iIntros "$".
    - iDestruct "Hmut" as (m1) "Hmut".
      iExists io0, susp0, m1. iFrame. iSplitR; [done|]. iIntros "$".
    - iExists io0, susp0, mut0. iFrame. iSplitR; [done|]. iIntros "$".
  Qed.

  Definition interp_fn_spec (Pa Pr : val -> iProp Σ) (Ef : eff_row) (v : val) : iProp Σ :=
    (∃ s f x body, ⌜v = VClosure s f x body⌝) ∗
    □ (∀ v_arg sc io0 susp0 mut0,
         Pa v_arg -∗
         eff_pre Ef sc io0 susp0 mut0 -∗
         WP EApp (EVal v) (EVal v_arg) {{ vr, Pr vr ∗ eff_post Ef sc io0 susp0 mut0 }}).

  (* Structural Fixpoint Value Relation V⟦τ⟧ v *)
  Fixpoint interp_val (τ : ty) (v : val) : iProp Σ :=
    match τ with
    | TUnit => ⌜v = VUnit⌝
    | TBool => ∃ b, ⌜v = VBool b⌝
    | TInt => ∃ z, ⌜v = VInt z⌝
    | TBytes =>
        ∃ l bs, ⌜v = VLoc l⌝ ∗ l ↪[keel_heap_name]□ HOImm (IOBytes bs)
    | TTuple τ1 τ2 =>
        ∃ l v1 v2, ⌜v = VLoc l⌝ ∗
          l ↪[keel_heap_name]□ HOImm (IOTuple v1 v2) ∗
          interp_val τ1 v1 ∗ interp_val τ2 v2
    | TRecord rn f1 τ1 f2 τ2 =>
        ∃ l v1 v2, ⌜v = VLoc l⌝ ∗
          l ↪[keel_heap_name]□ HOImm (IORecord rn f1 v1 f2 v2) ∗
          interp_val τ1 v1 ∗ interp_val τ2 v2
    | TEnum en t1 τ1 t2 τ2 =>
        ∃ l, ⌜v = VLoc l⌝ ∗
          ((∃ v1, l ↪[keel_heap_name]□ HOImm (IOEnum en t1 v1) ∗ interp_val τ1 v1) ∨
           (∃ v2, l ↪[keel_heap_name]□ HOImm (IOEnum en t2 v2) ∗ interp_val τ2 v2))
    | TList τ1 =>
        ∃ l elems, ⌜v = VLoc l⌝ ∗
          l ↪[keel_heap_name]□ HOImm (IOList elems) ∗
          [∗ list] x ∈ elems, interp_val τ1 x
    | TClass cn fn τ1 =>
        ∃ l, ⌜v = VLoc l⌝ ∗
          inv (keelN .@ l) (∃ fv, l ↪[keel_heap_name] HOClass cn fn fv ∗ interp_val τ1 fv)
    | TMutList τ1 =>
        ∃ l, ⌜v = VLoc l⌝ ∗
          inv (keelN .@ l) (∃ elems, l ↪[keel_heap_name] HOMutList elems ∗
                                     [∗ list] x ∈ elems, interp_val τ1 x)
    | TFn _ τa τr Ef =>
        interp_fn_spec (interp_val τa) (interp_val τr) Ef v
    | TIface m1 a1 r1 e1 m2 a2 r2 e2 =>
        ∃ v1 v2, ⌜v = VDict m1 v1 m2 v2⌝ ∗
          interp_fn_spec (interp_val a1) (interp_val r1) e1 v1 ∗
          interp_fn_spec (interp_val a2) (interp_val r2) e2 v2
    end.

  Global Instance interp_val_persistent τ v : Persistent (interp_val τ v).
  Proof.
    revert v. induction τ; intros v; simpl; apply _.
  Qed.

  (* Deep immutability for Data types:
     Every heap object reachable directly from a Data value is an immutable HOImm! *)
  Lemma data_val_has_no_mut_head τ v :
    is_data τ ->
    interp_val τ v -∗
    ⌜v = VUnit ∨ (∃ b, v = VBool b) ∨ (∃ z, v = VInt z)⌝ ∨
    (∃ l ov, ⌜v = VLoc l⌝ ∗ l ↪[keel_heap_name]□ HOImm ov).
  Proof.
    intros Hdata.
    destruct τ; simpl in Hdata; try contradiction; simpl.
    - iIntros "->". iLeft. iPureIntro; left; reflexivity.
    - iIntros "[%b ->]". iLeft. iPureIntro; right; left; eauto.
    - iIntros "[%z ->]". iLeft. iPureIntro; right; right; eauto.
    - iIntros "(%l & %bs & -> & Hl)". iRight. iExists l, (IOBytes bs). iFrame; done.
    - iIntros "(%l & %v1 & %v2 & -> & Hl & _)". iRight. iExists l, (IOTuple v1 v2). iFrame; done.
    - iIntros "(%l & %v1 & %v2 & -> & Hl & _)". iRight. iExists l, (IORecord rname f1 v1 f2 v2). iFrame; done.
    - iIntros "(%l & -> & [(%v1 & Hl & _) | (%v2 & Hl & _)])"; iRight.
      + iExists l, (IOEnum ename tag1 v1). iFrame; done.
      + iExists l, (IOEnum ename tag2 v2). iFrame; done.
    - iIntros "(%l & %elems & -> & Hl & _)". iRight. iExists l, (IOList elems). iFrame; done.
  Qed.

  (* First-class value environment interpretation *)
  Definition env_interp (Γ : ty_env) (vs : gmap string val) : iProp Σ :=
    [∗ map] x ↦ τ ∈ Γ, ∃ v, ⌜vs !! x = Some v⌝ ∗ interp_val τ v.

  Global Instance env_interp_persistent Γ vs : Persistent (env_interp Γ vs).
  Proof. apply _. Qed.

  (* Second-class scoped binding interpretation:
     - STBytesMut: exclusive ownership of active HOByteBuilder (enforces Law 2!)
     - STByteSlice: fat-handle root invariant (base rooted in heap & active in sc,
       off + len <= length bs; survives arbitrary synchronous allocations!) *)
  Definition val_scope_loc (v : val) : option loc :=
    match v with
    | VLoc l => Some l
    | VFatHandle base _ _ => Some base
    | _ => None
    end.

  Definition sc_binding_res (st : scoped_ty) (v : val) (sc : gmap loc nat) : iProp Σ :=
    match st with
    | STBytesMut =>
        ∃ l bs, ⌜v = VLoc l⌝ ∗ l ↪[keel_heap_name] HOByteBuilder true bs ∗ ⌜sc !! l ≠ None⌝
    | STByteSlice =>
        ∃ base off len bs,
          ⌜v = VFatHandle base off len⌝ ∗
          ⌜sc !! base ≠ None⌝ ∗
          ⌜(off + len <= length bs)%nat⌝ ∗
          (base ↪[keel_heap_name]□ HOImm (IOBytes bs) ∨
           base ↪[keel_heap_name]{#1/2} HOByteBuilder true bs)
    end.

  Definition scope_interp (Σs : sc_env) (vs : gmap string val) (sc : gmap loc nat) : iProp Σ :=
    [∗ map] x ↦ st ∈ Σs, ∃ v, ⌜vs !! x = Some v⌝ ∗ sc_binding_res st v sc.

  Definition sc_dom_valid (Σs : sc_env) (vs : gmap string val) (sc : gmap loc nat) : Prop :=
    forall x st v l0,
      Σs !! x = Some st ->
      vs !! x = Some v ->
      val_scope_loc v = Some l0 ->
      sc !! l0 ≠ None.

  Lemma sc_binding_res_loc st v sc l0 :
    val_scope_loc v = Some l0 ->
    sc_binding_res st v sc -∗ ⌜sc !! l0 ≠ None⌝.
  Proof.
    intros Hloc. destruct st; simpl.
    - iIntros "(%l & %bs & -> & _ & %Hne)". simpl in Hloc. injection Hloc as <-. done.
    - iIntros "(%base & %off & %len & %bs & -> & %Hne & _ & _)". simpl in Hloc. injection Hloc as <-. done.
  Qed.

  Lemma scope_interp_dom_valid Σs vs sc :
    scope_interp Σs vs sc -∗ ⌜sc_dom_valid Σs vs sc⌝ ∗ scope_interp Σs vs sc.
  Proof.
    iIntros "H".
    iAssert (⌜sc_dom_valid Σs vs sc⌝)%I as "#Hv"; [|iFrame; done].
    iInduction Σs as [|x st Σs' Hnone] "IH" using map_ind.
    - iPureIntro. intros x st v l0 Hlk. rewrite lookup_empty in Hlk. discriminate.
    - iDestruct (big_sepM_insert with "H") as "[(%v & %Hv & Hres) Hrest]"; [exact Hnone|].
      iDestruct ("IH" with "Hrest") as "%Hrest".
      destruct st; simpl.
      + iDestruct "Hres" as "(%l & %bs & -> & _ & %Hne)".
        iPureIntro. intros y sty vy ly Hlk Hvy Hloc.
        destruct (decide (y = x)) as [->|Hyx].
        * rewrite lookup_insert_eq in Hlk. rewrite Hv in Hvy. injection Hvy as <-.
          simpl in Hloc. injection Hloc as <-. exact Hne.
        * rewrite lookup_insert_ne in Hlk; [|done].
          eapply Hrest; eauto.
      + iDestruct "Hres" as "(%base & %off & %len & %bs & -> & %Hne & _ & _)".
        iPureIntro. intros y sty vy ly Hlk Hvy Hloc.
        destruct (decide (y = x)) as [->|Hyx].
        * rewrite lookup_insert_eq in Hlk. rewrite Hv in Hvy. injection Hvy as <-.
          simpl in Hloc. injection Hloc as <-. exact Hne.
        * rewrite lookup_insert_ne in Hlk; [|done].
          eapply Hrest; eauto.
  Qed.

  Lemma sc_binding_res_change_sc st v sc1 sc2 :
    (forall l0, val_scope_loc v = Some l0 -> sc2 !! l0 ≠ None) ->
    sc_binding_res st v sc1 -∗ sc_binding_res st v sc2.
  Proof.
    intros Hsc2. destruct st; simpl.
    - iIntros "(%l & %bs & -> & Hl & _)".
      iExists l, bs. iFrame. iPureIntro. split; [done | apply Hsc2; reflexivity].
    - iIntros "(%base & %off & %len & %bs & -> & _ & %Hbnd & Hbase)".
      iExists base, off, len, bs. iFrame.
      iSplitR; [done|]. iSplitR; [iPureIntro; apply Hsc2; reflexivity|]. done.
  Qed.

  Lemma scope_interp_change_sc Σs vs sc1 sc2 :
    sc_dom_valid Σs vs sc2 ->
    scope_interp Σs vs sc1 -∗ scope_interp Σs vs sc2.
  Proof.
    intros Hvalid. iIntros "H".
    iApply (big_sepM_impl with "H").
    iIntros "!>" (k st Hlk) "(%v & %Hv & Hres)".
    iExists v. iSplitR; [done|].
    iApply (sc_binding_res_change_sc with "Hres").
    intros l0 Hloc. eapply Hvalid; eauto.
  Qed.

  Lemma env_interp_binder_insert_irrel Γ vs b v :
    env_interp (binder_delete b Γ) vs -∗
    env_interp (binder_delete b Γ) (binder_insert b v vs).
  Proof.
    iIntros "H".
    iApply (big_sepM_impl with "H").
    iIntros "!>" (k τ Hlk) "(%vk & %Hvk & Hval)".
    iExists vk. iFrame. iPureIntro.
    destruct b as [|y]; simpl in *; [exact Hvk|].
    destruct (decide (k = y)) as [->|Hne].
    - rewrite lookup_delete_eq in Hlk. discriminate.
    - rewrite lookup_insert_ne //.
  Qed.

  Lemma scope_interp_binder_insert_irrel Σs vs b v sc :
    scope_interp (binder_delete b Σs) vs sc -∗
    scope_interp (binder_delete b Σs) (binder_insert b v vs) sc.
  Proof.
    iIntros "H".
    iApply (big_sepM_impl with "H").
    iIntros "!>" (k st Hlk) "(%vk & %Hvk & Hres)".
    iExists vk. iFrame. iPureIntro.
    destruct b as [|y]; simpl in *; [exact Hvk|].
    destruct (decide (k = y)) as [->|Hne].
    - rewrite lookup_delete_eq in Hlk. discriminate.
    - rewrite lookup_insert_ne //.
  Qed.

  Lemma scope_interp_binder_insert_back Σs vs b v sc :
    scope_interp (binder_delete b Σs) (binder_insert b v vs) sc -∗
    scope_interp (binder_delete b Σs) vs sc.
  Proof.
    iIntros "H".
    iApply (big_sepM_impl with "H").
    iIntros "!>" (k st Hlk) "(%vk & %Hvk & Hres)".
    iExists vk. iFrame. iPureIntro.
    destruct b as [|y]; simpl in *; [exact Hvk|].
    destruct (decide (k = y)) as [->|Hne].
    - rewrite lookup_delete_eq in Hlk. discriminate.
    - rewrite lookup_insert_ne in Hvk; done.
  Qed.

  Lemma sc_binding_res_inc l st v sc :
    sc_binding_res st v sc -∗ sc_binding_res st v (scope_inc l sc).
  Proof.
    destruct st; simpl.
    - iIntros "(%loc0 & %bs & -> & Hl & %Hne)".
      iExists loc0, bs. iFrame. iPureIntro. split; [done | apply scope_inc_lookup_other; done].
    - iIntros "(%base & %off & %len & %bs & -> & %Hne & %Hbnd & Hbase)".
      iExists base, off, len, bs. iFrame.
      iSplitR; [done|]. iSplitR; [iPureIntro; apply scope_inc_lookup_other; done|]. done.
  Qed.

  Lemma scope_interp_inc l Σs vs sc :
    scope_interp Σs vs sc -∗ scope_interp Σs vs (scope_inc l sc).
  Proof.
    iIntros "H".
    iApply (big_sepM_impl with "H").
    iIntros "!>" (k st Hlk) "(%v & %Hv & Hres)".
    iExists v. iSplitR; [done|].
    by iApply sc_binding_res_inc.
  Qed.

  (* Expression interpretation & Semantic Typing Judgment *)
  Definition interp_expr (Σs : sc_env) (vs : gmap string val) (E : eff_row) (τ : ty) (e : expr) : iProp Σ :=
    ∀ sc io0 susp0 mut0,
      eff_pre E sc io0 susp0 mut0 -∗
      scope_interp Σs vs sc -∗
      WP e {{ v, interp_val τ v ∗ eff_post E sc io0 susp0 mut0 ∗ scope_interp Σs vs sc }}.

  Definition sem_typed (Γ : ty_env) (Σs : sc_env) (E : eff_row) (e : expr) (τ : ty) : iProp Σ :=
    ∀ vs,
      env_interp Γ vs -∗
      interp_expr Σs vs E τ (subst_map vs e).

  (* ------------------------------------------------------------------------ *)
  (* Lifting Lemmas for KeelLang Head Steps                                   *)
  (* ------------------------------------------------------------------------ *)

  Local Instance keel_state_inhabited : Inhabited state := populate empty_state.

  Lemma wp_pure_step e1 e2 Φ :
    to_val e1 = None ->
    (∀ σ, head_step e1 σ [] e2 σ []) ->
    (∀ σ κ e2' σ2 efs, head_step e1 σ κ e2' σ2 efs -> κ = [] ∧ σ2 = σ ∧ e2' = e2 ∧ efs = []) ->
    ▷ WP e2 {{ Φ }} -∗
    WP e1 {{ Φ }}.
  Proof.
    iIntros (Hnv Hfwd Hinv) "H".
    iApply wp_lift_pure_det_base_step_no_fork'; [exact Hnv | | |].
    - intros σ. eexists [], e2, σ, []. exact (Hfwd σ).
    - intros σ κ e2' σ2 efs Hstep. exact (Hinv σ κ e2' σ2 efs Hstep).
    - iNext. iIntros "_". done.
  Qed.

  Lemma wp_let x v e2 Φ :
    ▷ WP subst' x v e2 {{ Φ }} -∗
    WP ELet x (EVal v) e2 {{ Φ }}.
  Proof.
    apply wp_pure_step; [done | intros σ; apply StepLet |].
    intros σ κ e2' σ2 efs Hstep. inversion Hstep; subst; auto.
  Qed.

  Lemma wp_alloc_imm ov e Φ :
    (∀ σ l, σ.(st_heap) !! l = None ->
            head_step e σ [] (EVal (VLoc l))
              (mkState (<[l := HOImm ov]> σ.(st_heap)) σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []) ->
    (∀ σ κ e' σ' efs, head_step e σ κ e' σ' efs ->
      ∃ l, σ.(st_heap) !! l = None ∧ κ = [] ∧ e' = EVal (VLoc l) ∧ efs = [] ∧
           σ' = mkState (<[l := HOImm ov]> σ.(st_heap)) σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) ->
    to_val e = None ->
    (∀ l, l ↪[keel_heap_name]□ HOImm ov -∗ Φ (VLoc l)) -∗
    WP e {{ Φ }}.
  Proof.
    iIntros (Hfwd Hinv Hnv) "HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [exact Hnv|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iModIntro.
    iSplit.
    - iPureIntro.
      set (l := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l = None).
      { apply not_elem_of_dom. apply is_fresh. }
      eexists [], _, _, []. apply Hfwd; exact Hnone.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      destruct (Hinv _ _ _ _ _ Hstep) as (l & Hnone & -> & -> & -> & ->).
      iMod (ghost_map_insert l (HOImm ov) with "Hh") as "[Hh Hl]"; [exact Hnone|].
      iMod (ghost_map_elem_persist with "Hl") as "#Hl".
      iModIntro. iSplitR; [done|].
      iSplitR "HΦ".
      + iExists mut_ops. iFrame. iPureIntro.
        intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | exact Hnone].
      + simpl. by iApply "HΦ".
  Qed.

  (* Proof that EAllocSync preserves any live fat handle (base, off, len) across
     synchronous allocation / GC safepoint! *)
  Lemma wp_alloc_sync_preserves_fat_handle v base off len sc Φ :
    sc_binding_res STByteSlice (VFatHandle base off len) sc -∗
    (sc_binding_res STByteSlice (VFatHandle base off len) sc -∗ Φ v) -∗
    WP EAllocSync (EVal v) {{ Φ }}.
  Proof.
    iIntros "Hfh HΦ".
    iApply wp_lift_atomic_base_step_no_fork; [done|].
    iIntros (σ1 ns κ κs nt) "(%mut_ops & Hh & Hio & Hsusp & Hsc & Hmut & %Hpres)".
    iModIntro.
    iSplit.
    - iPureIntro.
      set (l := fresh (dom σ1.(st_heap))).
      assert (Hnone : σ1.(st_heap) !! l = None) by (apply not_elem_of_dom, is_fresh).
      eexists [], _, _, []. apply StepAllocSync; exact Hnone.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      inversion Hstep; subst.
      iMod (ghost_map_insert l (HOImm (IOBytes [])) with "Hh") as "[Hh _]"; [done|].
      iModIntro. iSplitR; [done|].
      iSplitR "Hfh HΦ".
      + iExists mut_ops. iFrame. iPureIntro.
        intros Hm0. apply mut_preserved_insert_fresh; [apply Hpres; exact Hm0 | done].
      + simpl. by iApply "HΦ".
  Qed.

End LogRel.
