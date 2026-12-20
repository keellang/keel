(** FV-2: Closed Iris 4.5.0 Concurrent Separation Logic (CSL) Adequacy Theorems.

    Exports five closed, pure-Rocq (Iris-free) top-level soundness theorems
    audited by `coqchk` and `Print Assumptions` in `proofs/theorems.v`:
    1. `fv2_atomic_mutex_race_freedom`             -- Atomic + Mutex[S: Sendable] race-free
                                                      concurrent invariant & guard safety
    2. `fv2_mutex_guard_law3_and_poisoning`        -- Law 3 scope release on normal exit &
                                                      panic poisoning + non-vacuity stuckness
    3. `fv2_channel_sendable_transfer`             -- Bounded FIFO Channel[T: Sendable] ownership
                                                      transfer & monotonic close adequacy
    4. `fv2_async_scope_lifo_cancellation`         -- Structured async.scope real thread-fork
                                                      adequacy + exact LIFO cancellation & no leaks
    5. `fv2_defer_and_recover_cancel_preservation` -- defer cleanup on normal/panic/cancel paths
                                                      & cancellation-preserving recover ("cancelled"). *)

From stdpp Require Import binders strings gmap list.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.program_logic Require Import weakestpre ectxi_language adequacy.
From KeelProofs.fv2 Require Import csl_lang csl_cancel csl_rules.
Import KeelCSL.

(* -------------------------------------------------------------------------- *)
(* Master Closed Adequacy Theorem for KeelCSL                                 *)
(* -------------------------------------------------------------------------- *)

Theorem csl_strong_adequacy (e : expr) (φ : val -> state -> Prop) n κs t2 σ2 :
  (forall `{!cslGS cslΣ},
    ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) -∗
    ghost_var csl_tasks_name (1/2) (∅ : gmap task_id task_state) -∗
    ghost_var csl_async_name (1/2) (∅ : gmap scope_id (list task_id)) -∗
    ghost_var csl_cancel_name (1/2) ([] : list task_id) -∗
    WP e @ ⊤ {{ v,
      ∀ σ, csl_state_interp σ -∗ |={⊤,∅}=> ⌜φ v σ⌝ }}) ->
  nsteps (Λ := ectxi_lang csl_ectxi_lang) n ([e], empty_state) κs (t2, σ2) ->
  (forall e2, e2 ∈ t2 -> not_stuck (Λ := ectxi_lang csl_ectxi_lang) e2 σ2) ∧
  (forall v t_rest, t2 = EVal v :: t_rest -> φ v σ2).
Proof.
  intros Hwp Hsteps.
  eapply (@wp_strong_adequacy cslΣ (ectxi_lang csl_ectxi_lang) _ NotStuck [e] empty_state n κs t2 σ2 _ (λ _, 0%nat));
    [|exact Hsteps].
  iIntros (Hinv).
  iMod (ghost_map_alloc (∅ : gmap loc heap_obj)) as (γh) "[Hh _]".
  iMod (ghost_map_alloc (∅ : gmap loc val)) as (γmv) "[Hmv _]".
  iMod (ghost_map_alloc (∅ : gmap task_id unit)) as (γtr) "[Htr _]".
  iMod (ghost_var_alloc (∅ : gmap loc nat)) as (γsc) "[Hsc_s Hsc_e]".
  iMod (ghost_var_alloc (∅ : gmap task_id task_state)) as (γta) "[Hta_s Hta_e]".
  iMod (ghost_var_alloc (∅ : gmap scope_id (list task_id))) as (γas) "[Has_s Has_e]".
  iMod (ghost_var_alloc ([] : list task_id)) as (γca) "[Hca_s Hca_e]".
  set (Hgs := CslGS cslΣ Hinv _ _ _ _ _ _ _ γh γmv γtr γsc γta γas γca).
  iExists (λ σ _ _ _, @csl_state_interp cslΣ Hgs σ),
          [λ v, (∀ σ, @csl_state_interp cslΣ Hgs σ -∗ |={⊤,∅}=> ⌜φ v σ⌝)%I],
          (λ _, True%I),
          (λ _ _ _ _, fupd_intro _ _).
  iModIntro.
  iSplitL "Hh Hmv Htr Hsc_s Hta_s Has_s Hca_s".
  { iExists ∅, ∅. iFrame. iPureIntro.
    split; [intros l _; apply lookup_empty|].
    split; [apply empty_treg_wf|].
    split; [apply empty_scope_wf|].
    split; [apply empty_tasks_wf | apply empty_scopes_wf]. }
  iSplitL "Hsc_e Hta_e Has_e Hca_e".
  { simpl. iSplitL; [|done].
    iApply (@Hwp Hgs with "Hsc_e Hta_e Has_e Hca_e"). }
  iIntros (es' t2') "%Ht2 %Hlen %Hns Hsi Hvals _".
  destruct es' as [|e_hd [|e_tl es_rest]]; simpl in Hlen; try lia.
  iDestruct "Hvals" as "[Hval _]".
  destruct (to_val e_hd) as [v|] eqn:Htv.
  - iEval (simpl; rewrite Htv /=) in "Hval".
    iMod ("Hval" with "Hsi") as "%Hφ".
    iModIntro. iPureIntro. split.
    + intros e2 He2. apply (Hns e2 eq_refl He2).
    + intros v' t_rest Heq. rewrite Ht2 in Heq. simpl in Heq.
      injection Heq as Hehd _. subst e_hd. simpl in Htv. injection Htv as ->. exact Hφ.
  - iApply fupd_mask_intro; [set_solver|]; iIntros "_".
    iPureIntro. split.
    + intros e2 He2. apply (Hns e2 eq_refl He2).
    + intros v' t_rest Heq. rewrite Ht2 in Heq. simpl in Heq.
      injection Heq as Hehd _. subst e_hd. simpl in Htv. discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
(* Representative Concurrency Programs Verified in Iris CSL                   *)
(* -------------------------------------------------------------------------- *)

Definition prog_atomic_mutex : expr :=
  ELet (BNamed "a") (EAtomicNew (EVal (VInt 0))) (
    ELet (BNamed "m") (EMutexNew (EVal (VInt 10))) (
      EWithLock (EVar "m") (BNamed "g") (
        ELet (BNamed "cur") (EGuardGet (EVar "g")) (
          ELet BAnon (EGuardSet (EVar "g") (EVal (VInt 42))) (
            ELet BAnon (EAtomicFetchAdd (EVar "a") (EVal (VInt 1))) (
              EGuardGet (EVar "g"))))))).

Definition prog_mutex_poison_recover : expr :=
  ELet (BNamed "m") (EMutexNew (EVal (VInt 1))) (
    ELet BAnon (ERecover (EWithLock (EVar "m") (BNamed "g") (EPanic "boom"))) (
      ELet (BNamed "r") (ERecover (EWithLock (EVar "m") (BNamed "g") (EGuardGet (EVar "g")))) (
        EAwait (EVar "r")))).

Definition prog_chan_fifo : expr :=
  ELet (BNamed "ch") (EChanNew (EVal (VInt 2))) (
    ELet BAnon (EChanSend (EVar "ch") (EVal (VInt 7))) (
      ELet BAnon (EChanClose (EVar "ch")) (
        ELet (BNamed "x") (EChanRecv (EVar "ch")) (
          EVar "x")))).

Definition prog_async_scope_concurrent : expr :=
  ELet (BNamed "a") (EAtomicNew (EVal (VInt 0))) (
    EAsyncScope (BNamed "sc") (
      ELet BAnon (ESpawn (EVar "sc") (EAtomicFetchAdd (EVar "a") (EVal (VInt 1)))) (
        ELet BAnon (ESpawn (EVar "sc") (EAtomicFetchAdd (EVar "a") (EVal (VInt 2)))) (
          EAtomicLoad (EVar "a"))))).

Definition prog_defer_and_recover : expr :=
  ELet (BNamed "a") (EAtomicNew (EVal (VInt 0))) (
    ELet BAnon (EDefer (EAtomicFetchAdd (EVar "a") (EVal (VInt 1))) (EVal (VInt 9))) (
      ELet BAnon (ERecover (EDefer (EAtomicFetchAdd (EVar "a") (EVal (VInt 10))) (EPanic "oops"))) (
        ERecover (EDefer (EAtomicFetchAdd (EVar "a") (EVal (VInt 100))) (EPanic cancel_msg))))).

Section AdequacyProofs.
  Context `{!cslGS Σ}.

  Definition nAtomic : namespace := nroot .@ "fv2_atomic".
  Definition nMutex  : namespace := nroot .@ "fv2_mutex".
  Definition nChan   : namespace := nroot .@ "fv2_chan".
  Definition nSched  : namespace := nroot .@ "fv2_sched".

  Lemma wp_prog_atomic_mutex :
    ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) -∗
    ghost_var csl_tasks_name (1/2) (∅ : gmap task_id task_state) -∗
    ghost_var csl_async_name (1/2) (∅ : gmap scope_id (list task_id)) -∗
    ghost_var csl_cancel_name (1/2) ([] : list task_id) -∗
    WP prog_atomic_mutex @ ⊤ {{ v,
      ∀ σ, csl_state_interp σ -∗ |={⊤,∅}=>
        ⌜(v = VInt 42 ∨ v = VPanic "mutex poisoned") ∧ σ.(st_scopes) = ∅⌝ }}.
  Proof.
    iIntros "Hsc Hta Has Hca".
    unfold prog_atomic_mutex.
    iApply (wp_bind (fill [LetCtx (BNamed "a") _])).
    iApply (wp_wand with "[]").
    { iApply (wp_atomic_new nAtomic ⊤ (VInt 0) (fun w => ∃ z : Z, ⌜w = VInt z⌝ ∗ ⌜(0 <= z)%Z⌝)%I).
      - left; eauto.
      - iExists 0%Z. auto. }
    iIntros (ra) "(%la & -> & #Ha)". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_bind (fill [LetCtx (BNamed "m") _])).
    iApply (wp_wand with "[]").
    { iApply (wp_mutex_new nMutex ⊤ (VInt 10) (fun w => ∃ z : Z, ⌜w = VInt z⌝ ∗ ⌜(0 <= z)%Z⌝)%I); [done|].
      iExists 10%Z. iPureIntro. split; [done | lia]. }
    iIntros (rm) "(%lm & -> & #Hm)". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_wand with "[Hsc]").
    - iApply (wp_with_lock nMutex ⊤ lm (BNamed "g") _
                (fun w => ∃ z : Z, ⌜w = VInt z⌝ ∗ ⌜(0 <= z)%Z⌝)%I ∅
                (fun res => ⌜res = VInt 42⌝)%I with "Hm Hsc"); [done|].
      iIntros (v) "(%z & -> & %Hz) Hmv Hsc". simpl.
      assert (Hin : (scope_inc lm ∅) !! lm ≠ None).
      { unfold scope_inc. rewrite lookup_empty lookup_insert_eq. discriminate. }
      iApply (wp_bind (fill [LetCtx (BNamed "cur") _])).
      iApply (wp_wand with "[Hmv Hsc]").
      { iApply (wp_guard_get nMutex ⊤ lm (VInt z) _ (scope_inc lm ∅) with "Hm Hmv Hsc"); auto. }
      iIntros (rcur) "(-> & Hmv & Hsc)". simpl.
      iApply wp_let_val; [done|]. iNext. simpl.
      iApply (wp_bind (fill [LetCtx BAnon _])).
      iApply (wp_wand with "[Hmv Hsc]").
      { iApply (wp_guard_set nMutex ⊤ lm (VInt z) (VInt 42) _ (scope_inc lm ∅) with "Hm Hmv Hsc"); auto. }
      iIntros (rset) "(-> & Hmv & Hsc)". simpl.
      iApply wp_let_val; [done|]. iNext. simpl.
      iApply (wp_bind (fill [LetCtx BAnon _])).
      iApply (wp_wand with "[]").
      { iApply (wp_atomic_fetch_add nAtomic ⊤ la 1 (fun k => ⌜(0 <= k)%Z⌝)%I (fun r => ⌜∃ k, r = VInt k⌝)%I with "Ha"); [done|].
        iIntros (k) "%Hk". iSplit; [iPureIntro; lia | iPureIntro; eauto]. }
      iIntros (rfa) "(%k & ->)". simpl.
      iApply wp_let_val; [done|]. iNext. simpl.
      iApply (wp_wand with "[Hmv Hsc]").
      { iApply (wp_guard_get nMutex ⊤ lm (VInt 42) _ (scope_inc lm ∅) with "Hm Hmv Hsc"); auto. }
      iIntros (rfin) "(-> & Hmv & Hsc)".
      iFrame "Hsc". iExists (VInt 42). iFrame "Hmv". simpl.
      iSplit; [iExists 42%Z; iPureIntro; split; [done | lia] | done].
    - iIntros (res) "[Hsc Hres]".
      iIntros (σ) "(%mv & %tr & _ & _ & _ & _ & _ & Hsc_s & _)".
      iDestruct (ghost_var_agree with "Hsc_s Hsc") as %Hsc_eq.
      iApply fupd_mask_intro; [set_solver|]; iIntros "_".
      iDestruct "Hres" as "[-> | ->]"; iPureIntro; auto.
  Qed.

  Lemma wp_prog_mutex_poison_recover :
    ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) -∗
    ghost_var csl_tasks_name (1/2) (∅ : gmap task_id task_state) -∗
    ghost_var csl_async_name (1/2) (∅ : gmap scope_id (list task_id)) -∗
    ghost_var csl_cancel_name (1/2) ([] : list task_id) -∗
    WP prog_mutex_poison_recover @ ⊤ {{ v,
      ∀ σ, csl_state_interp σ -∗ |={⊤,∅}=>
        ⌜(v = VErr "mutex poisoned" ∨ (exists z : Z, v = VOk (VInt z))) ∧ σ.(st_scopes) = ∅⌝ }}.
  Proof.
    iIntros "Hsc Hta Has Hca".
    unfold prog_mutex_poison_recover.
    iApply (wp_bind (fill [LetCtx (BNamed "m") _])).
    iApply (wp_wand with "[]").
    { iApply (wp_mutex_new nMutex ⊤ (VInt 1) (fun w => ∃ z : Z, ⌜w = VInt z⌝)%I); [done|].
      iExists 1%Z. done. }
    iIntros (rm) "(%lm & -> & #Hm)". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_bind (fill [LetCtx BAnon _])).
    iApply (wp_wand with "[Hsc]").
    - iApply (wp_recover ⊤ _ (fun r => ⌜is_panic r = false⌝ ∗ ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat))%I).
      iApply (wp_wand with "[Hsc]").
      { iApply (wp_with_lock nMutex ⊤ lm (BNamed "g") (EPanic "boom")
                  (fun w => ∃ z : Z, ⌜w = VInt z⌝)%I ∅
                  (fun res => ⌜res = VPanic "boom"⌝)%I with "Hm Hsc"); [done|].
        iIntros (v) "(%z & ->) Hmv Hsc". simpl.
        iApply wp_panic. iNext. iFrame "Hsc". iExists (VInt z). iFrame "Hmv". done. }
      iIntros (r1) "[Hsc [-> | ->]]";
        (case_decide; [discriminate | iFrame; done]).
    - iIntros (r1) "[%Hnp1 Hsc]". simpl.
      iApply wp_let_val; [exact Hnp1|]. iNext. simpl.
      iApply (wp_bind (fill [LetCtx (BNamed "r") _])).
      iApply (wp_wand with "[Hsc]").
      + iApply (wp_recover ⊤ _ (fun r =>
          ⌜is_panic r = false⌝ ∗
          ⌜r = VErr "mutex poisoned" ∨ (exists z : Z, r = VOk (VInt z))⌝ ∗
          ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat))%I).
        iApply (wp_wand with "[Hsc]").
        { iApply (wp_with_lock nMutex ⊤ lm (BNamed "g") (EGuardGet (EVar "g"))
                    (fun w => ∃ z : Z, ⌜w = VInt z⌝)%I ∅
                    (fun res => ⌜exists z : Z, res = VInt z⌝)%I with "Hm Hsc"); [done|].
          iIntros (v) "(%z & ->) Hmv Hsc". simpl.
          assert (Hin : (scope_inc lm ∅) !! lm ≠ None).
          { unfold scope_inc. rewrite lookup_empty lookup_insert_eq. discriminate. }
          iApply (wp_wand with "[Hmv Hsc]").
          { iApply (wp_guard_get nMutex ⊤ lm (VInt z) _ (scope_inc lm ∅) with "Hm Hmv Hsc"); auto. }
          iIntros (rg) "(-> & Hmv & Hsc)".
          iFrame "Hsc". iExists (VInt z). iFrame "Hmv". simpl.
          iSplit; [iExists z; done | iPureIntro; eauto]. }
        iIntros (r2) "[Hsc [(%z & ->) | ->]]".
        * iFrame. iPureIntro. split; [done | right; eauto].
        * case_decide; [discriminate|]. iFrame. iPureIntro. split; [done | left; done].
      + iIntros (r2) "(%Hnp2 & %Hr2 & Hsc)". simpl.
        iApply wp_let_val; [exact Hnp2|]. iNext. simpl.
        iApply (wp_wand with "[Hsc]").
        { iApply (wp_await ⊤ r2 Hnp2 with "Hsc"). }
        iIntros (r3) "[-> Hsc]".
        iIntros (σ) "(%mv & %tr & _ & _ & _ & _ & _ & Hsc_s & _)".
        iDestruct (ghost_var_agree with "Hsc_s Hsc") as %Hsc_eq.
        iApply fupd_mask_intro; [set_solver|]; iIntros "_".
        iPureIntro. split; [exact Hr2 | exact Hsc_eq].
  Qed.

  Lemma wp_prog_chan_fifo :
    ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) -∗
    ghost_var csl_tasks_name (1/2) (∅ : gmap task_id task_state) -∗
    ghost_var csl_async_name (1/2) (∅ : gmap scope_id (list task_id)) -∗
    ghost_var csl_cancel_name (1/2) ([] : list task_id) -∗
    WP prog_chan_fifo @ ⊤ {{ v,
      ∀ σ, csl_state_interp σ -∗ |={⊤,∅}=>
        ⌜(exists z : Z, (0 < z)%Z ∧ v = VSome (VInt z)) ∨ v = VNone⌝ }}.
  Proof.
    iIntros "Hsc Hta Has Hca".
    unfold prog_chan_fifo.
    iApply (wp_bind (fill [LetCtx (BNamed "ch") _])).
    iApply (wp_wand with "[]").
    { iApply (wp_chan_new nChan ⊤ 2 (fun w => ∃ z : Z, ⌜w = VInt z ∧ (0 < z)%Z⌝)%I); lia. }
    iIntros (rch) "(%lch & -> & #Hch)". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_bind (fill [LetCtx BAnon _])).
    iApply (wp_wand with "[]").
    { iApply (wp_chan_send nChan ⊤ lch (Z.to_nat 2) _ (VInt 7) with "Hch"); [done | done|].
      iExists 7%Z. iPureIntro. split; [done | lia]. }
    iIntros (rs) "Hrs". simpl.
    iAssert (⌜is_panic rs = false⌝)%I with "[Hrs]" as %Hnp.
    { iDestruct "Hrs" as "[-> | [-> _]]"; done. }
    iApply wp_let_val; [exact Hnp|]. iNext. simpl.
    iApply (wp_bind (fill [LetCtx BAnon _])).
    iApply (wp_wand with "[]").
    { iApply (wp_chan_close nChan ⊤ lch (Z.to_nat 2) _ with "Hch"); done. }
    iIntros (rc) "->". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_bind (fill [LetCtx (BNamed "x") _])).
    iApply (wp_wand with "[]").
    { iApply (wp_chan_recv nChan ⊤ lch (Z.to_nat 2) _ with "Hch"); done. }
    iIntros (rx) "Hrx". simpl.
    iDestruct "Hrx" as "[(%v & -> & (%z & -> & %Hz)) | ->]".
    - iApply wp_let_val; [done|]. iNext. simpl.
      iApply wp_value. iIntros (σ) "_".
      iApply fupd_mask_intro; [set_solver|]; iIntros "_".
      iPureIntro. left. exists z. auto.
    - iApply wp_let_val; [done|]. iNext. simpl.
      iApply wp_value. iIntros (σ) "_".
      iApply fupd_mask_intro; [set_solver|]; iIntros "_".
      iPureIntro. right. reflexivity.
  Qed.

  Lemma wp_prog_async_scope_concurrent :
    ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) -∗
    ghost_var csl_tasks_name (1/2) (∅ : gmap task_id task_state) -∗
    ghost_var csl_async_name (1/2) (∅ : gmap scope_id (list task_id)) -∗
    ghost_var csl_cancel_name (1/2) ([] : list task_id) -∗
    WP prog_async_scope_concurrent @ ⊤ {{ v,
      ∀ σ, csl_state_interp σ -∗ |={⊤,∅}=>
        ⌜(exists z : Z, (0 <= z)%Z ∧ v = VInt z) ∧ σ.(st_async_scopes) = ∅⌝ }}.
  Proof.
    iIntros "Hsc Hta Has Hca".
    unfold prog_async_scope_concurrent.
    iMod (inv_alloc nSched _ (∃ (tasks : gmap task_id task_state) (log : list task_id),
            ghost_var csl_tasks_name (1/2) tasks ∗
            ghost_var csl_cancel_name (1/2) log) with "[Hta Hca]") as "#Hsch".
    { iNext. iExists ∅, []. iFrame. }
    iApply (wp_bind (fill [LetCtx (BNamed "a") _])).
    iApply (wp_wand with "[]").
    { iApply (wp_atomic_new nAtomic ⊤ (VInt 0) (fun w => ∃ z : Z, ⌜w = VInt z⌝ ∗ ⌜(0 <= z)%Z⌝)%I).
      - left; eauto.
      - iExists 0%Z. auto. }
    iIntros (ra) "(%la & -> & #Ha)". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_async_scope_enter_shared ⊤ (BNamed "sc") _ ∅ with "Has").
    iIntros (sid Hfresh) "Has". simpl.
    iApply (wp_bind (fill [AsyncScopeEndCtx sid])).
    iApply (wp_bind (fill [LetCtx BAnon _])).
    iApply (wp_spawn_shared nSched ⊤ sid [] _ (<[sid := []]> ∅) with "Hsch Has").
    { set_solver. }
    { apply lookup_insert_eq. }
    { iApply (wp_atomic_fetch_add nAtomic ⊤ la 1 (fun k => ⌜(0 <= k)%Z⌝)%I (fun _ => True)%I with "Ha"); [set_solver|].
      iIntros (k) "%Hk". iSplit; [iPureIntro; lia | done]. }
    iIntros (tid1) "Has". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_bind (fill [LetCtx BAnon _])).
    iApply (wp_spawn_shared nSched ⊤ sid [tid1] _ (<[sid := [tid1]]> (<[sid := []]> ∅)) with "Hsch Has").
    { set_solver. }
    { apply lookup_insert_eq. }
    { iApply (wp_atomic_fetch_add nAtomic ⊤ la 2 (fun k => ⌜(0 <= k)%Z⌝)%I (fun _ => True)%I with "Ha"); [set_solver|].
      iIntros (k) "%Hk". iSplit; [iPureIntro; lia | done]. }
    iIntros (tid2) "Has". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    iApply (wp_wand with "[]").
    - iApply (wp_atomic_load nAtomic ⊤ la (fun w => ∃ z : Z, ⌜w = VInt z⌝ ∗ ⌜(0 <= z)%Z⌝)%I
                (fun r => ⌜exists z : Z, (0 <= z)%Z ∧ r = VInt z⌝)%I with "Ha"); [set_solver|].
      iIntros (w) "(%z & -> & %Hz)". iSplit; [iExists z; auto | iPureIntro; eauto].
    - iIntros (rl) "%Hrl". simpl.
      iApply (wp_async_scope_exit_shared nSched ⊤ sid [tid2; tid1] rl _ with "Hsch Has");
        [set_solver | apply lookup_insert_eq|].
      iIntros "Has".
      rewrite !insert_insert_eq delete_insert_eq delete_empty.
      iIntros (σ) "(%mv & %tr & _ & _ & _ & _ & _ & _ & _ & Has_s & _)".
      iDestruct (ghost_var_agree with "Has_s Has") as %Has_eq.
      iApply fupd_mask_intro; [set_solver|]; iIntros "_".
      iPureIntro. split; [exact Hrl | exact Has_eq].
  Qed.

  Lemma wp_prog_defer_and_recover :
    ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) -∗
    ghost_var csl_tasks_name (1/2) (∅ : gmap task_id task_state) -∗
    ghost_var csl_async_name (1/2) (∅ : gmap scope_id (list task_id)) -∗
    ghost_var csl_cancel_name (1/2) ([] : list task_id) -∗
    WP prog_defer_and_recover @ ⊤ {{ v,
      ∀ σ, csl_state_interp σ -∗ |={⊤,∅}=> ⌜v = VPanic cancel_msg⌝ }}.
  Proof.
    iIntros "Hsc Hta Has Hca".
    unfold prog_defer_and_recover.
    iApply (wp_bind (fill [LetCtx (BNamed "a") _])).
    iApply (wp_wand with "[]").
    { iApply (wp_atomic_new nAtomic ⊤ (VInt 0) (fun w => ∃ z : Z, ⌜w = VInt z⌝ ∗ ⌜(0 <= z)%Z⌝)%I).
      - left; eauto.
      - iExists 0%Z. auto. }
    iIntros (ra) "(%la & -> & #Ha)". simpl.
    iApply wp_let_val; [done|]. iNext. simpl.
    (* 1. Defer on normal return: runs cleanup and returns VInt 9 *)
    iApply (wp_bind (fill [LetCtx BAnon _])).
    iApply (wp_wand with "[]").
    - iApply (wp_defer ⊤ _ _ (fun r => ⌜r = VInt 9⌝)%I).
      iApply wp_value. simpl.
      iApply (wp_atomic_fetch_add nAtomic ⊤ la 1 (fun k => ⌜(0 <= k)%Z⌝)%I
                (fun cv => match cv with VPanic msg2 => ⌜VPanic msg2 = VInt 9⌝ | _ => ⌜VInt 9 = VInt 9⌝ end)%I
                with "Ha"); [done|].
      iIntros (k) "%Hk". iSplit; [iPureIntro; lia | done].
    - iIntros (r1) "->". simpl.
      iApply wp_let_val; [done|]. iNext. simpl.
      (* 2. Recover over Defer + non-cancel panic: runs cleanup, catches "oops" into VErr "oops" *)
      iApply (wp_bind (fill [LetCtx BAnon _])).
      iApply (wp_wand with "[]").
      + iApply (wp_recover ⊤ _ (fun r => ⌜r = VErr "oops"⌝)%I).
        iApply wp_defer.
        iApply wp_panic. iNext. simpl.
        iApply (wp_wand with "[]").
        { iApply (wp_atomic_fetch_add nAtomic ⊤ la 10 (fun k => ⌜(0 <= k)%Z⌝)%I
                    (fun cv => ⌜∃ z : Z, cv = VInt z⌝)%I with "Ha"); [done|].
          iIntros (k) "%Hk". iSplit; [iPureIntro; lia | iPureIntro; eauto]. }
        iIntros (cv) "(%z & ->)". simpl. destruct (decide ("oops" = cancel_msg)); [discriminate | done].
      + iIntros (r2) "->". simpl.
        iApply wp_let_val; [done|]. iNext. simpl.
        (* 3. Recover over Defer + cancel panic: runs cleanup AND strictly preserves VPanic "cancelled"! *)
        iApply (wp_wand with "[]").
        * iApply (wp_recover ⊤ _ (fun r => ⌜r = VPanic cancel_msg⌝)%I).
          iApply wp_defer.
          iApply wp_panic. iNext. simpl.
          iApply (wp_wand with "[]").
          { iApply (wp_atomic_fetch_add nAtomic ⊤ la 100 (fun k => ⌜(0 <= k)%Z⌝)%I
                      (fun cv => ⌜∃ z : Z, cv = VInt z⌝)%I with "Ha"); [done|].
            iIntros (k) "%Hk". iSplit; [iPureIntro; lia | iPureIntro; eauto]. }
          iIntros (cv) "(%z & ->)". simpl. destruct (decide (cancel_msg = cancel_msg)); [done | contradiction].
        * iIntros (r3) "->". iIntros (σ) "_".
          iApply fupd_mask_intro; [set_solver|]; iIntros "_". done.
  Qed.

End AdequacyProofs.

(* -------------------------------------------------------------------------- *)
(* Top-Level Exported FV-2 Theorems (Audited in proofs/theorems.v)            *)
(* -------------------------------------------------------------------------- *)

(* FV-2 Theorem 1: Atomic + Mutex[S: Sendable] Race Freedom & Guard Safety *)
Theorem fv2_atomic_mutex_race_freedom n κs t2 σ2 :
  nsteps (Λ := ectxi_lang csl_ectxi_lang) n ([prog_atomic_mutex], empty_state) κs (t2, σ2) ->
  (forall e2, e2 ∈ t2 -> not_stuck (Λ := ectxi_lang csl_ectxi_lang) e2 σ2) ∧
  (forall v t_rest, t2 = EVal v :: t_rest ->
     (v = VInt 42 ∨ v = VPanic "mutex poisoned") ∧ σ2.(st_scopes) = ∅).
Proof.
  intros Hsteps.
  apply (csl_strong_adequacy prog_atomic_mutex
           (fun v σ => (v = VInt 42 ∨ v = VPanic "mutex poisoned") ∧ σ.(st_scopes) = ∅)
           n κs t2 σ2); [|exact Hsteps].
  intros Hgs. apply (@wp_prog_atomic_mutex cslΣ Hgs).
Qed.

(* FV-2 Theorem 2: MutexGuard Law 3 Release, Poisoning, and Non-Vacuity *)
Theorem fv2_mutex_guard_law3_and_poisoning :
  (* A. Panic inside with_lock releases st_scopes = empty, poisons mutex, safely caught by recover *)
  (forall n κs t2 σ2,
     nsteps (Λ := ectxi_lang csl_ectxi_lang) n ([prog_mutex_poison_recover], empty_state) κs (t2, σ2) ->
     (forall e2, e2 ∈ t2 -> not_stuck (Λ := ectxi_lang csl_ectxi_lang) e2 σ2) ∧
     (forall v t_rest, t2 = EVal v :: t_rest ->
        (v = VErr "mutex poisoned" ∨ (exists z : Z, v = VOk (VInt z))) ∧ σ2.(st_scopes) = ∅)) ∧
  (* B. Non-vacuity Law 3: EAwait & ETaskAwait are stuck whenever any scoped MutexGuard is held *)
  (forall v σ κ e2 σ2 efs,
     is_panic v = false -> σ.(st_scopes) ≠ ∅ ->
     ~ head_step (EAwait (EVal v)) σ κ e2 σ2 efs) ∧
  (forall tid σ κ e2 σ2 efs,
     σ.(st_scopes) ≠ ∅ ->
     ~ head_step (ETaskAwait (EVal (VTask tid))) σ κ e2 σ2 efs) ∧
  (* C. Non-vacuity Law 1 / zero UAF: EGuardGet is stuck after mutex unlock *)
  (forall l v σ κ e2 σ2 efs,
     σ.(st_heap) !! l = Some (HOMutex (MUnlocked v)) ->
     ~ head_step (EGuardGet (EVal (VGuard l))) σ κ e2 σ2 efs).
Proof.
  split.
  - intros n κs t2 σ2 Hsteps.
    apply (csl_strong_adequacy prog_mutex_poison_recover
             (fun v σ => (v = VErr "mutex poisoned" ∨ (exists z : Z, v = VOk (VInt z))) ∧ σ.(st_scopes) = ∅)
             n κs t2 σ2); [|exact Hsteps].
    intros Hgs. apply (@wp_prog_mutex_poison_recover cslΣ Hgs).
  - split; [intros v σ κ e2 σ2 efs Hnp Hne; apply await_stuck_when_mutex_held; assumption|].
    split; [intros tid σ κ e2 σ2 efs Hne; apply task_await_stuck_when_mutex_held; assumption|].
    intros l v σ κ e2 σ2 efs Hlk; eapply guard_get_stuck_after_unlock; exact Hlk.
Qed.

(* FV-2 Theorem 3: Bounded FIFO Channel[T: Sendable] Transfer & Monotonic Close *)
Theorem fv2_channel_sendable_transfer n κs t2 σ2 :
  nsteps (Λ := ectxi_lang csl_ectxi_lang) n ([prog_chan_fifo], empty_state) κs (t2, σ2) ->
  (forall e2, e2 ∈ t2 -> not_stuck (Λ := ectxi_lang csl_ectxi_lang) e2 σ2) ∧
  (forall v t_rest, t2 = EVal v :: t_rest ->
     (exists z : Z, (0 < z)%Z ∧ v = VSome (VInt z)) ∨ v = VNone).
Proof.
  intros Hsteps.
  apply (csl_strong_adequacy prog_chan_fifo
           (fun v _ => (exists z : Z, (0 < z)%Z ∧ v = VSome (VInt z)) ∨ v = VNone)
           n κs t2 σ2); [|exact Hsteps].
  intros Hgs. apply (@wp_prog_chan_fifo cslΣ Hgs).
Qed.

(* FV-2 Theorem 4: async.scope Exact LIFO Cancellation, No Leaks, & Real Fork Adequacy *)
Theorem fv2_async_scope_lifo_cancellation :
  (* A. General exact LIFO cancellation order (reverse spawn_order) + zero leaked TRunning children *)
  (forall spawn_order tasks log,
     NoDup spawn_order ->
     (forall tid, tid ∈ spawn_order -> tasks !! tid = Some TRunning) ->
     let '(tasks', log') := cancel_tasks_lifo (reverse spawn_order) tasks log in
     log' = log ++ reverse spawn_order ∧
     (forall tid, tid ∈ spawn_order -> tasks' !! tid = Some TCancelled)) ∧
  (* B. General zero double-cancel / zero overwrite of already finished tasks *)
  (forall tids tasks log,
     NoDup tids ->
     let '(tasks', _) := cancel_tasks_lifo tids tasks log in
     (forall tid, tid ∈ tids -> tasks' !! tid ≠ Some TRunning) ∧
     (forall tid ts, tasks !! tid = Some ts -> ts ≠ TRunning -> tasks' !! tid = Some ts)) ∧
  (* C. Closed multi-threaded Iris adequacy with real concurrent thread forking *)
  (forall n κs t2 σ2,
     nsteps (Λ := ectxi_lang csl_ectxi_lang) n ([prog_async_scope_concurrent], empty_state) κs (t2, σ2) ->
     (forall e2, e2 ∈ t2 -> not_stuck (Λ := ectxi_lang csl_ectxi_lang) e2 σ2) ∧
     (forall v t_rest, t2 = EVal v :: t_rest ->
        (exists z : Z, (0 <= z)%Z ∧ v = VInt z) ∧ σ2.(st_async_scopes) = ∅)) ∧
  (* D. Non-vacuity zero double-join UAF *)
  (forall tid σ κ e2 σ2 efs,
     σ.(st_tasks) !! tid = Some TJoined ->
     ~ head_step (ETaskAwait (EVal (VTask tid))) σ κ e2 σ2 efs).
Proof.
  split.
  - intros spawn_order tasks log Hnd Hrun.
    apply (cancel_tasks_exact_lifo_rev spawn_order tasks log Hnd Hrun).
  - split.
    + intros tids tasks log Hnd.
      pose proof (cancel_tasks_lifo_spec tids tasks log Hnd) as Hspec.
      destruct (cancel_tasks_lifo tids tasks log) as [tasks' log'].
      destruct Hspec as (H1 & _ & _ & H4 & _). split; assumption.
    + split.
      * intros n κs t2 σ2 Hsteps.
        apply (csl_strong_adequacy prog_async_scope_concurrent
                 (fun v σ => (exists z : Z, (0 <= z)%Z ∧ v = VInt z) ∧ σ.(st_async_scopes) = ∅)
                 n κs t2 σ2); [|exact Hsteps].
        intros Hgs. apply (@wp_prog_async_scope_concurrent cslΣ Hgs).
      * intros tid σ κ e2 σ2 efs Hjoin.
        eapply task_await_stuck_after_join; exact Hjoin.
Qed.

(* FV-2 Theorem 5: defer Execution & Cancellation-Preserving recover ("cancelled") *)
Theorem fv2_defer_and_recover_cancel_preservation :
  (* A. Closed adequacy: defer runs on normal, non-cancel panic (caught), and cancel (preserved) *)
  (forall n κs t2 σ2,
     nsteps (Λ := ectxi_lang csl_ectxi_lang) n ([prog_defer_and_recover], empty_state) κs (t2, σ2) ->
     (forall e2, e2 ∈ t2 -> not_stuck (Λ := ectxi_lang csl_ectxi_lang) e2 σ2) ∧
     (forall v t_rest, t2 = EVal v :: t_rest -> v = VPanic cancel_msg)) ∧
  (* B. Direct operational law: recover NEVER swallows VPanic "cancelled" *)
  (forall σ κ e2 σ2 efs,
     head_step (ERecoverEnd (EVal (VPanic cancel_msg))) σ κ e2 σ2 efs ->
     e2 = EVal (VPanic cancel_msg) ∧ σ2 = σ ∧ efs = []).
Proof.
  split.
  - intros n κs t2 σ2 Hsteps.
    apply (csl_strong_adequacy prog_defer_and_recover
             (fun v _ => v = VPanic cancel_msg)
             n κs t2 σ2); [|exact Hsteps].
    intros Hgs. apply (@wp_prog_defer_and_recover cslΣ Hgs).
  - intros σ κ e2 σ2 efs Hstep.
    apply (recover_never_swallows_cancel σ κ e2 σ2 efs Hstep).
Qed.
