(** FV-2: Iris 4.5.0 Concurrent Separation Logic (CSL) Rules for KeelCSL.

    Establishes the Iris ghost-state model (`cslGS Σ`), state interpretation
    (`csl_state_interp`), persistent CSL invariants (`is_atomic`, `is_mutex`,
    `is_chan`, `sched_inv`), and weakest-precondition lifting rules for:
    - Atomic[Int|Bool] linearizable operations (new, load, fetch_add)
    - Mutex[S: Sendable] + scoped MutexGuard[S] (mutual exclusion, Sendable
      invariant transfer, exclusive guard read/write, normal unlock & panic
      poisoning, plus Law 3 scope-stack tracking)
    - Channel[T: Sendable] bounded FIFO ownership transfer & monotonic close
    - Task[T: Sendable] + async.scope LIFO cancellation (real Iris thread fork)
    - defer (normal + panic/cancel cleanup) & cancellation-preserving recover. *)

From stdpp Require Import binders strings gmap list.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From iris.program_logic Require Import weakestpre ectxi_language ectx_lifting.
From KeelProofs.fv2 Require Import csl_lang csl_cancel.
Import KeelCSL.

(* -------------------------------------------------------------------------- *)
(* Pure well-formedness invariants of machine state                           *)
(* -------------------------------------------------------------------------- *)

Definition scope_wf (sc : gmap loc nat) : Prop :=
  forall l n, sc !! l = Some n -> (0 < n)%nat.

Definition tasks_wf (next_tid : task_id) (tasks : gmap task_id task_state) : Prop :=
  forall tid, (next_tid <= tid)%nat -> tasks !! tid = None.

Definition scopes_wf
    (next_sid : scope_id)
    (asc : gmap scope_id (list task_id))
    (next_tid : task_id) : Prop :=
  (forall sid, (next_sid <= sid)%nat -> asc !! sid = None) ∧
  (forall sid kids, asc !! sid = Some kids ->
    NoDup kids ∧ (forall tid, tid ∈ kids -> (tid < next_tid)%nat)).

Definition treg_wf (treg : gmap task_id unit) (tasks : gmap task_id task_state) : Prop :=
  forall tid, treg !! tid = Some () ->
    tasks !! tid = Some TRunning ∨ tasks !! tid = Some TCancelled.

Lemma empty_scope_wf : scope_wf ∅.
Proof. intros l n H. rewrite lookup_empty in H. discriminate. Qed.

Lemma empty_tasks_wf : tasks_wf 0 ∅.
Proof. intros tid _. apply lookup_empty. Qed.

Lemma empty_scopes_wf : scopes_wf 0 ∅ 0.
Proof.
  split.
  - intros sid _. apply lookup_empty.
  - intros sid kids H. rewrite lookup_empty in H. discriminate.
Qed.

Lemma empty_treg_wf : treg_wf ∅ ∅.
Proof. intros tid H. rewrite lookup_empty in H. discriminate. Qed.

Lemma tasks_wf_insert_fresh next_tid tasks ts :
  tasks_wf next_tid tasks ->
  tasks_wf (S next_tid) (<[next_tid := ts]> tasks).
Proof.
  intros Hwf tid Hge.
  rewrite lookup_insert_ne; [|lia].
  apply Hwf. lia.
Qed.

Lemma tasks_wf_update next_tid tasks tid ts :
  tasks_wf next_tid tasks ->
  is_Some (tasks !! tid) ->
  tasks_wf next_tid (<[tid := ts]> tasks).
Proof.
  intros Hwf [old Hlk] k Hge.
  destruct (decide (k = tid)) as [->|Hne].
  - exfalso. pose proof (Hwf tid Hge) as Hn. rewrite Hlk in Hn. discriminate.
  - rewrite lookup_insert_ne //; apply Hwf; exact Hge.
Qed.

Lemma scopes_wf_enter next_sid asc next_tid :
  scopes_wf next_sid asc next_tid ->
  scopes_wf (S next_sid) (<[next_sid := []]> asc) next_tid.
Proof.
  intros [H1 H2]. split.
  - intros sid Hge. rewrite lookup_insert_ne; [apply H1; lia | lia].
  - intros sid kids Hlk.
    destruct (decide (sid = next_sid)) as [->|Hne].
    + rewrite lookup_insert_eq in Hlk. injection Hlk as <-.
      split; [constructor | intros tid Hin; inversion Hin].
    + rewrite lookup_insert_ne in Hlk; [|done]. exact (H2 sid kids Hlk).
Qed.

Lemma scopes_wf_spawn next_sid asc next_tid sid kids :
  scopes_wf next_sid asc next_tid ->
  asc !! sid = Some kids ->
  scopes_wf next_sid (<[sid := next_tid :: kids]> asc) (S next_tid).
Proof.
  intros [H1 H2] Hlk. split.
  - intros s Hge.
    destruct (decide (s = sid)) as [->|Hne].
    + exfalso. pose proof (H1 sid Hge) as Hn. rewrite Hlk in Hn. discriminate.
    + rewrite lookup_insert_ne; [apply H1; exact Hge | done].
  - intros s ks Hs.
    destruct (decide (s = sid)) as [->|Hne].
    + rewrite lookup_insert_eq in Hs. injection Hs as <-.
      destruct (H2 sid kids Hlk) as [Hnd Hlt].
      split.
      * constructor; [|exact Hnd].
        intros Hin. specialize (Hlt next_tid Hin). lia.
      * intros t Ht. apply elem_of_cons in Ht as [->|Ht]; [lia|].
        specialize (Hlt t Ht). lia.
    + rewrite lookup_insert_ne in Hs; [|done].
      destruct (H2 s ks Hs) as [Hnd Hlt].
      split; [exact Hnd|]. intros t Ht. specialize (Hlt t Ht). lia.
Qed.

Lemma scopes_wf_delete next_sid asc next_tid sid :
  scopes_wf next_sid asc next_tid ->
  scopes_wf next_sid (delete sid asc) next_tid.
Proof.
  intros [H1 H2]. split.
  - intros s Hge. destruct (decide (s = sid)) as [->|Hne].
    + apply lookup_delete_eq.
    + rewrite lookup_delete_ne; [apply H1; exact Hge | done].
  - intros s ks Hs. destruct (decide (s = sid)) as [->|Hne].
    + rewrite lookup_delete_eq in Hs. discriminate.
    + rewrite lookup_delete_ne in Hs; [exact (H2 s ks Hs) | done].
Qed.

Lemma tasks_wf_cancel next_tid tasks kids log tasks' log' :
  tasks_wf next_tid tasks ->
  NoDup kids ->
  cancel_tasks_lifo kids tasks log = (tasks', log') ->
  tasks_wf next_tid tasks'.
Proof.
  intros Hwf Hnd Hrec tid Hge.
  pose proof (cancel_tasks_lifo_spec kids tasks log Hnd) as Hspec.
  rewrite Hrec in Hspec.
  destruct Hspec as (_ & _ & Hunch & _ & _).
  destruct (decide (tid ∈ kids)) as [Hin|Hni].
  - pose proof (Hwf tid Hge) as Hnone.
    clear Hunch. revert tasks log tasks' log' Hwf Hrec Hnone.
    induction kids as [|t rest IH]; intros tasks log tasks' log' Hwf Hrec Hnone.
    + simpl in Hrec. inversion Hrec; subst; exact Hnone.
    + apply NoDup_cons in Hnd as [Hnt Hndr].
      simpl in Hrec.
      destruct (tasks !! t) as [ts|] eqn:Ht.
      * destruct ts.
        -- apply elem_of_cons in Hin as [->|Hinr]; [rewrite Ht in Hnone; discriminate|].
           eapply IH; [exact Hndr | exact Hinr | | exact Hrec |].
           ++ apply tasks_wf_update; [exact Hwf | eauto].
           ++ rewrite lookup_insert_ne; [exact Hnone | intros ->; rewrite Ht in Hnone; discriminate].
        -- apply elem_of_cons in Hin as [->|Hinr]; [rewrite Ht in Hnone; discriminate | eapply IH; eauto].
        -- apply elem_of_cons in Hin as [->|Hinr]; [rewrite Ht in Hnone; discriminate | eapply IH; eauto].
        -- apply elem_of_cons in Hin as [->|Hinr]; [rewrite Ht in Hnone; discriminate | eapply IH; eauto].
        -- apply elem_of_cons in Hin as [->|Hinr]; [rewrite Ht in Hnone; discriminate | eapply IH; eauto].
      * apply elem_of_cons in Hin as [->|Hinr].
        -- pose proof (cancel_tasks_lifo_spec rest tasks log Hndr) as Hs2.
           rewrite Hrec in Hs2. destruct Hs2 as (_ & _ & Hu2 & _ & _).
           rewrite (Hu2 t Hnt). exact Hnone.
        -- eapply IH; eauto.
  - rewrite (Hunch tid Hni). apply Hwf. exact Hge.
Qed.

Lemma treg_wf_cancel treg tasks kids log tasks' log' :
  treg_wf treg tasks ->
  NoDup kids ->
  cancel_tasks_lifo kids tasks log = (tasks', log') ->
  treg_wf treg tasks'.
Proof.
  intros Htr Hnd Hrec tid Hlk.
  pose proof (cancel_tasks_lifo_spec kids tasks log Hnd) as Hspec.
  rewrite Hrec in Hspec.
  destruct Hspec as (_ & Hbec & Hunch & Hnonrun & _).
  destruct (Htr tid Hlk) as [Hrun|Hcan].
  - destruct (decide (tid ∈ kids)) as [Hin|Hni].
    + right. exact (Hbec tid Hin Hrun).
    + left. rewrite (Hunch tid Hni). exact Hrun.
  - right. eapply Hnonrun; [exact Hcan | discriminate].
Qed.

Lemma treg_wf_delete treg tasks tid ts :
  treg_wf treg tasks ->
  treg_wf (delete tid treg) (<[tid := ts]> tasks).
Proof.
  intros Htr k Hlk.
  destruct (decide (k = tid)) as [->|Hne].
  - rewrite lookup_delete_eq in Hlk. discriminate.
  - rewrite lookup_delete_ne in Hlk; [|done].
    rewrite !lookup_insert_ne //; exact (Htr k Hlk).
Qed.

(* -------------------------------------------------------------------------- *)
(* Iris Ghost State & State Interpretation                                    *)
(* -------------------------------------------------------------------------- *)

Class cslGpreS Σ := CslGpreS {
  cslGpreS_inv :: invGpreS Σ;
  cslGpreS_heap :: ghost_mapG Σ loc heap_obj;
  cslGpreS_mval :: ghost_mapG Σ loc val;
  cslGpreS_treg :: ghost_mapG Σ task_id unit;
  cslGpreS_scopes :: ghost_varG Σ (gmap loc nat);
  cslGpreS_tasks :: ghost_varG Σ (gmap task_id task_state);
  cslGpreS_async :: ghost_varG Σ (gmap scope_id (list task_id));
  cslGpreS_cancel :: ghost_varG Σ (list task_id);
}.

Definition cslΣ : gFunctors :=
  #[ invΣ;
     ghost_mapΣ loc heap_obj;
     ghost_mapΣ loc val;
     ghost_mapΣ task_id unit;
     ghost_varΣ (gmap loc nat);
     ghost_varΣ (gmap task_id task_state);
     ghost_varΣ (gmap scope_id (list task_id));
     ghost_varΣ (list task_id) ].

Global Instance subG_cslGpreS Σ : subG cslΣ Σ -> cslGpreS Σ.
Proof. solve_inG. Qed.

Class cslGS Σ := CslGS {
  csl_invGS :: invGS Σ;
  csl_heapG :: ghost_mapG Σ loc heap_obj;
  csl_mvalG :: ghost_mapG Σ loc val;
  csl_tregG :: ghost_mapG Σ task_id unit;
  csl_scopesG :: ghost_varG Σ (gmap loc nat);
  csl_tasksG :: ghost_varG Σ (gmap task_id task_state);
  csl_asyncG :: ghost_varG Σ (gmap scope_id (list task_id));
  csl_cancelG :: ghost_varG Σ (list task_id);
  csl_heap_name : gname;
  csl_mval_name : gname;
  csl_treg_name : gname;
  csl_scopes_name : gname;
  csl_tasks_name : gname;
  csl_async_name : gname;
  csl_cancel_name : gname;
}.

Definition csl_state_interp `{!cslGS Σ} (σ : state) : iProp Σ :=
  ∃ (mvals : gmap loc val) (treg : gmap task_id unit),
    ghost_map_auth csl_heap_name 1 σ.(st_heap) ∗
    ghost_map_auth csl_mval_name 1 mvals ∗
    ghost_map_auth csl_treg_name 1 treg ∗
    ⌜forall l, σ.(st_heap) !! l = None -> mvals !! l = None⌝ ∗
    ⌜treg_wf treg σ.(st_tasks)⌝ ∗
    ghost_var csl_scopes_name (1/2) σ.(st_scopes) ∗
    ghost_var csl_tasks_name (1/2) σ.(st_tasks) ∗
    ghost_var csl_async_name (1/2) σ.(st_async_scopes) ∗
    ghost_var csl_cancel_name (1/2) σ.(st_cancel_log) ∗
    ⌜scope_wf σ.(st_scopes)⌝ ∗
    ⌜tasks_wf σ.(st_next_tid) σ.(st_tasks)⌝ ∗
    ⌜scopes_wf σ.(st_next_sid) σ.(st_async_scopes) σ.(st_next_tid)⌝.

Global Instance cslGS_irisGS `{!cslGS Σ} : irisGS (ectxi_lang csl_ectxi_lang) Σ := {
  iris_invGS := csl_invGS;
  state_interp σ _ _ _ := csl_state_interp σ;
  fork_post _ := True%I;
  num_laters_per_step _ := 0%nat;
  state_interp_mono _ _ _ _ := fupd_intro _ _;
}.

Global Instance csl_wp `{!cslGS Σ} : Wp (iProp Σ) expr val stuckness :=
  @wp' HasLc (ectxi_lang csl_ectxi_lang) Σ _.

Global Instance val_inhabited : Inhabited val := populate VUnit.
Global Instance mutex_state_inhabited : Inhabited mutex_state := populate (MUnlocked VUnit).

Global Instance csl_into_val v : @IntoVal (ectxi_lang csl_ectxi_lang) (EVal v) v.
Proof. done. Qed.

Notation "l ↦c ho" := (ghost_map_elem csl_heap_name l (DfracOwn 1) ho)
  (at level 20, format "l  ↦c  ho") : bi_scope.

Notation "l ↪m{ q } v" := (ghost_map_elem csl_mval_name l (DfracOwn q) v)
  (at level 20, format "l  ↪m{ q }  v") : bi_scope.

Notation "tid ↪t ()" := (ghost_map_elem csl_treg_name tid (DfracOwn 1) ())
  (at level 20, format "tid  ↪t  ()") : bi_scope.

(* -------------------------------------------------------------------------- *)
(* CSL Invariants for Atomic, Mutex, Channel, and Scope/Scheduler             *)
(* -------------------------------------------------------------------------- *)

Section CSLRules.
  Context `{!cslGS Σ}.

  Definition is_atomic (N : namespace) (l : loc) (P : val -> iProp Σ) : iProp Σ :=
    inv N (∃ v, l ↦c HOAtomic v ∗ P v).

  Definition is_mutex (N : namespace) (l : loc) (R : val -> iProp Σ) : iProp Σ :=
    inv N (∃ ms, l ↦c HOMutex ms ∗
      match ms with
      | MUnlocked v => l ↪m{1} v ∗ R v
      | MLocked v => l ↪m{1/2} v
      | MPoisoned v => l ↪m{1} v
      end).

  Definition is_chan (N : namespace) (l : loc) (cap : nat) (Ψ : val -> iProp Σ) : iProp Σ :=
    inv N (∃ buf closed, l ↦c HOChan cap buf closed ∗
             ⌜(length buf <= cap)%nat⌝ ∗
             [∗ list] v ∈ buf, Ψ v).

  Definition sched_inv (Nsch : namespace) : iProp Σ :=
    inv Nsch (∃ (tasks : gmap task_id task_state) (log : list task_id),
      ghost_var csl_tasks_name (1/2) tasks ∗
      ghost_var csl_cancel_name (1/2) log).

  Global Instance is_atomic_persistent N l P : Persistent (is_atomic N l P) := _.
  Global Instance is_mutex_persistent N l R : Persistent (is_mutex N l R) := _.
  Global Instance is_chan_persistent N l cap Ψ : Persistent (is_chan N l cap Ψ) := _.
  Global Instance sched_inv_persistent Nsch : Persistent (sched_inv Nsch) := _.

  Lemma fresh_loc_exists (h : gmap loc heap_obj) : exists l, h !! l = None.
  Proof. exists (fresh (dom h)). apply not_elem_of_dom, is_fresh. Qed.

  Lemma qp_one_plus_half_invalid : ¬ ✓ (DfracOwn 1 ⋅ DfracOwn (1/2)).
  Proof.
    intros Hval. rewrite dfrac_op_own in Hval.
    apply dfrac_valid_own in Hval.
    apply Qp.le_ngt in Hval. apply Hval. rewrite Qp.add_comm. apply Qp.lt_add_r.
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Core & Unwinding Rules (Let, Panic, Await, Defer, Recover)               *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_let_val E x v e2 Φ :
    is_panic v = false ->
    ▷ WP subst' x v e2 @ E {{ Φ }} -∗
    WP ELet x (EVal v) e2 @ E {{ Φ }}.
  Proof.
    iIntros (Hnp) "H".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. econstructor; exact Hnp.
    - iIntros "!>" (e2' σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; [|discriminate Hnp].
      iModIntro. iFrame. done.
  Qed.

  Lemma wp_let_panic E x msg e2 Φ :
    ▷ Φ (VPanic msg) -∗
    WP ELet x (EVal (VPanic msg)) e2 @ E {{ Φ }}.
  Proof.
    iIntros "H".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. apply StepLetPanic.
    - iIntros "!>" (e2' σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; [discriminate|].
      iModIntro. iFrame. iSplitL "H"; [iApply wp_value; done | done].
  Qed.

  Lemma wp_panic E msg Φ :
    ▷ Φ (VPanic msg) -∗
    WP EPanic msg @ E {{ Φ }}.
  Proof.
    iIntros "H".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor.
    - iIntros "!>" (e2' σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      iModIntro. iFrame. iSplitL "H"; [iApply wp_value; done | done].
  Qed.

  Lemma wp_await E v :
    is_panic v = false ->
    ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) -∗
    WP EAwait (EVal v) @ E {{ r, ⌜r = v⌝ ∗ ghost_var csl_scopes_name (1/2) (∅ : gmap loc nat) }}.
  Proof.
    iIntros (Hnp) "Hsc".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hrest)".
    iDestruct (ghost_var_agree with "Hsc_s Hsc") as %Hemp.
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor; [exact Hnp | exact Hemp].
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; [|discriminate Hnp].
      iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hrest".
      { iExists mv, tr. iFrame. done. }
      iSplitL "Hsc"; [iApply wp_value; iFrame; done | done].
  Qed.

  Lemma wp_defer E cleanup body Φ :
    WP body @ E {{ v,
      if is_panic v then
        match v with
        | VPanic msg =>
            WP cleanup @ E {{ cv,
              match cv with
              | VPanic msg2 => Φ (VPanic msg2)
              | _ => Φ (VPanic msg)
              end }}
        | _ => False
        end
      else
        WP cleanup @ E {{ cv,
          match cv with
          | VPanic msg2 => Φ (VPanic msg2)
          | _ => Φ v
          end }}
    }} -∗
    WP EDefer cleanup body @ E {{ Φ }}.
  Proof.
    iIntros "Hbody".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor.
    - iIntros "!>" (e2' σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      iModIntro. iFrame. iSplitL "Hbody"; [|done].
      iApply (wp_bind (fill [DeferEndCtx cleanup])).
      iApply (wp_wand with "Hbody").
      iIntros (v) "Hc". simpl.
      destruct (is_panic v) eqn:Hp.
      + destruct v; try discriminate Hp.
        iApply wp_lift_base_step; [done|].
        iIntros (σ3 ns3 κ3 κs3 nt3) "Hσ3".
        iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask3".
        iSplit.
        * iPureIntro. eexists [], _, _, []. apply StepDeferEndPanic.
        * iIntros "!>" (e3 σ4 efs3 Hs3) "_".
          iMod "Hmask3" as "_".
          inversion Hs3; subst; [discriminate|].
          iModIntro. iFrame. iSplitL "Hc"; [|done].
          iApply (wp_bind (fill [DeferPropagateCtx msg])).
          iApply (wp_wand with "Hc").
          iIntros (cv) "Hpost". simpl.
          iApply wp_lift_base_step; [done|].
          iIntros (σ5 ns5 κ5 κs5 nt5) "Hσ5".
          iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask5".
          iSplit.
          -- iPureIntro. destruct cv; eexists [], _, _, []; try (apply StepDeferPropagateOk; reflexivity); apply StepDeferPropagatePanic.
          -- iIntros "!>" (e5 σ6 efs5 Hs5) "_".
             iMod "Hmask5" as "_".
             inversion Hs5; subst.
             ++ iModIntro. iFrame. iSplitL "Hpost"; [|done]. iApply wp_value.
                destruct cv; try discriminate; done.
             ++ iModIntro. iFrame. iSplitL "Hpost"; [|done]. iApply wp_value. done.
      + iApply wp_lift_base_step; [done|].
        iIntros (σ3 ns3 κ3 κs3 nt3) "Hσ3".
        iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask3".
        iSplit.
        * iPureIntro. eexists [], _, _, []. constructor. exact Hp.
        * iIntros "!>" (e3 σ4 efs3 Hs3) "_".
          iMod "Hmask3" as "_".
          inversion Hs3; subst; [|discriminate Hp].
          iModIntro. iFrame. iSplitL "Hc"; [|done].
          iApply (wp_bind (fill [DeferReturnCtx v])).
          iApply (wp_wand with "Hc").
          iIntros (cv) "Hpost". simpl.
          iApply wp_lift_base_step; [done|].
          iIntros (σ5 ns5 κ5 κs5 nt5) "Hσ5".
          iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask5".
          iSplit.
          -- iPureIntro. destruct cv; eexists [], _, _, []; try (apply StepDeferReturnOk; reflexivity); apply StepDeferReturnPanic.
          -- iIntros "!>" (e5 σ6 efs5 Hs5) "_".
             iMod "Hmask5" as "_".
             inversion Hs5; subst.
             ++ iModIntro. iFrame. iSplitL "Hpost"; [|done]. iApply wp_value.
                destruct cv; try discriminate; done.
             ++ iModIntro. iFrame. iSplitL "Hpost"; [|done]. iApply wp_value. done.
  Qed.

  Lemma wp_recover E body Φ :
    WP body @ E {{ v,
      match v with
      | VPanic msg =>
          if decide (msg = cancel_msg) then Φ (VPanic cancel_msg)
          else Φ (VErr msg)
      | _ => Φ (VOk v)
      end
    }} -∗
    WP ERecover body @ E {{ Φ }}.
  Proof.
    iIntros "Hbody".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "Hσ".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor.
    - iIntros "!>" (e2' σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      iModIntro. iFrame. iSplitL "Hbody"; [|done].
      iApply (wp_bind (fill [RecoverEndCtx])).
      iApply (wp_wand with "Hbody").
      iIntros (v) "Hpost". simpl.
      iApply wp_lift_base_step; [done|].
      iIntros (σ3 ns3 κ3 κs3 nt3) "Hσ3".
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask3".
      iSplit.
      + iPureIntro.
        destruct v; try (eexists [], _, _, []; apply StepRecoverOk; reflexivity).
        destruct (decide (msg = cancel_msg)) as [->|Hne].
        * eexists [], _, _, []. apply StepRecoverPanicCancel.
        * eexists [], _, _, []. apply StepRecoverPanicCatch; exact Hne.
      + iIntros "!>" (e3 σ4 efs3 Hs3) "_".
        iMod "Hmask3" as "_".
        inversion Hs3; subst.
        * iModIntro. iFrame. iSplitL "Hpost"; [|done]. iApply wp_value.
          destruct v; try discriminate; done.
        * iModIntro. iFrame. iSplitL "Hpost"; [|done]. iApply wp_value.
          iEval (rewrite decide_False //) in "Hpost". done.
        * iModIntro. iFrame. iSplitL "Hpost"; [|done]. iApply wp_value.
          case_decide; [done | contradiction].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Atomic[Int|Bool] CSL Rules                                               *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_atomic_new N E v (P : val -> iProp Σ) :
    ((exists z, v = VInt z) ∨ (exists b, v = VBool b)) ->
    P v -∗
    WP EAtomicNew (EVal v) @ E {{ r, ∃ l, ⌜r = VLoc l⌝ ∗ is_atomic N l P }}.
  Proof.
    iIntros (Hty) "HP".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. destruct (fresh_loc_exists σ1.(st_heap)) as [l Hfresh].
      eexists [], _, _, []. econstructor; eauto.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      iMod (ghost_map_insert l (HOAtomic v) with "Hheap") as "[Hheap Hl]"; [done|].
      iMod (inv_alloc N _ (∃ w, l ↦c HOAtomic w ∗ P w) with "[Hl HP]") as "#Hinv".
      { iNext. iExists v. iFrame. }
      iModIntro. iSplitL "Hheap Hmv Htr Hrest".
      { iExists mv, tr. iFrame. iPureIntro. split; [|exact Htrwf].
        intros k Hk. apply Hdom.
        destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
        rewrite lookup_insert_ne in Hk; [exact Hk | done]. }
      iSplitR; [|done]. iApply wp_value. iExists l. iSplit; [done | iExact "Hinv"].
  Qed.

  Lemma wp_atomic_load N E l (P : val -> iProp Σ) (Φ : val -> iProp Σ) :
    ↑N ⊆ E ->
    is_atomic N l P -∗
    (∀ v, P v -∗ P v ∗ Φ v) -∗
    WP EAtomicLoad (EVal (VLoc l)) @ E {{ Φ }}.
  Proof.
    iIntros (Hsub) "#Hinv Hupd".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iInv N as (v) "[>Hl HP]" "Hclose".
    iDestruct (ghost_map_lookup with "Hheap Hl") as %Hlk.
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor. exact Hlk.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iDestruct ("Hupd" with "HP") as "[HP HΦ]".
      iMod ("Hclose" with "[Hl HP]") as "_".
      { iNext. iExists v. iFrame. }
      iModIntro. iSplitL "Hheap Hmv Htr Hrest"; [iExists mv, tr; iFrame; done|].
      iSplitL "HΦ"; [iApply wp_value; done | done].
  Qed.

  Lemma wp_atomic_fetch_add N E l (delta : Z) (P : Z -> iProp Σ) (Φ : val -> iProp Σ) :
    ↑N ⊆ E ->
    is_atomic N l (fun v => ∃ z, ⌜v = VInt z⌝ ∗ P z) -∗
    (∀ z, P z -∗ P (z + delta)%Z ∗ Φ (VInt z)) -∗
    WP EAtomicFetchAdd (EVal (VLoc l)) (EVal (VInt delta)) @ E {{ Φ }}.
  Proof.
    iIntros (Hsub) "#Hinv Hupd".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iInv N as (v) "[>Hl HrestP]" "Hclose".
    iDestruct "HrestP" as (z) "[>%Heq HP]". subst v.
    iDestruct (ghost_map_lookup with "Hheap Hl") as %Hlk.
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor. exact Hlk.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iMod (ghost_map_update (HOAtomic (VInt (z + delta)%Z)) with "Hheap Hl") as "[Hheap Hl]".
      iDestruct ("Hupd" with "HP") as "[HP' HΦ]".
      iMod ("Hclose" with "[Hl HP']") as "_".
      { iNext. iExists (VInt (z + delta)%Z). iFrame "Hl". iExists (z + delta)%Z. iFrame. done. }
      iModIntro. iSplitL "Hheap Hmv Htr Hrest".
      { iExists mv, tr. iFrame. iPureIntro. split; [|exact Htrwf].
        intros k Hk. apply Hdom.
        destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
        rewrite lookup_insert_ne in Hk; [exact Hk | done]. }
      iSplitL "HΦ"; [iApply wp_value; done | done].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Mutex[S: Sendable] + scoped MutexGuard[S] + Poisoning Rules              *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_mutex_new N E v (R : val -> iProp Σ) :
    is_panic v = false ->
    R v -∗
    WP EMutexNew (EVal v) @ E {{ r, ∃ l, ⌜r = VLoc l⌝ ∗ is_mutex N l R }}.
  Proof.
    iIntros (Hnp) "HR".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. destruct (fresh_loc_exists σ1.(st_heap)) as [l Hfresh].
      eexists [], _, _, []. econstructor; eauto.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      assert (Hmv_none : mv !! l = None) by (apply Hdom; assumption).
      iMod (ghost_map_insert l (HOMutex (MUnlocked v)) with "Hheap") as "[Hheap Hl]"; [done|].
      iMod (ghost_map_insert l v with "Hmv") as "[Hmv Hmv_el]"; [exact Hmv_none|].
      iMod (inv_alloc N _ (∃ ms, l ↦c HOMutex ms ∗
        match ms with
        | MUnlocked w => l ↪m{1} w ∗ R w
        | MLocked w => l ↪m{1/2} w
        | MPoisoned w => l ↪m{1} w
        end) with "[Hl Hmv_el HR]") as "#Hinv".
      { iNext. iExists (MUnlocked v). iFrame. }
      iModIntro. iSplitL "Hheap Hmv Htr Hrest".
      { iExists (<[l := v]> mv), tr. iFrame. iPureIntro. split; [|exact Htrwf].
        intros k Hk.
        destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
        rewrite lookup_insert_ne in Hk; [|done].
        rewrite lookup_insert_ne; [apply Hdom; exact Hk | done]. }
      iSplitR; [|done]. iApply wp_value. iExists l. iSplit; [done | iExact "Hinv"].
  Qed.

  Lemma wp_guard_get N E l cur (R : val -> iProp Σ) (sc : gmap loc nat) :
    ↑N ⊆ E ->
    sc !! l ≠ None ->
    is_mutex N l R -∗
    l ↪m{1/2} cur -∗
    ghost_var csl_scopes_name (1/2) sc -∗
    WP EGuardGet (EVal (VGuard l)) @ E {{ r,
      ⌜r = cur⌝ ∗ l ↪m{1/2} cur ∗ ghost_var csl_scopes_name (1/2) sc
    }}.
  Proof.
    iIntros (Hsub Hin) "#Hinv Hmv Hsc".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv_a & Htr & %Hdom & %Htrwf & Hsc_s & Hrest)".
    iDestruct (ghost_var_agree with "Hsc_s Hsc") as %Hsc_eq.
    iInv N as (ms) "[>Hl Hms]" "Hclose".
    destruct ms as [v|v|v].
    - iDestruct "Hms" as "[>Hmv1 _]".
      iDestruct (ghost_map_elem_valid_2 with "Hmv1 Hmv") as %[Hval _].
      exfalso. exact (qp_one_plus_half_invalid Hval).
    - iDestruct "Hms" as ">Hmv2".
      iDestruct (ghost_map_elem_agree with "Hmv2 Hmv") as %->.
      iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
      iSplit.
      + iPureIntro. eexists [], _, _, []. eapply StepGuardGet; [exact Hhlk | rewrite Hsc_eq; exact Hin].
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hmask" as "_".
        inversion Hstep; subst; simplify_eq.
        iMod ("Hclose" with "[Hl Hmv2]") as "_".
        { iNext. iExists (MLocked cur). iFrame. }
        iModIntro. iSplitL "Hheap Hmv_a Htr Hsc_s Hrest"; [iExists mv, tr; iFrame; done|].
        iSplitL "Hmv Hsc"; [iApply wp_value; iFrame; done | done].
    - iDestruct "Hms" as ">Hmv1".
      iDestruct (ghost_map_elem_valid_2 with "Hmv1 Hmv") as %[Hval _].
      exfalso. exact (qp_one_plus_half_invalid Hval).
  Qed.

  Lemma wp_guard_set N E l cur newv (R : val -> iProp Σ) (sc : gmap loc nat) :
    ↑N ⊆ E ->
    is_panic newv = false ->
    sc !! l ≠ None ->
    is_mutex N l R -∗
    l ↪m{1/2} cur -∗
    ghost_var csl_scopes_name (1/2) sc -∗
    WP EGuardSet (EVal (VGuard l)) (EVal newv) @ E {{ r,
      ⌜r = VUnit⌝ ∗ l ↪m{1/2} newv ∗ ghost_var csl_scopes_name (1/2) sc
    }}.
  Proof.
    iIntros (Hsub Hnp Hin) "#Hinv Hmv Hsc".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv_a & Htr & %Hdom & %Htrwf & Hsc_s & Hrest)".
    iDestruct (ghost_var_agree with "Hsc_s Hsc") as %Hsc_eq.
    iInv N as (ms) "[>Hl Hms]" "Hclose".
    destruct ms as [v|v|v].
    - iDestruct "Hms" as "[>Hmv1 _]".
      iDestruct (ghost_map_elem_valid_2 with "Hmv1 Hmv") as %[Hval _].
      exfalso. exact (qp_one_plus_half_invalid Hval).
    - iDestruct "Hms" as ">Hmv2".
      iDestruct (ghost_map_elem_agree with "Hmv2 Hmv") as %->.
      iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
      iSplit.
      + iPureIntro. eexists [], _, _, []. eapply StepGuardSet; [exact Hnp | exact Hhlk | rewrite Hsc_eq; exact Hin].
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hmask" as "_".
        inversion Hstep; subst; simplify_eq.
        iMod (ghost_map_update (HOMutex (MLocked newv)) with "Hheap Hl") as "[Hheap Hl]".
        iCombine "Hmv2 Hmv" as "Hmv1".
        iMod (ghost_map_update newv with "Hmv_a Hmv1") as "[Hmv_a Hmv1]".
        iDestruct "Hmv1" as "[Hmv2 Hmv]".
        iMod ("Hclose" with "[Hl Hmv2]") as "_".
        { iNext. iExists (MLocked newv). iFrame. }
        iModIntro. iSplitL "Hheap Hmv_a Htr Hsc_s Hrest".
        { iExists (<[l := newv]> mv), tr. iFrame. iPureIntro. split; [|exact Htrwf].
          intros k Hk.
          destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
          rewrite lookup_insert_ne in Hk; [|done].
          rewrite lookup_insert_ne; [apply Hdom; exact Hk | done]. }
        iSplitL "Hmv Hsc"; [iApply wp_value; iFrame; done | done].
    - iDestruct "Hms" as ">Hmv1".
      iDestruct (ghost_map_elem_valid_2 with "Hmv1 Hmv") as %[Hval _].
      exfalso. exact (qp_one_plus_half_invalid Hval).
  Qed.

  Lemma wp_with_lock N E l x body (R : val -> iProp Σ) (sc : gmap loc nat) Φ :
    ↑N ⊆ E ->
    is_mutex N l R -∗
    ghost_var csl_scopes_name (1/2) sc -∗
    (∀ v, R v -∗ l ↪m{1/2} v -∗ ghost_var csl_scopes_name (1/2) (scope_inc l sc) -∗
      WP subst' x (VGuard l) body @ E {{ res,
        ghost_var csl_scopes_name (1/2) (scope_inc l sc) ∗
        (∃ cur, l ↪m{1/2} cur ∗
          (if is_panic res then Φ res else R cur ∗ Φ res))
      }}) -∗
    WP EWithLock (EVal (VLoc l)) x body @ E {{ res,
      ghost_var csl_scopes_name (1/2) sc ∗
      (Φ res ∨ ⌜res = VPanic "mutex poisoned"⌝)
    }}.
  Proof.
    iIntros (Hsub) "#Hinv Hsc Hbody".
    iLöb as "IH".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv_a & Htr & %Hdom & %Htrwf & Hsc_s & Hta & Has & Hca & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_var_agree with "Hsc_s Hsc") as %<-.
    iInv N as (ms) "[>Hl Hms]" "Hclose".
    destruct ms as [v|v|v].
    - iDestruct "Hms" as "[>Hmv1 HR]".
      iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
      iSplit.
      + iPureIntro. eexists [], _, _, []. constructor. exact Hhlk.
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hmask" as "_".
        inversion Hstep; subst; simplify_eq.
        iMod (ghost_map_update (HOMutex (MLocked v)) with "Hheap Hl") as "[Hheap Hl]".
        iDestruct "Hmv1" as "[Hmv_inv Hmv_usr]".
        iMod (ghost_var_update_2 (scope_inc l σ1.(st_scopes)) with "Hsc_s Hsc")
          as "[Hsc_s Hsc]"; [apply Qp.half_half|].
        iMod ("Hclose" with "[Hl Hmv_inv]") as "_".
        { iNext. iExists (MLocked v). iFrame. }
        iModIntro.
        iSplitL "Hheap Hmv_a Htr Hsc_s Hta Has Hca".
        { iExists mv, tr. iFrame. iPureIntro.
          split; [intros k Hk; destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate | rewrite lookup_insert_ne in Hk; [apply Hdom; exact Hk | done]]|].
          split; [exact Htrwf|].
          split; [intros l0 n Hlk0; eapply scope_pos_inc; [exact Hswf | exact Hlk0]|].
          split; [exact Htwf | exact Haswf]. }
        iSplitL "HR Hmv_usr Hsc Hbody"; [|done].
        iApply (wp_bind (fill [WithLockEndCtx l])).
        iSpecialize ("Hbody" with "HR Hmv_usr Hsc").
        iApply (wp_wand with "Hbody").
        iIntros (res) "(Hsc & %cur & Hmv_usr & Hres)". simpl.
        iApply wp_lift_base_step; [done|].
        iIntros (σ3 ns3 κ3 κs3 nt3)
          "(%mv3 & %tr3 & Hheap3 & Hmv_a3 & Htr3 & %Hdom3 & %Htrwf3 & Hsc_s3 & Hta3 & Has3 & Hca3 & %Hswf3 & %Htwf3 & %Haswf3)".
        iDestruct (ghost_var_agree with "Hsc_s3 Hsc") as %Hsc_eq.
        assert (Hin_sc : σ3.(st_scopes) !! l ≠ None).
        { rewrite Hsc_eq. unfold scope_inc. destruct (σ1.(st_scopes) !! l);
            rewrite lookup_insert_eq; discriminate. }
        iInv N as (ms3) "[>Hl3 Hms3]" "Hclose3".
        destruct ms3 as [w|w|w].
        * iDestruct "Hms3" as "[>Hmv1 _]".
          iDestruct (ghost_map_elem_valid_2 with "Hmv1 Hmv_usr") as %[Hval _].
          exfalso. exact (qp_one_plus_half_invalid Hval).
        * iDestruct "Hms3" as ">Hmv_inv3".
          iDestruct (ghost_map_elem_agree with "Hmv_inv3 Hmv_usr") as %->.
          iDestruct (ghost_map_lookup with "Hheap3 Hl3") as %Hhlk3.
          iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask3".
          iSplit.
          -- iPureIntro. destruct res; eexists [], _, _, [];
               try (eapply StepWithLockEndOk; [reflexivity | exact Hhlk3 | exact Hin_sc]).
             eapply StepWithLockEndPanic; [exact Hhlk3 | exact Hin_sc].
          -- iIntros "!>" (e4 σ4 efs4 Hs4) "_".
             iMod "Hmask3" as "_".
             iCombine "Hmv_inv3 Hmv_usr" as "Hmv_full".
             assert (Hdec_eq : scope_dec l σ3.(st_scopes) = σ1.(st_scopes)).
             { rewrite Hsc_eq. apply scope_dec_inc. exact Hswf. }
             inversion Hs4; subst; simplify_eq.
             ++ rewrite H1. iDestruct "Hres" as "[HRcur HΦ]".
                iMod (ghost_map_update (HOMutex (MUnlocked cur)) with "Hheap3 Hl3") as "[Hheap3 Hl3]".
                iMod (ghost_var_update_2 σ1.(st_scopes) with "Hsc_s3 Hsc")
                  as "[Hsc_s3 Hsc]"; [apply Qp.half_half|].
                iMod ("Hclose3" with "[Hl3 Hmv_full HRcur]") as "_".
                { iNext. iExists (MUnlocked cur). iFrame. }
                iModIntro. rewrite Hdec_eq.
                iSplitL "Hheap3 Hmv_a3 Htr3 Hsc_s3 Hta3 Has3 Hca3".
                { iExists mv3, tr3. iFrame. iPureIntro.
                  split; [intros k Hk; destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate | rewrite lookup_insert_ne in Hk; [apply Hdom3; exact Hk | done]]|].
                  split; [exact Htrwf3|]. split; [exact Hswf|]. split; [exact Htwf3 | exact Haswf3]. }
                iSplitL "Hsc HΦ"; [|done]. iApply wp_value. iFrame "Hsc". iLeft. iExact "HΦ".
             ++ simpl.
                iMod (ghost_map_update (HOMutex (MPoisoned cur)) with "Hheap3 Hl3") as "[Hheap3 Hl3]".
                iMod (ghost_var_update_2 σ1.(st_scopes) with "Hsc_s3 Hsc")
                  as "[Hsc_s3 Hsc]"; [apply Qp.half_half|].
                iMod ("Hclose3" with "[Hl3 Hmv_full]") as "_".
                { iNext. iExists (MPoisoned cur). iFrame. }
                iModIntro. rewrite Hdec_eq.
                iSplitL "Hheap3 Hmv_a3 Htr3 Hsc_s3 Hta3 Has3 Hca3".
                { iExists mv3, tr3. iFrame. iPureIntro.
                  split; [intros k Hk; destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate | rewrite lookup_insert_ne in Hk; [apply Hdom3; exact Hk | done]]|].
                  split; [exact Htrwf3|]. split; [exact Hswf|]. split; [exact Htwf3 | exact Haswf3]. }
                iSplitL "Hsc Hres"; [|done]. iApply wp_value. iFrame "Hsc". iLeft. iExact "Hres".
        * iDestruct "Hms3" as ">Hmv1".
          iDestruct (ghost_map_elem_valid_2 with "Hmv1 Hmv_usr") as %[Hval _].
          exfalso. exact (qp_one_plus_half_invalid Hval).
    - iDestruct "Hms" as ">Hmv2".
      iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
      iSplit.
      + iPureIntro. eexists [], _, _, []. apply StepWithLockWait with (v := v). exact Hhlk.
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hmask" as "_".
        inversion Hstep; subst; simplify_eq.
        iMod ("Hclose" with "[Hl Hmv2]") as "_".
        { iNext. iExists (MLocked v). iFrame. }
        iModIntro. iSplitL "Hheap Hmv_a Htr Hsc_s Hta Has Hca".
        { iExists mv, tr. iFrame. done. }
        iSplitL "Hsc Hbody IH"; [iApply ("IH" with "Hsc Hbody") | done].
    - iDestruct "Hms" as ">Hmv1".
      iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
      iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
      iSplit.
      + iPureIntro. eexists [], _, _, []. apply StepWithLockPoisoned with (v := v). exact Hhlk.
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hmask" as "_".
        inversion Hstep; subst; simplify_eq.
        iMod ("Hclose" with "[Hl Hmv1]") as "_".
        { iNext. iExists (MPoisoned v). iFrame. }
        iModIntro. iSplitL "Hheap Hmv_a Htr Hsc_s Hta Has Hca".
        { iExists mv, tr. iFrame. done. }
        iSplitL "Hsc"; [iApply wp_value; iFrame; iRight; done | done].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* Channel[T: Sendable] CSL Rules (Bounded FIFO + Monotonic Close)          *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_chan_new N E (zcap : Z) (Ψ : val -> iProp Σ) :
    (0 < zcap)%Z ->
    ⊢ WP EChanNew (EVal (VInt zcap)) @ E {{ r,
        ∃ l, ⌜r = VLoc l⌝ ∗ is_chan N l (Z.to_nat zcap) Ψ }}.
  Proof.
    iIntros (Hpos).
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. destruct (fresh_loc_exists σ1.(st_heap)) as [l Hfresh].
      eexists [], _, _, []. econstructor; eauto.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      iMod (ghost_map_insert l (HOChan (Z.to_nat zcap) [] false) with "Hheap")
        as "[Hheap Hl]"; [done|].
      iMod (inv_alloc N _ (∃ buf closed, l ↦c HOChan (Z.to_nat zcap) buf closed ∗
                             ⌜(length buf <= Z.to_nat zcap)%nat⌝ ∗
                             [∗ list] v ∈ buf, Ψ v) with "[Hl]") as "#Hinv".
      { iNext. iExists [], false. iFrame. simpl. iPureIntro. lia. }
      iModIntro. iSplitL "Hheap Hmv Htr Hrest".
      { iExists mv, tr. iFrame. iPureIntro. split; [|exact Htrwf].
        intros k Hk.
        destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
        rewrite lookup_insert_ne in Hk; [apply Hdom; exact Hk | done]. }
      iSplitR; [|done]. iApply wp_value. iExists l. iSplit; [done | iExact "Hinv"].
  Qed.

  Lemma wp_chan_send N E l cap (Ψ : val -> iProp Σ) v :
    ↑N ⊆ E ->
    is_panic v = false ->
    is_chan N l cap Ψ -∗
    Ψ v -∗
    WP EChanSend (EVal (VLoc l)) (EVal v) @ E {{ r,
      ⌜r = VOk VUnit⌝ ∨ (⌜r = VErr "closed"⌝ ∗ Ψ v)
    }}.
  Proof.
    iIntros (Hsub Hnp) "#Hinv HΨ".
    iLöb as "IH".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iInv N as (buf closed) "(>Hl & >%Hlen & Hbuf)" "Hclose".
    iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
    destruct closed.
    - iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
      iSplit.
      + iPureIntro. eexists [], _, _, []. eapply StepChanSendClosed; eauto.
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hmask" as "_".
        inversion Hstep; subst; simplify_eq.
        iMod ("Hclose" with "[Hl Hbuf]") as "_".
        { iNext. iExists buf, true. iFrame. done. }
        iModIntro. iSplitL "Hheap Hmv Htr Hrest"; [iExists mv, tr; iFrame; done|].
        iSplitL "HΨ"; [iApply wp_value; iRight; iFrame; done | done].
    - destruct (decide (length buf < cap)%nat) as [Hlt|Hge].
      + iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
        iSplit.
        * iPureIntro. eexists [], _, _, []. eapply StepChanSendOk; eauto.
        * iIntros "!>" (e2 σ2 efs Hstep) "_".
          iMod "Hmask" as "_".
          inversion Hstep; subst; simplify_eq.
          -- iMod (ghost_map_update (HOChan cap (buf ++ [v]) false) with "Hheap Hl") as "[Hheap Hl]".
             iMod ("Hclose" with "[Hl Hbuf HΨ]") as "_".
             { iNext. iExists (buf ++ [v]), false. iFrame "Hl".
               iSplit; [iPureIntro; rewrite length_app; simpl; lia|].
               rewrite big_sepL_app /=. iFrame. }
             iModIntro. iSplitL "Hheap Hmv Htr Hrest".
             { iExists mv, tr. iFrame. iPureIntro. split; [|exact Htrwf].
               intros k Hk.
               destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
               rewrite lookup_insert_ne in Hk; [apply Hdom; exact Hk | done]. }
             iSplitR; [iApply wp_value; iLeft; done | done].
          -- lia.
      + iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
        iSplit.
        * iPureIntro. eexists [], _, _, []. eapply StepChanSendWait; [exact Hnp | exact Hhlk | lia].
        * iIntros "!>" (e2 σ2 efs Hstep) "_".
          iMod "Hmask" as "_".
          inversion Hstep; subst; simplify_eq; try lia.
          iMod ("Hclose" with "[Hl Hbuf]") as "_".
          { iNext. iExists buf, false. iFrame. done. }
          iModIntro. iSplitL "Hheap Hmv Htr Hrest"; [iExists mv, tr; iFrame; done|].
          iSplitL "HΨ IH"; [iApply ("IH" with "HΨ") | done].
  Qed.

  Lemma wp_chan_recv N E l cap (Ψ : val -> iProp Σ) :
    ↑N ⊆ E ->
    is_chan N l cap Ψ -∗
    WP EChanRecv (EVal (VLoc l)) @ E {{ r,
      (∃ v, ⌜r = VSome v⌝ ∗ Ψ v) ∨ ⌜r = VNone⌝
    }}.
  Proof.
    iIntros (Hsub) "#Hinv".
    iLöb as "IH".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iInv N as (buf closed) "(>Hl & >%Hlen & Hbuf)" "Hclose".
    iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
    destruct buf as [|v rest].
    - destruct closed.
      + iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
        iSplit.
        * iPureIntro. eexists [], _, _, []. eapply StepChanRecvClosedEmpty; exact Hhlk.
        * iIntros "!>" (e2 σ2 efs Hstep) "_".
          iMod "Hmask" as "_".
          inversion Hstep; subst; simplify_eq.
          iMod ("Hclose" with "[Hl Hbuf]") as "_".
          { iNext. iExists [], true. iFrame. done. }
          iModIntro. iSplitL "Hheap Hmv Htr Hrest"; [iExists mv, tr; iFrame; done|].
          iSplitR; [iApply wp_value; iRight; done | done].
      + iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
        iSplit.
        * iPureIntro. eexists [], _, _, []. eapply StepChanRecvWait; exact Hhlk.
        * iIntros "!>" (e2 σ2 efs Hstep) "_".
          iMod "Hmask" as "_".
          inversion Hstep; subst; simplify_eq.
          iMod ("Hclose" with "[Hl Hbuf]") as "_".
          { iNext. iExists [], false. iFrame. done. }
          iModIntro. iSplitL "Hheap Hmv Htr Hrest"; [iExists mv, tr; iFrame; done|].
          iSplitL "IH"; [iApply "IH" | done].
    - iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
      iSplit.
      + iPureIntro. eexists [], _, _, []. eapply StepChanRecvItem; exact Hhlk.
      + iIntros "!>" (e2 σ2 efs Hstep) "_".
        iMod "Hmask" as "_".
        inversion Hstep; subst; simplify_eq.
        iDestruct "Hbuf" as "[HΨ Hrest_buf]".
        iMod (ghost_map_update (HOChan cap rest closed) with "Hheap Hl") as "[Hheap Hl]".
        iMod ("Hclose" with "[Hl Hrest_buf]") as "_".
        { iNext. iExists rest, closed. iFrame. iPureIntro. simpl in Hlen. lia. }
        iModIntro. iSplitL "Hheap Hmv Htr Hrest".
        { iExists mv, tr. iFrame. iPureIntro. split; [|exact Htrwf].
          intros k Hk.
          destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
          rewrite lookup_insert_ne in Hk; [apply Hdom; exact Hk | done]. }
        iSplitL "HΨ"; [iApply wp_value; iLeft; iExists v; iFrame; done | done].
  Qed.

  Lemma wp_chan_close N E l cap (Ψ : val -> iProp Σ) :
    ↑N ⊆ E ->
    is_chan N l cap Ψ -∗
    WP EChanClose (EVal (VLoc l)) @ E {{ r, ⌜r = VUnit⌝ }}.
  Proof.
    iIntros (Hsub) "#Hinv".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt) "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hrest)".
    iInv N as (buf closed) "(>Hl & >%Hlen & Hbuf)" "Hclose".
    iDestruct (ghost_map_lookup with "Hheap Hl") as %Hhlk.
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. eapply StepChanClose; exact Hhlk.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iMod (ghost_map_update (HOChan cap buf true) with "Hheap Hl") as "[Hheap Hl]".
      iMod ("Hclose" with "[Hl Hbuf]") as "_".
      { iNext. iExists buf, true. iFrame. done. }
      iModIntro. iSplitL "Hheap Hmv Htr Hrest".
      { iExists mv, tr. iFrame. iPureIntro. split; [|exact Htrwf].
        intros k Hk.
        destruct (decide (k = l)) as [->|Hne]; [rewrite lookup_insert_eq in Hk; discriminate|].
        rewrite lookup_insert_ne in Hk; [apply Hdom; exact Hk | done]. }
      iSplitR; [iApply wp_value; done | done].
  Qed.

  (* ------------------------------------------------------------------------ *)
  (* async.scope + Concurrent Task Fork + LIFO Cancellation Rules             *)
  (* ------------------------------------------------------------------------ *)

  Lemma wp_task_run Nsch E tid body :
    ↑Nsch ⊆ E ->
    sched_inv Nsch -∗
    tid ↪t () -∗
    WP body @ E {{ _, True }} -∗
    WP ETaskRun tid body @ E {{ _, True }}.
  Proof.
    iIntros (Hsub) "#Hsch Htreg Hbody".
    iApply (wp_bind (fill [TaskRunCtx tid])).
    iApply (wp_wand with "Hbody").
    iIntros (v) "_". simpl.
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hta_s & Has_s & Hca_s & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_map_lookup with "Htr Htreg") as %Htr_lk.
    pose proof (Htrwf tid Htr_lk) as Hts.
    iInv Nsch as (tasks log) ">(Hta & Hca)" "Hclose".
    iDestruct (ghost_var_agree with "Hta_s Hta") as %<-.
    iDestruct (ghost_var_agree with "Hca_s Hca") as %<-.
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. destruct Hts as [Hrun|Hcan].
      + destruct v; try (eexists [], _, _, []; eapply StepTaskRunOk; [reflexivity | exact Hrun]).
        destruct (decide (msg = cancel_msg)) as [->|Hne].
        * eexists [], _, _, []. eapply StepTaskRunCancel; exact Hrun.
        * eexists [], _, _, []. eapply StepTaskRunPanic; [exact Hne | exact Hrun].
      + eexists [], _, _, []. eapply StepTaskRunAlreadyCancelled; exact Hcan.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      iMod (ghost_map_delete with "Htr Htreg") as "Htr".
      inversion Hstep; subst.
      + iMod (ghost_var_update_2 (<[tid := TDone v]> σ1.(st_tasks)) with "Hta_s Hta")
          as "[Hta_s Hta]"; [apply Qp.half_half|].
        iMod ("Hclose" with "[Hta Hca]") as "_".
        { iNext. iExists _, _. iFrame. }
        iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
        { iExists mv, (delete tid tr). iFrame. iPureIntro.
          split; [exact Hdom|]. split; [apply treg_wf_delete; exact Htrwf|].
          split; [exact Hswf|]. split; [apply tasks_wf_update; [exact Htwf | eauto] | exact Haswf]. }
        iSplitR; [iApply wp_value; done | done].
      + iMod (ghost_var_update_2 (<[tid := TCancelled]> σ1.(st_tasks)) with "Hta_s Hta")
          as "[Hta_s Hta]"; [apply Qp.half_half|].
        iMod (ghost_var_update_2 (σ1.(st_cancel_log) ++ [tid]) with "Hca_s Hca")
          as "[Hca_s Hca]"; [apply Qp.half_half|].
        iMod ("Hclose" with "[Hta Hca]") as "_".
        { iNext. iExists _, _. iFrame. }
        iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
        { iExists mv, (delete tid tr). iFrame. iPureIntro.
          split; [exact Hdom|]. split; [apply treg_wf_delete; exact Htrwf|].
          split; [exact Hswf|]. split; [apply tasks_wf_update; [exact Htwf | eauto] | exact Haswf]. }
        iSplitR; [iApply wp_value; done | done].
      + iMod (ghost_var_update_2 (<[tid := TPanicked msg]> σ1.(st_tasks)) with "Hta_s Hta")
          as "[Hta_s Hta]"; [apply Qp.half_half|].
        iMod ("Hclose" with "[Hta Hca]") as "_".
        { iNext. iExists _, _. iFrame. }
        iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
        { iExists mv, (delete tid tr). iFrame. iPureIntro.
          split; [exact Hdom|]. split; [apply treg_wf_delete; exact Htrwf|].
          split; [exact Hswf|]. split; [apply tasks_wf_update; [exact Htwf | eauto] | exact Haswf]. }
        iSplitR; [iApply wp_value; done | done].
      + iMod ("Hclose" with "[Hta Hca]") as "_".
        { iNext. iExists _, _. iFrame. }
        iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
        { iExists mv, (delete tid tr). iFrame. iPureIntro.
          split; [exact Hdom|].
          split; [intros k Hk; destruct (decide (k = tid)) as [->|Hne];
                  [rewrite lookup_delete_eq in Hk; discriminate | rewrite lookup_delete_ne in Hk; [exact (Htrwf k Hk) | done]]|].
          split; [exact Hswf|]. split; [exact Htwf | exact Haswf]. }
        iSplitR; [iApply wp_value; done | done].
  Qed.

  Lemma wp_async_scope_enter_shared E x body (asc : gmap scope_id (list task_id)) Φ :
    ghost_var csl_async_name (1/2) asc -∗
    (∀ sid, ⌜asc !! sid = None⌝ -∗
      ghost_var csl_async_name (1/2) (<[sid := []]> asc) -∗
      WP EAsyncScopeEnd sid (subst' x (VScope sid) body) @ E {{ Φ }}) -∗
    WP EAsyncScope x body @ E {{ Φ }}.
  Proof.
    iIntros "Has Hk".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hta_s & Has_s & Hca_s & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_var_agree with "Has_s Has") as %<-.
    assert (Hfresh_sid : σ1.(st_async_scopes) !! σ1.(st_next_sid) = None) by (apply Haswf; lia).
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor. exact Hfresh_sid.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      iMod (ghost_var_update_2 (<[σ1.(st_next_sid) := []]> σ1.(st_async_scopes)) with "Has_s Has")
        as "[Has_s Has]"; [apply Qp.half_half|].
      iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
      { iExists mv, tr. iFrame. iPureIntro.
        split; [exact Hdom|]. split; [exact Htrwf|].
        split; [exact Hswf|]. split; [exact Htwf|].
        apply scopes_wf_enter; exact Haswf. }
      iSplitL "Has Hk"; [iApply ("Hk" with "[//] Has") | done].
  Qed.

  Lemma wp_spawn_shared Nsch E sid kids body (asc : gmap scope_id (list task_id)) Φ :
    ↑Nsch ⊆ E ->
    asc !! sid = Some kids ->
    sched_inv Nsch -∗
    ghost_var csl_async_name (1/2) asc -∗
    WP body @ ⊤ {{ _, True }} -∗
    (∀ tid,
      ghost_var csl_async_name (1/2) (<[sid := tid :: kids]> asc) -∗
      Φ (VTask tid)) -∗
    WP ESpawn (EVal (VScope sid)) body @ E {{ Φ }}.
  Proof.
    iIntros (Hsub Hkids) "#Hsch Has Hbody Hk".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hta_s & Has_s & Hca_s & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_var_agree with "Has_s Has") as %<-.
    iInv Nsch as (tasks log) ">(Hta & Hca)" "Hclose".
    iDestruct (ghost_var_agree with "Hta_s Hta") as %<-.
    iDestruct (ghost_var_agree with "Hca_s Hca") as %<-.
    assert (Hfresh_tid : σ1.(st_tasks) !! σ1.(st_next_tid) = None) by (apply Htwf; lia).
    assert (Hfresh_tr : tr !! σ1.(st_next_tid) = None).
    { destruct (tr !! σ1.(st_next_tid)) as [[]|] eqn:Hlk; [|reflexivity].
      exfalso. destruct (Htrwf _ Hlk) as [H1|H1]; rewrite Hfresh_tid in H1; discriminate. }
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, _. eapply StepSpawn; eauto.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iMod (ghost_map_insert σ1.(st_next_tid) () with "Htr") as "[Htr Htok]"; [exact Hfresh_tr|].
      iMod (ghost_var_update_2 (<[σ1.(st_next_tid) := TRunning]> σ1.(st_tasks)) with "Hta_s Hta")
        as "[Hta_s Hta]"; [apply Qp.half_half|].
      iMod (ghost_var_update_2 (<[sid := σ1.(st_next_tid) :: kids]> σ1.(st_async_scopes)) with "Has_s Has")
        as "[Has_s Has]"; [apply Qp.half_half|].
      iMod ("Hclose" with "[Hta Hca]") as "_".
      { iNext. iExists _, _. iFrame. }
      iModIntro.
      iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
      { iExists mv, (<[σ1.(st_next_tid) := ()]> tr). iFrame. iPureIntro.
        split; [exact Hdom|].
        split; [intros k Hk; destruct (decide (k = σ1.(st_next_tid))) as [->|Hne];
                [left; apply lookup_insert_eq | rewrite lookup_insert_ne in Hk; [rewrite !lookup_insert_ne //; exact (Htrwf k Hk) | done]]|].
        split; [exact Hswf|].
        split; [apply tasks_wf_insert_fresh; exact Htwf|].
        eapply scopes_wf_spawn; eauto. }
      iSplitL "Has Hk"; [iApply wp_value; iApply ("Hk" with "Has")|].
      simpl. iSplitL "Htok Hbody"; [|done].
      iApply (wp_task_run Nsch ⊤ _ body with "Hsch Htok Hbody"); set_solver.
  Qed.

  Lemma wp_async_scope_exit_shared Nsch E sid kids v (asc : gmap scope_id (list task_id)) Φ :
    ↑Nsch ⊆ E ->
    asc !! sid = Some kids ->
    sched_inv Nsch -∗
    ghost_var csl_async_name (1/2) asc -∗
    (ghost_var csl_async_name (1/2) (delete sid asc) -∗ Φ v) -∗
    WP EAsyncScopeEnd sid (EVal v) @ E {{ Φ }}.
  Proof.
    iIntros (Hsub Hkids) "#Hsch Has Hk".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hta_s & Has_s & Hca_s & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_var_agree with "Has_s Has") as %<-.
    iInv Nsch as (tasks log) ">(Hta & Hca)" "Hclose".
    iDestruct (ghost_var_agree with "Hta_s Hta") as %<-.
    iDestruct (ghost_var_agree with "Hca_s Hca") as %<-.
    destruct Haswf as [Has1 Has2].
    destruct (Has2 sid kids Hkids) as [Hnd Hlt].
    destruct (cancel_tasks_lifo kids σ1.(st_tasks) σ1.(st_cancel_log)) as [tasks' log'] eqn:Hrec.
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. eapply StepAsyncScopeExit; eauto.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      assert (Hpair : tasks'0 = tasks' ∧ log'0 = log')
        by (match goal with H : cancel_tasks_lifo _ _ _ = (tasks'0, log'0) |- _ => rewrite Hrec in H; injection H; auto end).
      destruct Hpair as [-> ->].
      iMod (ghost_var_update_2 tasks' with "Hta_s Hta") as "[Hta_s Hta]"; [apply Qp.half_half|].
      iMod (ghost_var_update_2 (delete sid σ1.(st_async_scopes)) with "Has_s Has")
        as "[Has_s Has]"; [apply Qp.half_half|].
      iMod (ghost_var_update_2 log' with "Hca_s Hca") as "[Hca_s Hca]"; [apply Qp.half_half|].
      iMod ("Hclose" with "[Hta Hca]") as "_".
      { iNext. iExists _, _. iFrame. }
      iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
      { iExists mv, tr. iFrame. iPureIntro.
        split; [exact Hdom|].
        split; [eapply treg_wf_cancel; eauto|].
        split; [exact Hswf|].
        split; [eapply tasks_wf_cancel; eauto|].
        apply scopes_wf_delete; split; assumption. }
      iSplitL "Has Hk"; [iApply wp_value; iApply ("Hk" with "Has") | done].
  Qed.

  Lemma wp_async_scope_enter E x body (tasks : gmap task_id task_state)
      (asc : gmap scope_id (list task_id)) (log : list task_id) Φ :
    ghost_var csl_tasks_name (1/2) tasks -∗
    ghost_var csl_async_name (1/2) asc -∗
    ghost_var csl_cancel_name (1/2) log -∗
    (∀ sid, ⌜asc !! sid = None⌝ -∗
      ghost_var csl_tasks_name (1/2) tasks -∗
      ghost_var csl_async_name (1/2) (<[sid := []]> asc) -∗
      ghost_var csl_cancel_name (1/2) log -∗
      WP EAsyncScopeEnd sid (subst' x (VScope sid) body) @ E {{ Φ }}) -∗
    WP EAsyncScope x body @ E {{ Φ }}.
  Proof.
    iIntros "Hta Has Hca Hk".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hta_s & Has_s & Hca_s & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_var_agree with "Hta_s Hta") as %<-.
    iDestruct (ghost_var_agree with "Has_s Has") as %<-.
    iDestruct (ghost_var_agree with "Hca_s Hca") as %<-.
    assert (Hfresh_sid : σ1.(st_async_scopes) !! σ1.(st_next_sid) = None).
    { apply Haswf. lia. }
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. constructor. exact Hfresh_sid.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst.
      iMod (ghost_var_update_2 (<[σ1.(st_next_sid) := []]> σ1.(st_async_scopes)) with "Has_s Has")
        as "[Has_s Has]"; [apply Qp.half_half|].
      iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
      { iExists mv, tr. iFrame. iPureIntro.
        split; [exact Hdom|]. split; [exact Htrwf|].
        split; [exact Hswf|]. split; [exact Htwf|].
        apply scopes_wf_enter; exact Haswf. }
      iSplitL "Hta Has Hca Hk"; [iApply ("Hk" with "[//] Hta Has Hca") | done].
  Qed.

  Lemma wp_spawn_direct E sid kids body (tasks : gmap task_id task_state)
      (asc : gmap scope_id (list task_id)) (log : list task_id) Φ :
    asc !! sid = Some kids ->
    ghost_var csl_tasks_name (1/2) tasks -∗
    ghost_var csl_async_name (1/2) asc -∗
    ghost_var csl_cancel_name (1/2) log -∗
    (∀ tid, ⌜tasks !! tid = None⌝ -∗
      tid ↪t () -∗
      ghost_var csl_tasks_name (1/2) (<[tid := TRunning]> tasks) -∗
      ghost_var csl_async_name (1/2) (<[sid := tid :: kids]> asc) -∗
      ghost_var csl_cancel_name (1/2) log -∗
      WP ETaskRun tid body @ ⊤ {{ _, True }} ∗ Φ (VTask tid)) -∗
    WP ESpawn (EVal (VScope sid)) body @ E {{ Φ }}.
  Proof.
    iIntros (Hkids) "Hta Has Hca Hk".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hta_s & Has_s & Hca_s & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_var_agree with "Hta_s Hta") as %<-.
    iDestruct (ghost_var_agree with "Has_s Has") as %<-.
    iDestruct (ghost_var_agree with "Hca_s Hca") as %<-.
    assert (Hfresh_tid : σ1.(st_tasks) !! σ1.(st_next_tid) = None).
    { apply Htwf. lia. }
    assert (Hfresh_tr : tr !! σ1.(st_next_tid) = None).
    { destruct (tr !! σ1.(st_next_tid)) as [[]|] eqn:Hlk; [|reflexivity].
      exfalso. destruct (Htrwf _ Hlk) as [H1|H1]; rewrite Hfresh_tid in H1; discriminate. }
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, _. eapply StepSpawn; eauto.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      iMod (ghost_map_insert σ1.(st_next_tid) () with "Htr") as "[Htr Htok]"; [exact Hfresh_tr|].
      iMod (ghost_var_update_2 (<[σ1.(st_next_tid) := TRunning]> σ1.(st_tasks)) with "Hta_s Hta")
        as "[Hta_s Hta]"; [apply Qp.half_half|].
      iMod (ghost_var_update_2 (<[sid := σ1.(st_next_tid) :: kids]> σ1.(st_async_scopes)) with "Has_s Has")
        as "[Has_s Has]"; [apply Qp.half_half|].
      iDestruct ("Hk" with "[//] Htok Hta Has Hca") as "[Hchild HΦ]".
      iModIntro.
      iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
      { iExists mv, (<[σ1.(st_next_tid) := ()]> tr). iFrame. iPureIntro.
        split; [exact Hdom|].
        split; [intros k Hk; destruct (decide (k = σ1.(st_next_tid))) as [->|Hne];
                [left; apply lookup_insert_eq | rewrite lookup_insert_ne in Hk; [rewrite !lookup_insert_ne //; exact (Htrwf k Hk) | done]]|].
        split; [exact Hswf|].
        split; [apply tasks_wf_insert_fresh; exact Htwf|].
        eapply scopes_wf_spawn; eauto. }
      iSplitL "HΦ"; [iApply wp_value; iExact "HΦ"|].
      simpl. iFrame.
  Qed.

  Lemma wp_async_scope_exit E sid kids v (tasks : gmap task_id task_state)
      (asc : gmap scope_id (list task_id)) (log : list task_id) Φ :
    asc !! sid = Some kids ->
    ghost_var csl_tasks_name (1/2) tasks -∗
    ghost_var csl_async_name (1/2) asc -∗
    ghost_var csl_cancel_name (1/2) log -∗
    (∀ tasks' log',
      ⌜NoDup kids⌝ -∗
      ⌜cancel_tasks_lifo kids tasks log = (tasks', log')⌝ -∗
      ghost_var csl_tasks_name (1/2) tasks' -∗
      ghost_var csl_async_name (1/2) (delete sid asc) -∗
      ghost_var csl_cancel_name (1/2) log' -∗
      Φ v) -∗
    WP EAsyncScopeEnd sid (EVal v) @ E {{ Φ }}.
  Proof.
    iIntros (Hkids) "Hta Has Hca Hk".
    iApply wp_lift_base_step; [done|].
    iIntros (σ1 ns κ κs nt)
      "(%mv & %tr & Hheap & Hmv & Htr & %Hdom & %Htrwf & Hsc_s & Hta_s & Has_s & Hca_s & %Hswf & %Htwf & %Haswf)".
    iDestruct (ghost_var_agree with "Hta_s Hta") as %<-.
    iDestruct (ghost_var_agree with "Has_s Has") as %<-.
    iDestruct (ghost_var_agree with "Hca_s Hca") as %<-.
    destruct Haswf as [Has1 Has2].
    destruct (Has2 sid kids Hkids) as [Hnd Hlt].
    destruct (cancel_tasks_lifo kids σ1.(st_tasks) σ1.(st_cancel_log)) as [tasks' log'] eqn:Hrec.
    iApply fupd_mask_intro; [set_solver|]; iIntros "Hmask".
    iSplit.
    - iPureIntro. eexists [], _, _, []. eapply StepAsyncScopeExit; eauto.
    - iIntros "!>" (e2 σ2 efs Hstep) "_".
      iMod "Hmask" as "_".
      inversion Hstep; subst; simplify_eq.
      assert (Hpair : tasks'0 = tasks' ∧ log'0 = log')
        by (match goal with H : cancel_tasks_lifo _ _ _ = (tasks'0, log'0) |- _ => rewrite Hrec in H; injection H; auto end).
      destruct Hpair as [-> ->].
      iMod (ghost_var_update_2 tasks' with "Hta_s Hta") as "[Hta_s Hta]"; [apply Qp.half_half|].
      iMod (ghost_var_update_2 (delete sid σ1.(st_async_scopes)) with "Has_s Has")
        as "[Has_s Has]"; [apply Qp.half_half|].
      iMod (ghost_var_update_2 log' with "Hca_s Hca") as "[Hca_s Hca]"; [apply Qp.half_half|].
      iModIntro. iSplitL "Hheap Hmv Htr Hsc_s Hta_s Has_s Hca_s".
      { iExists mv, tr. iFrame. iPureIntro.
        split; [exact Hdom|].
        split; [eapply treg_wf_cancel; eauto|].
        split; [exact Hswf|].
        split; [eapply tasks_wf_cancel; eauto|].
        apply scopes_wf_delete; split; assumption. }
      iSplitL "Hta Has Hca Hk"; [iApply wp_value; iApply ("Hk" with "[//] [//] Hta Has Hca") | done].
  Qed.

End CSLRules.
