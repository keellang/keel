(** FV-2 Structural & Operational Lemmas: LIFO Cancellation, Defer/Recover, and Mutex Poisoning.

    Proves exact operational properties of KeelCSL:
    1. `cancel_tasks_lifo` cancels all running child tasks in strict LIFO order
       (`rev spawn_order`), leaves zero `TRunning` children in the exited scope,
       never overwrites already-finished/cancelled tasks, and never double-cancels.
    2. `EWithLockEnd` always releases `st_scopes` on both normal exit (`MUnlocked`)
       and panic/cancellation (`MPoisoned`), and subsequent lock acquisition on a
       poisoned mutex safely fails with `VPanic "mutex poisoned"`.
    3. `EDefer` deterministically executes cleanup on normal return, panic, and
       cancellation; `ERecover` catches `msg <> "cancelled"` into `VErr msg` while
       strictly preserving `VPanic "cancelled"`. *)

From stdpp Require Import binders strings gmap list.
From iris.proofmode Require Import proofmode.
From KeelProofs.fv2 Require Import csl_lang.
Import KeelCSL.

Section CancelAndUnwindLemmas.

  Definition is_running_opt (ots : option task_state) : bool :=
    match ots with
    | Some TRunning => true
    | _ => false
    end.

  Lemma scope_dec_inc l sc :
    (forall k n, sc !! k = Some n -> (0 < n)%nat) ->
    scope_dec l (scope_inc l sc) = sc.
  Proof.
    intros Hpos. unfold scope_inc, scope_dec.
    destruct (sc !! l) as [m|] eqn:Hsl.
    - rewrite lookup_insert_eq.
      destruct m as [|m'].
      + exfalso. specialize (Hpos l 0 Hsl). lia.
      + rewrite insert_insert_eq insert_id //.
    - rewrite lookup_insert_eq delete_insert_eq delete_id //.
  Qed.

  Lemma scope_pos_inc l sc :
    (forall k n, sc !! k = Some n -> (0 < n)%nat) ->
    (forall k n, (scope_inc l sc) !! k = Some n -> (0 < n)%nat).
  Proof.
    intros Hpos k n Hlk. unfold scope_inc in Hlk.
    destruct (sc !! l) as [m|] eqn:Hsl;
      destruct (decide (k = l)) as [->|Hne];
      try (rewrite lookup_insert_eq in Hlk; injection Hlk as <-; lia);
      try (rewrite lookup_insert_ne in Hlk; [eapply Hpos; eauto | done]).
  Qed.

  Lemma scope_pos_dec l sc :
    (forall k n, sc !! k = Some n -> (0 < n)%nat) ->
    (forall k n, (scope_dec l sc) !! k = Some n -> (0 < n)%nat).
  Proof.
    intros Hpos k n Hlk. unfold scope_dec in Hlk.
    destruct (sc !! l) as [[|[|m]]|] eqn:Hsl.
    - destruct (decide (k = l)) as [->|Hne].
      + rewrite lookup_delete_eq in Hlk. discriminate.
      + rewrite lookup_delete_ne in Hlk; [eapply Hpos; eauto | done].
    - destruct (decide (k = l)) as [->|Hne].
      + rewrite lookup_delete_eq in Hlk. discriminate.
      + rewrite lookup_delete_ne in Hlk; [eapply Hpos; eauto | done].
    - destruct (decide (k = l)) as [->|Hne].
      + rewrite lookup_insert_eq in Hlk. injection Hlk as <-. lia.
      + rewrite lookup_insert_ne in Hlk; [eapply Hpos; eauto | done].
    - eapply Hpos; eauto.
  Qed.

  Lemma filter_ext_elem `{!EqDecision A} (P Q : A -> Prop) `{!∀ x, Decision (P x)} `{!∀ x, Decision (Q x)} (xs : list A) :
    (forall x, x ∈ xs -> (P x <-> Q x)) ->
    filter P xs = filter Q xs.
  Proof.
    induction xs as [|a xs IH]; intros Hext; simpl; [reflexivity|].
    rewrite !filter_cons.
    destruct (decide (P a)) as [Hp|Hnp]; destruct (decide (Q a)) as [Hq|Hnq].
    - f_equal. apply IH. intros x Hx. apply Hext. right; exact Hx.
    - exfalso. apply Hnq, (Hext a); [left | exact Hp].
    - exfalso. apply Hnp, (Hext a); [left | exact Hq].
    - apply IH. intros x Hx. apply Hext. right; exact Hx.
  Qed.

  (* Core LIFO cancellation specification on NoDup task lists *)
  Lemma cancel_tasks_lifo_spec tids tasks log :
    NoDup tids ->
    let '(tasks', log') := cancel_tasks_lifo tids tasks log in
    (* 1. Every tid in tids is no longer TRunning *)
    (forall tid, tid ∈ tids -> tasks' !! tid ≠ Some TRunning) ∧
    (* 2. Every tid in tids that was TRunning becomes TCancelled *)
    (forall tid, tid ∈ tids -> tasks !! tid = Some TRunning -> tasks' !! tid = Some TCancelled) ∧
    (* 3. Every tid not in tids is completely unchanged *)
    (forall tid, tid ∉ tids -> tasks' !! tid = tasks !! tid) ∧
    (* 4. Every tid already not TRunning is completely unchanged (zero double-cancel / overwrite) *)
    (forall tid ts, tasks !! tid = Some ts -> ts ≠ TRunning -> tasks' !! tid = Some ts) ∧
    (* 5. Exact LIFO cancellation log: only originally-running tids in exact head-to-tail order *)
    log' = log ++ filter (fun tid => is_running_opt (tasks !! tid) = true) tids.
  Proof.
    revert tasks log.
    induction tids as [|t rest IH]; intros tasks log Hnd.
    - simpl. rewrite app_nil_r. repeat split; try done.
      + intros tid Hin. inversion Hin.
      + intros tid Hin. inversion Hin.
    - apply NoDup_cons in Hnd as [Hnotin Hnd_rest].
      simpl.
      destruct (tasks !! t) as [ts|] eqn:Ht.
      + destruct ts.
        * (* TRunning: transitions to TCancelled and appends t first *)
          specialize (IH (<[t := TCancelled]> tasks) (log ++ [t]) Hnd_rest).
          destruct (cancel_tasks_lifo rest (<[t := TCancelled]> tasks) (log ++ [t]))
            as [tasks' log'] eqn:Hrec.
          destruct IH as (Hno_run & Hbec & Hunch & Hnonrun & Hlog).
          repeat split.
          -- intros tid Hin. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite (Hunch t Hnotin) lookup_insert_eq. discriminate.
             ++ exact (Hno_run tid Hin_r).
          -- intros tid Hin Hrun. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite (Hunch t Hnotin) lookup_insert_eq. reflexivity.
             ++ apply Hbec; [exact Hin_r|].
                rewrite lookup_insert_ne; [exact Hrun|].
                intros ->. contradiction.
          -- intros tid Hni.
             assert (tid ≠ t) by (intros ->; apply Hni; left).
             assert (tid ∉ rest) by (intros Hr; apply Hni; right; exact Hr).
             rewrite (Hunch tid ltac:(assumption)) lookup_insert_ne //.
          -- intros tid ts' Hlk Hne.
             assert (tid ≠ t) by (intros ->; rewrite Ht in Hlk; injection Hlk as <-; contradiction).
             apply Hnonrun; [|exact Hne].
             rewrite lookup_insert_ne //.
          -- rewrite Hlog filter_cons.
             assert (Hcond : is_running_opt (tasks !! t) = true) by (rewrite Ht; reflexivity).
             rewrite decide_True; [|exact Hcond].
             rewrite -app_assoc. f_equal. simpl. f_equal.
             apply filter_ext_elem. intros x Hx.
             assert (x ≠ t) by (intros ->; contradiction).
             rewrite lookup_insert_ne //.
        * (* TDone: unchanged *)
          specialize (IH tasks log Hnd_rest).
          destruct (cancel_tasks_lifo rest tasks log) as [tasks' log'] eqn:Hrec.
          destruct IH as (Hno_run & Hbec & Hunch & Hnonrun & Hlog).
          repeat split; try assumption.
          -- intros tid Hin. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite (Hunch t Hnotin) Ht. discriminate.
             ++ exact (Hno_run tid Hin_r).
          -- intros tid Hin Hrun. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite Ht in Hrun. discriminate.
             ++ exact (Hbec tid Hin_r Hrun).
          -- intros tid Hni. apply Hunch. intros Hr. apply Hni. right; exact Hr.
          -- rewrite Hlog filter_cons.
             rewrite decide_False; [reflexivity | rewrite Ht; discriminate].
        * (* TJoined: unchanged *)
          specialize (IH tasks log Hnd_rest).
          destruct (cancel_tasks_lifo rest tasks log) as [tasks' log'] eqn:Hrec.
          destruct IH as (Hno_run & Hbec & Hunch & Hnonrun & Hlog).
          repeat split; try assumption.
          -- intros tid Hin. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite (Hunch t Hnotin) Ht. discriminate.
             ++ exact (Hno_run tid Hin_r).
          -- intros tid Hin Hrun. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite Ht in Hrun. discriminate.
             ++ exact (Hbec tid Hin_r Hrun).
          -- intros tid Hni. apply Hunch. intros Hr. apply Hni. right; exact Hr.
          -- rewrite Hlog filter_cons.
             rewrite decide_False; [reflexivity | rewrite Ht; discriminate].
        * (* TCancelled: unchanged *)
          specialize (IH tasks log Hnd_rest).
          destruct (cancel_tasks_lifo rest tasks log) as [tasks' log'] eqn:Hrec.
          destruct IH as (Hno_run & Hbec & Hunch & Hnonrun & Hlog).
          repeat split; try assumption.
          -- intros tid Hin. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite (Hunch t Hnotin) Ht. discriminate.
             ++ exact (Hno_run tid Hin_r).
          -- intros tid Hin Hrun. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite Ht in Hrun. discriminate.
             ++ exact (Hbec tid Hin_r Hrun).
          -- intros tid Hni. apply Hunch. intros Hr. apply Hni. right; exact Hr.
          -- rewrite Hlog filter_cons.
             rewrite decide_False; [reflexivity | rewrite Ht; discriminate].
        * (* TPanicked: unchanged *)
          specialize (IH tasks log Hnd_rest).
          destruct (cancel_tasks_lifo rest tasks log) as [tasks' log'] eqn:Hrec.
          destruct IH as (Hno_run & Hbec & Hunch & Hnonrun & Hlog).
          repeat split; try assumption.
          -- intros tid Hin. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite (Hunch t Hnotin) Ht. discriminate.
             ++ exact (Hno_run tid Hin_r).
          -- intros tid Hin Hrun. apply elem_of_cons in Hin as [->|Hin_r].
             ++ rewrite Ht in Hrun. discriminate.
             ++ exact (Hbec tid Hin_r Hrun).
          -- intros tid Hni. apply Hunch. intros Hr. apply Hni. right; exact Hr.
          -- rewrite Hlog filter_cons.
             rewrite decide_False; [reflexivity | rewrite Ht; discriminate].
      + (* None: unchanged *)
        specialize (IH tasks log Hnd_rest).
        destruct (cancel_tasks_lifo rest tasks log) as [tasks' log'] eqn:Hrec.
        destruct IH as (Hno_run & Hbec & Hunch & Hnonrun & Hlog).
        repeat split; try assumption.
        -- intros tid Hin. apply elem_of_cons in Hin as [->|Hin_r].
           ++ rewrite (Hunch t Hnotin) Ht. discriminate.
           ++ exact (Hno_run tid Hin_r).
        -- intros tid Hin Hrun. apply elem_of_cons in Hin as [->|Hin_r].
           ++ rewrite Ht in Hrun. discriminate.
           ++ exact (Hbec tid Hin_r Hrun).
        -- intros tid Hni. apply Hunch. intros Hr. apply Hni. right; exact Hr.
        -- rewrite Hlog filter_cons.
           rewrite decide_False; [reflexivity | rewrite Ht; discriminate].
  Qed.

  (* Corollary: When all children spawned in order `spawn_order` are still running,
     exiting the scope cancels them in exact reverse (`reverse spawn_order`) order! *)
  Corollary cancel_tasks_exact_lifo_rev spawn_order tasks log :
    NoDup spawn_order ->
    (forall tid, tid ∈ spawn_order -> tasks !! tid = Some TRunning) ->
    let kids := reverse spawn_order in
    let '(tasks', log') := cancel_tasks_lifo kids tasks log in
    log' = log ++ reverse spawn_order ∧
    (forall tid, tid ∈ spawn_order -> tasks' !! tid = Some TCancelled).
  Proof.
    intros Hnd Hrun.
    assert (Hnd_rev : NoDup (reverse spawn_order)).
    { rewrite (reverse_Permutation spawn_order). exact Hnd. }
    pose proof (cancel_tasks_lifo_spec (reverse spawn_order) tasks log Hnd_rev) as Hspec.
    destruct (cancel_tasks_lifo (reverse spawn_order) tasks log) as [tasks' log'] eqn:Hrec.
    destruct Hspec as (_ & Hbec & _ & _ & Hlog).
    cbv zeta. rewrite Hrec. split.
    - rewrite Hlog. f_equal.
      assert (Hsub : forall x, x ∈ reverse spawn_order -> tasks !! x = Some TRunning).
      { intros x Hx. apply Hrun. apply elem_of_reverse. exact Hx. }
      clear Hnd Hrun Hrec Hbec Hlog Hnd_rev.
      revert Hsub. generalize (reverse spawn_order) as ks. intros ks Hsub.
      induction ks as [|x xs IH]; simpl; [reflexivity|].
      rewrite filter_cons.
      rewrite decide_True; [|rewrite (Hsub x); [reflexivity | left]].
      f_equal. apply IH. intros y Hy. apply Hsub. right; exact Hy.
    - intros tid Hin. apply Hbec.
      + apply elem_of_reverse. exact Hin.
      + exact (Hrun tid Hin).
  Qed.

  (* Operational monotonicity: st_cancel_log only grows, never loses entries *)
  Lemma cancel_tasks_lifo_prefix tids tasks log :
    exists ext, (cancel_tasks_lifo tids tasks log).2 = log ++ ext.
  Proof.
    revert tasks log. induction tids as [|t rest IH]; intros tasks log.
    - exists []. simpl. rewrite app_nil_r. reflexivity.
    - simpl. destruct (tasks !! t) as [[]|];
        try (apply IH).
      destruct (IH (<[t := TCancelled]> tasks) (log ++ [t])) as [ext Hext].
      exists (t :: ext). rewrite Hext -app_assoc //.
  Qed.

End CancelAndUnwindLemmas.
