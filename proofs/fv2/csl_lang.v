(** KeelCSL: Concurrent Operational Semantics for FV-2 (Iris 4.5.0 CSL).

    Models Keel Core v0.3 / v0.6a concurrency, scoped locking, structured
    cancellation, and unwinding primitives with genuine multi-threaded
    interleaving (via Iris `ectxi_language` forked thread list `efs`):
    - Atomic[Int|Bool]: EAtomicNew, EAtomicLoad, EAtomicStore, EAtomicCas, EAtomicFetchAdd
    - Mutex[S: Sendable] + scoped MutexGuard[S] + poisoning:
        EMutexNew, EWithLock, EWithLockEnd, EGuardGet, EGuardSet
        (records active guard in st_scopes so Law 3 EAwait / ETaskAwait get stuck;
         normal exit unlocks, panic exit poisons and unlocks)
    - Channel[T: Sendable]: bounded FIFO queue with monotonic close:
        EChanNew, EChanSend, EChanRecv, EChanClose
    - Task[T: Sendable] + async.scope LIFO cancellation:
        EAsyncScope, EAsyncScopeEnd, ESpawn, ETaskRun, ETaskAwait, ETaskCancel
        (tracks spawn order per scope and records cancellation order in st_cancel_log)
    - defer & cancellation-preserving recover:
        EDefer, EDeferEnd, EDeferReturn, EDeferPropagate, EPanic, ERecover, ERecoverEnd
        (recover catches msg <> "cancelled" into VErr msg, strictly preserves VPanic "cancelled"). *)

From stdpp Require Import binders strings gmap list.
From iris.program_logic Require Import language ectx_language ectxi_language.

Module KeelCSL.

  Definition loc := positive.
  Definition task_id := nat.
  Definition scope_id := nat.

  Definition cancel_msg : string := "cancelled".

  Inductive val : Type :=
  | VUnit
  | VBool (b : bool)
  | VInt (z : Z)
  | VLoc (l : loc)
  | VGuard (l : loc)
  | VTask (tid : task_id)
  | VScope (sid : scope_id)
  | VClosure (sendable : bool) (f x : binder) (body : expr)
  | VOk (v : val)
  | VErr (msg : string)
  | VNone
  | VSome (v : val)
  | VPair (v1 v2 : val)
  | VPanic (msg : string)

  with expr : Type :=
  | EVal (v : val)
  | EVar (x : string)
  | ELet (x : binder) (e1 e2 : expr)
  | EIf (c t f : expr)
  | ELam (sendable : bool) (f x : binder) (body : expr)
  | EApp (e1 e2 : expr)
  | EPair (e1 e2 : expr)
  (* Atomic[Int|Bool] *)
  | EAtomicNew (e : expr)
  | EAtomicLoad (e : expr)
  | EAtomicStore (e1 e2 : expr)
  | EAtomicCas (e1 e2 e3 : expr)
  | EAtomicFetchAdd (e1 e2 : expr)
  (* Mutex[S: Sendable] + scoped MutexGuard[S] *)
  | EMutexNew (e : expr)
  | EWithLock (m : expr) (x : binder) (body : expr)
  | EWithLockEnd (l : loc) (body : expr)
  | EGuardGet (g : expr)
  | EGuardSet (g v : expr)
  (* Channel[T: Sendable] *)
  | EChanNew (cap : expr)
  | EChanSend (ch v : expr)
  | EChanRecv (ch : expr)
  | EChanClose (ch : expr)
  (* Task[T: Sendable] + async.scope LIFO cancellation *)
  | EAsyncScope (x : binder) (body : expr)
  | EAsyncScopeEnd (sid : scope_id) (body : expr)
  | ESpawn (sc : expr) (body : expr)
  | ETaskRun (tid : task_id) (body : expr)
  | ETaskAwait (t : expr)
  | ETaskCancel (t : expr)
  (* Explicit suspension (Law 3 requires st_scopes = empty) *)
  | EAwait (e : expr)
  (* defer + cancellation-preserving recover + panic *)
  | EPanic (msg : string)
  | EDefer (cleanup body : expr)
  | EDeferEnd (cleanup body : expr)
  | EDeferReturn (v : val) (cleanup : expr)
  | EDeferPropagate (msg : string) (cleanup : expr)
  | ERecover (body : expr)
  | ERecoverEnd (body : expr).

  Definition is_panic (v : val) : bool :=
    match v with
    | VPanic _ => true
    | _ => false
    end.

  Inductive mutex_state : Type :=
  | MUnlocked (v : val)
  | MLocked (v : val)
  | MPoisoned (v : val).

  Inductive heap_obj : Type :=
  | HOAtomic (v : val)
  | HOMutex (ms : mutex_state)
  | HOChan (cap : nat) (buf : list val) (closed : bool).

  Inductive task_state : Type :=
  | TRunning
  | TDone (v : val)
  | TJoined
  | TCancelled
  | TPanicked (msg : string).

  Record state : Type := mkState {
    st_heap : gmap loc heap_obj;
    st_scopes : gmap loc nat;            (* active scoped MutexGuard locations *)
    st_tasks : gmap task_id task_state;
    st_async_scopes : gmap scope_id (list task_id); (* LIFO stack: head = newest spawned *)
    st_next_tid : task_id;
    st_next_sid : scope_id;
    st_cancel_log : list task_id;        (* observable order of cancelled task_ids *)
  }.

  Definition empty_state : state := mkState ∅ ∅ ∅ ∅ 0 0 [].

  Definition scope_inc (l : loc) (sc : gmap loc nat) : gmap loc nat :=
    match sc !! l with
    | None => <[l := 1]> sc
    | Some n => <[l := S n]> sc
    end.

  Definition scope_dec (l : loc) (sc : gmap loc nat) : gmap loc nat :=
    match sc !! l with
    | None => sc
    | Some 0 => delete l sc
    | Some 1 => delete l sc
    | Some (S n) => <[l := n]> sc
    end.

  (* Cancel a list of tasks in head-to-tail (LIFO) order.
     Only TRunning tasks transition to TCancelled and append to cancel_log,
     preventing double-cancel or overwriting already finished/cancelled tasks. *)
  Fixpoint cancel_tasks_lifo
      (tids : list task_id)
      (tasks : gmap task_id task_state)
      (log : list task_id) : gmap task_id task_state * list task_id :=
    match tids with
    | [] => (tasks, log)
    | tid :: rest =>
        match tasks !! tid with
        | Some TRunning =>
            cancel_tasks_lifo rest (<[tid := TCancelled]> tasks) (log ++ [tid])
        | _ =>
            cancel_tasks_lifo rest tasks log
        end
    end.

  Definition of_val (v : val) : expr := EVal v.
  Definition to_val (e : expr) : option val :=
    match e with
    | EVal v => Some v
    | _ => None
    end.

  Lemma to_of_val v : to_val (of_val v) = Some v.
  Proof. reflexivity. Qed.

  Lemma of_to_val e v : to_val e = Some v -> of_val v = e.
  Proof. destruct e; simpl; inversion 1; reflexivity. Qed.

  Global Instance of_val_inj : Inj (=) (=) of_val.
  Proof. intros v1 v2 H. injection H. auto. Qed.

  Fixpoint subst (x : string) (v : val) (e : expr) : expr :=
    match e with
    | EVal _ => e
    | EVar y => if decide (x = y) then EVal v else EVar y
    | ELet y e1 e2 =>
        ELet y (subst x v e1) (if decide (BNamed x = y) then e2 else subst x v e2)
    | EIf c t f => EIf (subst x v c) (subst x v t) (subst x v f)
    | ELam s f y body =>
        ELam s f y (if decide (BNamed x = f ∨ BNamed x = y) then body else subst x v body)
    | EApp e1 e2 => EApp (subst x v e1) (subst x v e2)
    | EPair e1 e2 => EPair (subst x v e1) (subst x v e2)
    | EAtomicNew e1 => EAtomicNew (subst x v e1)
    | EAtomicLoad e1 => EAtomicLoad (subst x v e1)
    | EAtomicStore e1 e2 => EAtomicStore (subst x v e1) (subst x v e2)
    | EAtomicCas e1 e2 e3 => EAtomicCas (subst x v e1) (subst x v e2) (subst x v e3)
    | EAtomicFetchAdd e1 e2 => EAtomicFetchAdd (subst x v e1) (subst x v e2)
    | EMutexNew e1 => EMutexNew (subst x v e1)
    | EWithLock m y body =>
        EWithLock (subst x v m) y (if decide (BNamed x = y) then body else subst x v body)
    | EWithLockEnd l body => EWithLockEnd l (subst x v body)
    | EGuardGet g => EGuardGet (subst x v g)
    | EGuardSet g e2 => EGuardSet (subst x v g) (subst x v e2)
    | EChanNew cap => EChanNew (subst x v cap)
    | EChanSend ch e2 => EChanSend (subst x v ch) (subst x v e2)
    | EChanRecv ch => EChanRecv (subst x v ch)
    | EChanClose ch => EChanClose (subst x v ch)
    | EAsyncScope y body =>
        EAsyncScope y (if decide (BNamed x = y) then body else subst x v body)
    | EAsyncScopeEnd sid body => EAsyncScopeEnd sid (subst x v body)
    | ESpawn sc body => ESpawn (subst x v sc) (subst x v body)
    | ETaskRun tid body => ETaskRun tid (subst x v body)
    | ETaskAwait t => ETaskAwait (subst x v t)
    | ETaskCancel t => ETaskCancel (subst x v t)
    | EAwait e1 => EAwait (subst x v e1)
    | EPanic msg => EPanic msg
    | EDefer c b => EDefer (subst x v c) (subst x v b)
    | EDeferEnd c b => EDeferEnd (subst x v c) (subst x v b)
    | EDeferReturn rv c => EDeferReturn rv (subst x v c)
    | EDeferPropagate msg c => EDeferPropagate msg (subst x v c)
    | ERecover b => ERecover (subst x v b)
    | ERecoverEnd b => ERecoverEnd (subst x v b)
    end.

  Definition subst' (mx : binder) (v : val) (e : expr) : expr :=
    match mx with
    | BAnon => e
    | BNamed x => subst x v e
    end.

  Inductive ectx_item : Type :=
  | LetCtx (x : binder) (e2 : expr)
  | IfCtx (t f : expr)
  | AppLCtx (e2 : expr)
  | AppRCtx (v1 : val)
  | PairLCtx (e2 : expr)
  | PairRCtx (v1 : val)
  | AtomicNewCtx
  | AtomicLoadCtx
  | AtomicStoreLCtx (e2 : expr)
  | AtomicStoreRCtx (v1 : val)
  | AtomicCas1Ctx (e2 e3 : expr)
  | AtomicCas2Ctx (v1 : val) (e3 : expr)
  | AtomicCas3Ctx (v1 v2 : val)
  | AtomicFetchAddLCtx (e2 : expr)
  | AtomicFetchAddRCtx (v1 : val)
  | MutexNewCtx
  | WithLockCtx (x : binder) (body : expr)
  | WithLockEndCtx (l : loc)
  | GuardGetCtx
  | GuardSetLCtx (e2 : expr)
  | GuardSetRCtx (v1 : val)
  | ChanNewCtx
  | ChanSendLCtx (e2 : expr)
  | ChanSendRCtx (v1 : val)
  | ChanRecvCtx
  | ChanCloseCtx
  | AsyncScopeEndCtx (sid : scope_id)
  | SpawnScopeCtx (body : expr)
  | TaskRunCtx (tid : task_id)
  | TaskAwaitCtx
  | TaskCancelCtx
  | AwaitCtx
  | DeferEndCtx (cleanup : expr)
  | DeferReturnCtx (rv : val)
  | DeferPropagateCtx (msg : string)
  | RecoverEndCtx.

  Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
    match Ki with
    | LetCtx x e2 => ELet x e e2
    | IfCtx t f => EIf e t f
    | AppLCtx e2 => EApp e e2
    | AppRCtx v1 => EApp (EVal v1) e
    | PairLCtx e2 => EPair e e2
    | PairRCtx v1 => EPair (EVal v1) e
    | AtomicNewCtx => EAtomicNew e
    | AtomicLoadCtx => EAtomicLoad e
    | AtomicStoreLCtx e2 => EAtomicStore e e2
    | AtomicStoreRCtx v1 => EAtomicStore (EVal v1) e
    | AtomicCas1Ctx e2 e3 => EAtomicCas e e2 e3
    | AtomicCas2Ctx v1 e3 => EAtomicCas (EVal v1) e e3
    | AtomicCas3Ctx v1 v2 => EAtomicCas (EVal v1) (EVal v2) e
    | AtomicFetchAddLCtx e2 => EAtomicFetchAdd e e2
    | AtomicFetchAddRCtx v1 => EAtomicFetchAdd (EVal v1) e
    | MutexNewCtx => EMutexNew e
    | WithLockCtx x body => EWithLock e x body
    | WithLockEndCtx l => EWithLockEnd l e
    | GuardGetCtx => EGuardGet e
    | GuardSetLCtx e2 => EGuardSet e e2
    | GuardSetRCtx v1 => EGuardSet (EVal v1) e
    | ChanNewCtx => EChanNew e
    | ChanSendLCtx e2 => EChanSend e e2
    | ChanSendRCtx v1 => EChanSend (EVal v1) e
    | ChanRecvCtx => EChanRecv e
    | ChanCloseCtx => EChanClose e
    | AsyncScopeEndCtx sid => EAsyncScopeEnd sid e
    | SpawnScopeCtx body => ESpawn e body
    | TaskRunCtx tid => ETaskRun tid e
    | TaskAwaitCtx => ETaskAwait e
    | TaskCancelCtx => ETaskCancel e
    | AwaitCtx => EAwait e
    | DeferEndCtx cleanup => EDeferEnd cleanup e
    | DeferReturnCtx rv => EDeferReturn rv e
    | DeferPropagateCtx msg => EDeferPropagate msg e
    | RecoverEndCtx => ERecoverEnd e
    end.

  Inductive observation : Type := .

  Inductive head_step : expr -> state -> list observation -> expr -> state -> list expr -> Prop :=
  (* Core evaluation + panic propagation *)
  | StepLet x v e2 σ :
      is_panic v = false ->
      head_step (ELet x (EVal v) e2) σ [] (subst' x v e2) σ []
  | StepLetPanic x msg e2 σ :
      head_step (ELet x (EVal (VPanic msg)) e2) σ [] (EVal (VPanic msg)) σ []
  | StepIfTrue t f σ :
      head_step (EIf (EVal (VBool true)) t f) σ [] t σ []
  | StepIfFalse t f σ :
      head_step (EIf (EVal (VBool false)) t f) σ [] f σ []
  | StepIfPanic msg t f σ :
      head_step (EIf (EVal (VPanic msg)) t f) σ [] (EVal (VPanic msg)) σ []
  | StepLam s f x body σ :
      head_step (ELam s f x body) σ [] (EVal (VClosure s f x body)) σ []
  | StepApp s f x body v σ :
      is_panic v = false ->
      head_step (EApp (EVal (VClosure s f x body)) (EVal v)) σ []
        (subst' x v (subst' f (VClosure s f x body) body)) σ []
  | StepAppPanicL msg v σ :
      head_step (EApp (EVal (VPanic msg)) (EVal v)) σ [] (EVal (VPanic msg)) σ []
  | StepAppPanicR v1 msg σ :
      is_panic v1 = false ->
      head_step (EApp (EVal v1) (EVal (VPanic msg))) σ [] (EVal (VPanic msg)) σ []
  | StepPair v1 v2 σ :
      is_panic v1 = false ->
      is_panic v2 = false ->
      head_step (EPair (EVal v1) (EVal v2)) σ [] (EVal (VPair v1 v2)) σ []
  | StepPairPanicL msg v2 σ :
      head_step (EPair (EVal (VPanic msg)) (EVal v2)) σ [] (EVal (VPanic msg)) σ []
  | StepPairPanicR v1 msg σ :
      is_panic v1 = false ->
      head_step (EPair (EVal v1) (EVal (VPanic msg))) σ [] (EVal (VPanic msg)) σ []

  (* Atomic[Int|Bool] *)
  | StepAtomicNew v l σ :
      (exists z, v = VInt z) ∨ (exists b, v = VBool b) ->
      σ.(st_heap) !! l = None ->
      head_step (EAtomicNew (EVal v)) σ [] (EVal (VLoc l))
        (mkState (<[l := HOAtomic v]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepAtomicLoad l v σ :
      σ.(st_heap) !! l = Some (HOAtomic v) ->
      head_step (EAtomicLoad (EVal (VLoc l))) σ [] (EVal v) σ []
  | StepAtomicStore l oldv newv σ :
      σ.(st_heap) !! l = Some (HOAtomic oldv) ->
      ((exists z1 z2, oldv = VInt z1 ∧ newv = VInt z2) ∨
       (exists b1 b2, oldv = VBool b1 ∧ newv = VBool b2)) ->
      head_step (EAtomicStore (EVal (VLoc l)) (EVal newv)) σ [] (EVal VUnit)
        (mkState (<[l := HOAtomic newv]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepAtomicCasOkInt l z1 z2 σ :
      σ.(st_heap) !! l = Some (HOAtomic (VInt z1)) ->
      head_step (EAtomicCas (EVal (VLoc l)) (EVal (VInt z1)) (EVal (VInt z2))) σ []
        (EVal (VBool true))
        (mkState (<[l := HOAtomic (VInt z2)]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepAtomicCasFailInt l zcur zexp znew σ :
      σ.(st_heap) !! l = Some (HOAtomic (VInt zcur)) ->
      zcur ≠ zexp ->
      head_step (EAtomicCas (EVal (VLoc l)) (EVal (VInt zexp)) (EVal (VInt znew))) σ []
        (EVal (VBool false)) σ []
  | StepAtomicCasOkBool l b1 b2 σ :
      σ.(st_heap) !! l = Some (HOAtomic (VBool b1)) ->
      head_step (EAtomicCas (EVal (VLoc l)) (EVal (VBool b1)) (EVal (VBool b2))) σ []
        (EVal (VBool true))
        (mkState (<[l := HOAtomic (VBool b2)]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepAtomicCasFailBool l bcur bexp bnew σ :
      σ.(st_heap) !! l = Some (HOAtomic (VBool bcur)) ->
      bcur ≠ bexp ->
      head_step (EAtomicCas (EVal (VLoc l)) (EVal (VBool bexp)) (EVal (VBool bnew))) σ []
        (EVal (VBool false)) σ []
  | StepAtomicFetchAdd l z delta σ :
      σ.(st_heap) !! l = Some (HOAtomic (VInt z)) ->
      head_step (EAtomicFetchAdd (EVal (VLoc l)) (EVal (VInt delta))) σ []
        (EVal (VInt z))
        (mkState (<[l := HOAtomic (VInt (z + delta)%Z)]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []

  (* Mutex[S: Sendable] + scoped MutexGuard[S] + Poisoning *)
  | StepMutexNew v l σ :
      is_panic v = false ->
      σ.(st_heap) !! l = None ->
      head_step (EMutexNew (EVal v)) σ [] (EVal (VLoc l))
        (mkState (<[l := HOMutex (MUnlocked v)]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepWithLockAcquire l v x body σ :
      σ.(st_heap) !! l = Some (HOMutex (MUnlocked v)) ->
      head_step (EWithLock (EVal (VLoc l)) x body) σ []
        (EWithLockEnd l (subst' x (VGuard l) body))
        (mkState (<[l := HOMutex (MLocked v)]> σ.(st_heap))
                 (scope_inc l σ.(st_scopes)) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepWithLockWait l v x body σ :
      σ.(st_heap) !! l = Some (HOMutex (MLocked v)) ->
      head_step (EWithLock (EVal (VLoc l)) x body) σ []
        (EWithLock (EVal (VLoc l)) x body) σ []
  | StepWithLockPoisoned l v x body σ :
      σ.(st_heap) !! l = Some (HOMutex (MPoisoned v)) ->
      head_step (EWithLock (EVal (VLoc l)) x body) σ []
        (EVal (VPanic "mutex poisoned")) σ []
  | StepWithLockEndOk l cur v σ :
      is_panic v = false ->
      σ.(st_heap) !! l = Some (HOMutex (MLocked cur)) ->
      σ.(st_scopes) !! l ≠ None ->
      head_step (EWithLockEnd l (EVal v)) σ [] (EVal v)
        (mkState (<[l := HOMutex (MUnlocked cur)]> σ.(st_heap))
                 (scope_dec l σ.(st_scopes)) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepWithLockEndPanic l cur msg σ :
      σ.(st_heap) !! l = Some (HOMutex (MLocked cur)) ->
      σ.(st_scopes) !! l ≠ None ->
      head_step (EWithLockEnd l (EVal (VPanic msg))) σ [] (EVal (VPanic msg))
        (mkState (<[l := HOMutex (MPoisoned cur)]> σ.(st_heap))
                 (scope_dec l σ.(st_scopes)) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepGuardGet l cur σ :
      σ.(st_heap) !! l = Some (HOMutex (MLocked cur)) ->
      σ.(st_scopes) !! l ≠ None ->
      head_step (EGuardGet (EVal (VGuard l))) σ [] (EVal cur) σ []
  | StepGuardSet l cur newv σ :
      is_panic newv = false ->
      σ.(st_heap) !! l = Some (HOMutex (MLocked cur)) ->
      σ.(st_scopes) !! l ≠ None ->
      head_step (EGuardSet (EVal (VGuard l)) (EVal newv)) σ [] (EVal VUnit)
        (mkState (<[l := HOMutex (MLocked newv)]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []

  (* Channel[T: Sendable]: bounded FIFO queue + monotonic close *)
  | StepChanNew zcap l σ :
      (0 < zcap)%Z ->
      σ.(st_heap) !! l = None ->
      head_step (EChanNew (EVal (VInt zcap))) σ [] (EVal (VLoc l))
        (mkState (<[l := HOChan (Z.to_nat zcap) [] false]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepChanSendOk l cap buf v σ :
      is_panic v = false ->
      σ.(st_heap) !! l = Some (HOChan cap buf false) ->
      (length buf < cap)%nat ->
      head_step (EChanSend (EVal (VLoc l)) (EVal v)) σ [] (EVal (VOk VUnit))
        (mkState (<[l := HOChan cap (buf ++ [v]) false]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepChanSendWait l cap buf v σ :
      is_panic v = false ->
      σ.(st_heap) !! l = Some (HOChan cap buf false) ->
      (cap <= length buf)%nat ->
      head_step (EChanSend (EVal (VLoc l)) (EVal v)) σ []
        (EChanSend (EVal (VLoc l)) (EVal v)) σ []
  | StepChanSendClosed l cap buf v σ :
      is_panic v = false ->
      σ.(st_heap) !! l = Some (HOChan cap buf true) ->
      head_step (EChanSend (EVal (VLoc l)) (EVal v)) σ [] (EVal (VErr "closed")) σ []
  | StepChanRecvItem l cap v rest closed σ :
      σ.(st_heap) !! l = Some (HOChan cap (v :: rest) closed) ->
      head_step (EChanRecv (EVal (VLoc l))) σ [] (EVal (VSome v))
        (mkState (<[l := HOChan cap rest closed]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepChanRecvWait l cap σ :
      σ.(st_heap) !! l = Some (HOChan cap [] false) ->
      head_step (EChanRecv (EVal (VLoc l))) σ []
        (EChanRecv (EVal (VLoc l))) σ []
  | StepChanRecvClosedEmpty l cap σ :
      σ.(st_heap) !! l = Some (HOChan cap [] true) ->
      head_step (EChanRecv (EVal (VLoc l))) σ [] (EVal VNone) σ []
  | StepChanClose l cap buf closed σ :
      σ.(st_heap) !! l = Some (HOChan cap buf closed) ->
      head_step (EChanClose (EVal (VLoc l))) σ [] (EVal VUnit)
        (mkState (<[l := HOChan cap buf true]> σ.(st_heap))
                 σ.(st_scopes) σ.(st_tasks) σ.(st_async_scopes)
                 σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []

  (* async.scope + Task[T: Sendable] with LIFO cancellation *)
  | StepAsyncScopeEnter x body σ :
      let sid := σ.(st_next_sid) in
      σ.(st_async_scopes) !! sid = None ->
      head_step (EAsyncScope x body) σ []
        (EAsyncScopeEnd sid (subst' x (VScope sid) body))
        (mkState σ.(st_heap) σ.(st_scopes) σ.(st_tasks)
                 (<[sid := []]> σ.(st_async_scopes))
                 σ.(st_next_tid) (S sid) σ.(st_cancel_log)) []
  | StepSpawn sid kids body σ :
      let tid := σ.(st_next_tid) in
      σ.(st_async_scopes) !! sid = Some kids ->
      σ.(st_tasks) !! tid = None ->
      head_step (ESpawn (EVal (VScope sid)) body) σ []
        (EVal (VTask tid))
        (mkState σ.(st_heap) σ.(st_scopes)
                 (<[tid := TRunning]> σ.(st_tasks))
                 (<[sid := tid :: kids]> σ.(st_async_scopes))
                 (S tid) σ.(st_next_sid) σ.(st_cancel_log))
        [ETaskRun tid body]
  | StepTaskRunOk tid v σ :
      is_panic v = false ->
      σ.(st_tasks) !! tid = Some TRunning ->
      head_step (ETaskRun tid (EVal v)) σ [] (EVal VUnit)
        (mkState σ.(st_heap) σ.(st_scopes)
                 (<[tid := TDone v]> σ.(st_tasks))
                 σ.(st_async_scopes) σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepTaskRunCancel tid σ :
      σ.(st_tasks) !! tid = Some TRunning ->
      head_step (ETaskRun tid (EVal (VPanic cancel_msg))) σ [] (EVal VUnit)
        (mkState σ.(st_heap) σ.(st_scopes)
                 (<[tid := TCancelled]> σ.(st_tasks))
                 σ.(st_async_scopes) σ.(st_next_tid) σ.(st_next_sid) (σ.(st_cancel_log) ++ [tid])) []
  | StepTaskRunPanic tid msg σ :
      msg ≠ cancel_msg ->
      σ.(st_tasks) !! tid = Some TRunning ->
      head_step (ETaskRun tid (EVal (VPanic msg))) σ [] (EVal VUnit)
        (mkState σ.(st_heap) σ.(st_scopes)
                 (<[tid := TPanicked msg]> σ.(st_tasks))
                 σ.(st_async_scopes) σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepTaskRunAlreadyCancelled tid v σ :
      σ.(st_tasks) !! tid = Some TCancelled ->
      head_step (ETaskRun tid (EVal v)) σ [] (EVal VUnit) σ []
  | StepTaskAwaitDone tid v σ :
      σ.(st_scopes) = ∅ ->
      σ.(st_tasks) !! tid = Some (TDone v) ->
      head_step (ETaskAwait (EVal (VTask tid))) σ [] (EVal v)
        (mkState σ.(st_heap) σ.(st_scopes)
                 (<[tid := TJoined]> σ.(st_tasks))
                 σ.(st_async_scopes) σ.(st_next_tid) σ.(st_next_sid) σ.(st_cancel_log)) []
  | StepTaskAwaitWait tid σ :
      σ.(st_scopes) = ∅ ->
      σ.(st_tasks) !! tid = Some TRunning ->
      head_step (ETaskAwait (EVal (VTask tid))) σ []
        (ETaskAwait (EVal (VTask tid))) σ []
  | StepTaskAwaitCancelled tid σ :
      σ.(st_scopes) = ∅ ->
      σ.(st_tasks) !! tid = Some TCancelled ->
      head_step (ETaskAwait (EVal (VTask tid))) σ [] (EVal (VPanic cancel_msg)) σ []
  | StepTaskAwaitPanicked tid msg σ :
      σ.(st_scopes) = ∅ ->
      σ.(st_tasks) !! tid = Some (TPanicked msg) ->
      head_step (ETaskAwait (EVal (VTask tid))) σ [] (EVal (VPanic msg)) σ []
  | StepTaskCancelRunning tid σ :
      σ.(st_tasks) !! tid = Some TRunning ->
      head_step (ETaskCancel (EVal (VTask tid))) σ [] (EVal VUnit)
        (mkState σ.(st_heap) σ.(st_scopes)
                 (<[tid := TCancelled]> σ.(st_tasks))
                 σ.(st_async_scopes) σ.(st_next_tid) σ.(st_next_sid) (σ.(st_cancel_log) ++ [tid])) []
  | StepTaskCancelDone tid ts σ :
      σ.(st_tasks) !! tid = Some ts ->
      ts ≠ TRunning ->
      head_step (ETaskCancel (EVal (VTask tid))) σ [] (EVal VUnit) σ []
  | StepAsyncScopeExit sid kids v tasks' log' σ :
      σ.(st_async_scopes) !! sid = Some kids ->
      cancel_tasks_lifo kids σ.(st_tasks) σ.(st_cancel_log) = (tasks', log') ->
      head_step (EAsyncScopeEnd sid (EVal v)) σ [] (EVal v)
        (mkState σ.(st_heap) σ.(st_scopes) tasks'
                 (delete sid σ.(st_async_scopes))
                 σ.(st_next_tid) σ.(st_next_sid) log') []

  (* Explicit await (Law 3: forbidden while holding any scoped MutexGuard) *)
  | StepAwait v σ :
      is_panic v = false ->
      σ.(st_scopes) = ∅ ->
      head_step (EAwait (EVal v)) σ [] (EVal v) σ []
  | StepAwaitPanic msg σ :
      head_step (EAwait (EVal (VPanic msg))) σ [] (EVal (VPanic msg)) σ []

  (* Panic, defer, and cancellation-preserving recover *)
  | StepPanic msg σ :
      head_step (EPanic msg) σ [] (EVal (VPanic msg)) σ []
  | StepDeferEnter cleanup body σ :
      head_step (EDefer cleanup body) σ [] (EDeferEnd cleanup body) σ []
  | StepDeferEndOk cleanup v σ :
      is_panic v = false ->
      head_step (EDeferEnd cleanup (EVal v)) σ [] (EDeferReturn v cleanup) σ []
  | StepDeferEndPanic cleanup msg σ :
      head_step (EDeferEnd cleanup (EVal (VPanic msg))) σ [] (EDeferPropagate msg cleanup) σ []
  | StepDeferReturnOk rv cv σ :
      is_panic cv = false ->
      head_step (EDeferReturn rv (EVal cv)) σ [] (EVal rv) σ []
  | StepDeferReturnPanic rv msg σ :
      head_step (EDeferReturn rv (EVal (VPanic msg))) σ [] (EVal (VPanic msg)) σ []
  | StepDeferPropagateOk msg cv σ :
      is_panic cv = false ->
      head_step (EDeferPropagate msg (EVal cv)) σ [] (EVal (VPanic msg)) σ []
  | StepDeferPropagatePanic msg msg2 σ :
      head_step (EDeferPropagate msg (EVal (VPanic msg2))) σ [] (EVal (VPanic msg2)) σ []
  | StepRecoverEnter body σ :
      head_step (ERecover body) σ [] (ERecoverEnd body) σ []
  | StepRecoverOk v σ :
      is_panic v = false ->
      head_step (ERecoverEnd (EVal v)) σ [] (EVal (VOk v)) σ []
  | StepRecoverPanicCatch msg σ :
      msg ≠ cancel_msg ->
      head_step (ERecoverEnd (EVal (VPanic msg))) σ [] (EVal (VErr msg)) σ []
  | StepRecoverPanicCancel σ :
      head_step (ERecoverEnd (EVal (VPanic cancel_msg))) σ [] (EVal (VPanic cancel_msg)) σ [].

  Lemma fill_item_val Ki e : is_Some (to_val (fill_item Ki e)) -> is_Some (to_val e).
  Proof. intros [v ?]. destruct Ki; simplify_option_eq. Qed.

  Lemma fill_item_inj Ki : Inj (=) (=) (fill_item Ki).
  Proof. destruct Ki; intros ? ? H; simplify_eq; reflexivity. Qed.

  Lemma val_head_stuck e1 σ1 κ e2 σ2 efs :
    head_step e1 σ1 κ e2 σ2 efs -> to_val e1 = None.
  Proof. destruct 1; reflexivity. Qed.

  Lemma head_ctx_step_val Ki e σ1 κ e2 σ2 efs :
    head_step (fill_item Ki e) σ1 κ e2 σ2 efs -> is_Some (to_val e).
  Proof. destruct Ki; inversion 1; simplify_eq; eauto. Qed.

  Lemma fill_item_no_val_inj Ki1 Ki2 e1 e2 :
    to_val e1 = None -> to_val e2 = None ->
    fill_item Ki1 e1 = fill_item Ki2 e2 -> Ki1 = Ki2.
  Proof.
    destruct Ki1, Ki2; intros H1 H2 H; simpl in H; try discriminate;
      injection H; intros; subst; try reflexivity;
      exfalso; (discriminate H1 || discriminate H2).
  Qed.

  Lemma csl_ectxi_lang_mixin :
    EctxiLanguageMixin of_val to_val fill_item head_step.
  Proof.
    split; apply _ || eauto using to_of_val, of_to_val, val_head_stuck,
      fill_item_val, fill_item_inj, fill_item_no_val_inj, head_ctx_step_val.
  Qed.

  Canonical Structure csl_ectxi_lang := EctxiLanguage csl_ectxi_lang_mixin.
  Definition csl_lang : language := csl_ectxi_lang.

  (* Non-vacuity stuckness lemmas for Law 3, double-join UAF, and cancel preservation *)
  Lemma await_stuck_when_mutex_held v σ :
    is_panic v = false ->
    σ.(st_scopes) ≠ ∅ ->
    forall κ e2 σ2 efs, ~ head_step (EAwait (EVal v)) σ κ e2 σ2 efs.
  Proof.
    intros Hnp Hne κ e2 σ2 efs Hstep.
    inversion Hstep; subst; [contradiction | discriminate Hnp].
  Qed.

  Lemma task_await_stuck_when_mutex_held tid σ :
    σ.(st_scopes) ≠ ∅ ->
    forall κ e2 σ2 efs, ~ head_step (ETaskAwait (EVal (VTask tid))) σ κ e2 σ2 efs.
  Proof.
    intros Hne κ e2 σ2 efs Hstep.
    inversion Hstep; subst; contradiction.
  Qed.

  Lemma task_await_stuck_after_join tid σ :
    σ.(st_tasks) !! tid = Some TJoined ->
    forall κ e2 σ2 efs, ~ head_step (ETaskAwait (EVal (VTask tid))) σ κ e2 σ2 efs.
  Proof.
    intros Hjoin κ e2 σ2 efs Hstep.
    inversion Hstep; subst; congruence.
  Qed.

  Lemma guard_get_stuck_after_unlock l v σ :
    σ.(st_heap) !! l = Some (HOMutex (MUnlocked v)) ->
    forall κ e2 σ2 efs, ~ head_step (EGuardGet (EVal (VGuard l))) σ κ e2 σ2 efs.
  Proof.
    intros Hlk κ e2 σ2 efs Hstep.
    inversion Hstep; subst; congruence.
  Qed.

  Lemma recover_never_swallows_cancel σ κ e2 σ2 efs :
    head_step (ERecoverEnd (EVal (VPanic cancel_msg))) σ κ e2 σ2 efs ->
    e2 = EVal (VPanic cancel_msg) ∧ σ2 = σ ∧ efs = [].
  Proof.
    intros Hstep. inversion Hstep; subst; [discriminate | contradiction | auto].
  Qed.

End KeelCSL.
