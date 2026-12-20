(** KeelLang: Core v0.3 Operational Semantics for FV-1 (5-Axis Core).

    Models all five orthogonal axes of Keel Core v0.3:
    - Axis 1: Primitives, tuples, nominal records (+ .copy), nominal enums (+ match),
              immutable List/Bytes, mutable class/MutList, second-class scoped mut
              builders (O(1) freeze on build exit), and scoped ByteSlice fat handles
              (VFatHandle base off len) surviving synchronous allocations.
    - Axis 2: Data ⊂ Sendable capability chain (closures distinguish Sendable fn).
    - Axis 3: Effect rows / {IO, Async, Mut, e}, observable IO trace (st_io),
              explicit suspension counter (st_susp), and runtime Law 3 enforcement
              (EAwait gets stuck whenever any scoped handle is active in st_scopes).
    - Axis 4: Explicit interface/witness dictionary construction (EDict2) and
              method dispatch (EDispatch). *)

From stdpp Require Import binders strings gmap list.
From iris.program_logic Require Import language ectx_language ectxi_language.

Module KeelLang.

  Definition loc := positive.

  Inductive bin_op : Set :=
  | OpAdd
  | OpEq
  | OpLt.

  Inductive val : Type :=
  | VUnit
  | VBool (b : bool)
  | VInt (z : Z)
  | VLoc (l : loc)
  | VFatHandle (base : loc) (off : nat) (len : nat)
  | VClosure (sendable : bool) (f x : binder) (body : expr)
  | VDict (m1 : string) (v1 : val) (m2 : string) (v2 : val)

  with expr : Type :=
  | EVal (v : val)
  | EVar (x : string)
  | ELet (x : binder) (e1 e2 : expr)
  | EIf (c t f : expr)
  | EBinOp (op : bin_op) (e1 e2 : expr)
  (* Axis 1: Tuples, Records, Enums *)
  | ETuple (e1 e2 : expr)
  | EProj (idx : nat) (e : expr)
  | ERecord (rname f1 f2 : string) (e1 e2 : expr)
  | EField (e : expr) (fname : string)
  | ECopy (e : expr) (fname : string) (v : expr)
  | EEnum (ename tag : string) (e : expr)
  | EMatch (scrut : expr)
           (tag1 : string) (x1 : binder) (b1 : expr)
           (tag2 : string) (x2 : binder) (b2 : expr)
  (* Axis 1: Immutable & Mutable Collections + Class *)
  | EListNil
  | EListCons (hd tl : expr)
  | EListGet (lst idx : expr)
  | EBytesNew (bs : list Z)
  | EBytesLen (e : expr)
  | EMutListNew
  | EMutListPush (lst v : expr)
  | EMutListGet (lst idx : expr)
  | EClassNew (cname fname : string) (e : expr)
  | EClassGet (e : expr) (fname : string)
  | EClassSet (e : expr) (fname : string) (v : expr)
  (* Closures & Application *)
  | ELam (sendable : bool) (f x : binder) (body : expr)
  | EApp (e1 e2 : expr)
  (* Axis 1: Scoped Builders, Fat-Handle ByteSlice, Sync Alloc Safepoint *)
  | EBuildBytes (x : binder) (body : expr)
  | EBuildBytesEnd (l : loc) (body : expr)
  | EBytesPush (b byte : expr)
  | EWithSlice (src off len : expr) (x : binder) (body : expr)
  | EWithSliceEnd (base : loc) (body : expr)
  | ESliceRead (h idx : expr)
  | EScopedCall2 (x1 x2 : binder) (body : expr) (arg1 arg2 : expr)
  | EAllocSync (e : expr)
  (* Axis 3: Effects *)
  | EIo (e : expr)
  | EAwait (e : expr)
  (* Axis 4: Interface / Witness Dictionaries & Dispatch *)
  | EDict2 (m1 : string) (e1 : expr) (m2 : string) (e2 : expr)
  | EDispatch (dict : expr) (mname : string) (arg : expr).

  Inductive imm_obj : Type :=
  | IOTuple (v1 v2 : val)
  | IORecord (rname f1 : string) (v1 : val) (f2 : string) (v2 : val)
  | IOEnum (ename tag : string) (payload : val)
  | IOList (elems : list val)
  | IOBytes (bs : list Z).

  Inductive heap_obj : Type :=
  | HOImm (ov : imm_obj)
  | HOClass (cname fname : string) (v : val)
  | HOMutList (elems : list val)
  | HOByteBuilder (active : bool) (bs : list Z).

  Record state : Type := mkState {
    st_heap : gmap loc heap_obj;
    st_io : list Z;
    st_susp : nat;
    st_scopes : gmap loc nat;
    st_alloc_epoch : nat;
  }.

  Definition empty_state : state := mkState ∅ [] 0 ∅ 0.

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

  Definition of_val (v : val) : expr := EVal v.

  Definition to_val (e : expr) : option val :=
    match e with
    | EVal v => Some v
    | _ => None
    end.

  Lemma to_of_val v : to_val (of_val v) = Some v.
  Proof. reflexivity. Qed.

  Lemma of_to_val e v : to_val e = Some v -> of_val v = e.
  Proof. destruct e; simpl; try congruence. intros [= ->]. reflexivity. Qed.

  (* Capture-avoiding substitution for closed values *)
  Fixpoint subst (x : string) (v : val) (e : expr) : expr :=
    match e with
    | EVal _ => e
    | EVar y => if decide (x = y) then EVal v else EVar y
    | ELet b e1 e2 =>
        ELet b (subst x v e1)
          (if decide (BNamed x = b) then e2 else subst x v e2)
    | EIf c t f => EIf (subst x v c) (subst x v t) (subst x v f)
    | EBinOp op e1 e2 => EBinOp op (subst x v e1) (subst x v e2)
    | ETuple e1 e2 => ETuple (subst x v e1) (subst x v e2)
    | EProj i e1 => EProj i (subst x v e1)
    | ERecord rn f1 f2 e1 e2 => ERecord rn f1 f2 (subst x v e1) (subst x v e2)
    | EField e1 fn => EField (subst x v e1) fn
    | ECopy e1 fn e2 => ECopy (subst x v e1) fn (subst x v e2)
    | EEnum en tg e1 => EEnum en tg (subst x v e1)
    | EMatch sc t1 b1 e1 t2 b2 e2 =>
        EMatch (subst x v sc)
          t1 b1 (if decide (BNamed x = b1) then e1 else subst x v e1)
          t2 b2 (if decide (BNamed x = b2) then e2 else subst x v e2)
    | EListNil => EListNil
    | EListCons e1 e2 => EListCons (subst x v e1) (subst x v e2)
    | EListGet e1 e2 => EListGet (subst x v e1) (subst x v e2)
    | EBytesNew bs => EBytesNew bs
    | EBytesLen e1 => EBytesLen (subst x v e1)
    | EMutListNew => EMutListNew
    | EMutListPush e1 e2 => EMutListPush (subst x v e1) (subst x v e2)
    | EMutListGet e1 e2 => EMutListGet (subst x v e1) (subst x v e2)
    | EClassNew cn fn e1 => EClassNew cn fn (subst x v e1)
    | EClassGet e1 fn => EClassGet (subst x v e1) fn
    | EClassSet e1 fn e2 => EClassSet (subst x v e1) fn (subst x v e2)
    | ELam s f b body =>
        ELam s f b
          (if decide (BNamed x = f ∨ BNamed x = b) then body else subst x v body)
    | EApp e1 e2 => EApp (subst x v e1) (subst x v e2)
    | EBuildBytes b body =>
        EBuildBytes b (if decide (BNamed x = b) then body else subst x v body)
    | EBuildBytesEnd l body => EBuildBytesEnd l (subst x v body)
    | EBytesPush e1 e2 => EBytesPush (subst x v e1) (subst x v e2)
    | EWithSlice src off len b body =>
        EWithSlice (subst x v src) (subst x v off) (subst x v len) b
          (if decide (BNamed x = b) then body else subst x v body)
    | EWithSliceEnd base body => EWithSliceEnd base (subst x v body)
    | ESliceRead e1 e2 => ESliceRead (subst x v e1) (subst x v e2)
    | EScopedCall2 b1 b2 body a1 a2 =>
        EScopedCall2 b1 b2
          (if decide (BNamed x = b1 ∨ BNamed x = b2) then body else subst x v body)
          (subst x v a1) (subst x v a2)
    | EAllocSync e1 => EAllocSync (subst x v e1)
    | EIo e1 => EIo (subst x v e1)
    | EAwait e1 => EAwait (subst x v e1)
    | EDict2 m1 e1 m2 e2 => EDict2 m1 (subst x v e1) m2 (subst x v e2)
    | EDispatch e1 mn e2 => EDispatch (subst x v e1) mn (subst x v e2)
    end.

  Definition subst' (b : binder) (v : val) (e : expr) : expr :=
    match b with
    | BAnon => e
    | BNamed x => subst x v e
    end.

  Fixpoint subst_map (vs : gmap string val) (e : expr) : expr :=
    match e with
    | EVal _ => e
    | EVar y => match vs !! y with Some v => EVal v | None => EVar y end
    | ELet b e1 e2 =>
        ELet b (subst_map vs e1) (subst_map (binder_delete b vs) e2)
    | EIf c t f => EIf (subst_map vs c) (subst_map vs t) (subst_map vs f)
    | EBinOp op e1 e2 => EBinOp op (subst_map vs e1) (subst_map vs e2)
    | ETuple e1 e2 => ETuple (subst_map vs e1) (subst_map vs e2)
    | EProj i e1 => EProj i (subst_map vs e1)
    | ERecord rn f1 f2 e1 e2 => ERecord rn f1 f2 (subst_map vs e1) (subst_map vs e2)
    | EField e1 fn => EField (subst_map vs e1) fn
    | ECopy e1 fn e2 => ECopy (subst_map vs e1) fn (subst_map vs e2)
    | EEnum en tg e1 => EEnum en tg (subst_map vs e1)
    | EMatch sc t1 b1 e1 t2 b2 e2 =>
        EMatch (subst_map vs sc)
          t1 b1 (subst_map (binder_delete b1 vs) e1)
          t2 b2 (subst_map (binder_delete b2 vs) e2)
    | EListNil => EListNil
    | EListCons e1 e2 => EListCons (subst_map vs e1) (subst_map vs e2)
    | EListGet e1 e2 => EListGet (subst_map vs e1) (subst_map vs e2)
    | EBytesNew bs => EBytesNew bs
    | EBytesLen e1 => EBytesLen (subst_map vs e1)
    | EMutListNew => EMutListNew
    | EMutListPush e1 e2 => EMutListPush (subst_map vs e1) (subst_map vs e2)
    | EMutListGet e1 e2 => EMutListGet (subst_map vs e1) (subst_map vs e2)
    | EClassNew cn fn e1 => EClassNew cn fn (subst_map vs e1)
    | EClassGet e1 fn => EClassGet (subst_map vs e1) fn
    | EClassSet e1 fn e2 => EClassSet (subst_map vs e1) fn (subst_map vs e2)
    | ELam s f b body =>
        ELam s f b (subst_map (binder_delete b (binder_delete f vs)) body)
    | EApp e1 e2 => EApp (subst_map vs e1) (subst_map vs e2)
    | EBuildBytes b body => EBuildBytes b (subst_map (binder_delete b vs) body)
    | EBuildBytesEnd l body => EBuildBytesEnd l (subst_map vs body)
    | EBytesPush e1 e2 => EBytesPush (subst_map vs e1) (subst_map vs e2)
    | EWithSlice src off len b body =>
        EWithSlice (subst_map vs src) (subst_map vs off) (subst_map vs len) b
          (subst_map (binder_delete b vs) body)
    | EWithSliceEnd base body => EWithSliceEnd base (subst_map vs body)
    | ESliceRead e1 e2 => ESliceRead (subst_map vs e1) (subst_map vs e2)
    | EScopedCall2 b1 b2 body a1 a2 =>
        EScopedCall2 b1 b2 (subst_map (binder_delete b2 (binder_delete b1 vs)) body)
          (subst_map vs a1) (subst_map vs a2)
    | EAllocSync e1 => EAllocSync (subst_map vs e1)
    | EIo e1 => EIo (subst_map vs e1)
    | EAwait e1 => EAwait (subst_map vs e1)
    | EDict2 m1 e1 m2 e2 => EDict2 m1 (subst_map vs e1) m2 (subst_map vs e2)
    | EDispatch e1 mn e2 => EDispatch (subst_map vs e1) mn (subst_map vs e2)
    end.

  Lemma subst_map_empty e : subst_map ∅ e = e.
  Proof.
    induction e; simpl;
      repeat match goal with
      | |- context[binder_delete ?b ∅] => rewrite binder_delete_empty
      end;
      try congruence.
    rewrite lookup_empty. reflexivity.
  Qed.

  Lemma subst_map_insert x v vs e :
    subst_map (<[x := v]> vs) e = subst x v (subst_map (delete x vs) e).
  Proof.
    revert vs.
    induction e; intros vs; simpl; try congruence.
    - (* EVar *)
      destruct (decide (x = x0)) as [->|Hne].
      + rewrite lookup_insert_eq lookup_delete_eq. simpl.
        rewrite decide_True //.
      + rewrite lookup_insert_ne // lookup_delete_ne //.
        destruct (vs !! x0) eqn:Hlk; simpl; [reflexivity|].
        rewrite decide_False //.
    - (* ELet *)
      rewrite IHe1. f_equal.
      destruct x0 as [|y]; simpl; [apply IHe2|].
      destruct (decide (x = y)) as [->|Hne].
      + rewrite delete_insert_eq delete_delete_eq decide_True //.
      + rewrite delete_insert_ne // delete_delete decide_False; [apply IHe2|congruence].
    - (* EMatch *)
      rewrite IHe1. f_equal.
      + destruct x1 as [|y]; simpl; [apply IHe2|].
        destruct (decide (x = y)) as [->|Hne].
        * rewrite delete_insert_eq delete_delete_eq decide_True //.
        * rewrite delete_insert_ne // delete_delete decide_False; [apply IHe2|congruence].
      + destruct x2 as [|y]; simpl; [apply IHe3|].
        destruct (decide (x = y)) as [->|Hne].
        * rewrite delete_insert_eq delete_delete_eq decide_True //.
        * rewrite delete_insert_ne // delete_delete decide_False; [apply IHe3|congruence].
    - (* ELam *)
      f_equal.
      destruct f as [|yf], x0 as [|yx]; simpl.
      + apply IHe.
      + destruct (decide (x = yx)) as [->|Hne].
        * rewrite delete_insert_eq delete_delete_eq decide_True; [reflexivity|right; reflexivity].
        * rewrite delete_insert_ne // delete_delete decide_False; [apply IHe|intros [H|H]; congruence].
      + destruct (decide (x = yf)) as [->|Hne].
        * rewrite delete_insert_eq delete_delete_eq decide_True; [reflexivity|left; reflexivity].
        * rewrite delete_insert_ne // delete_delete decide_False; [apply IHe|intros [H|H]; congruence].
      + destruct (decide (x = yx)) as [->|Hne1].
        * destruct (decide (yx = yf)) as [->|Hne2].
          { rewrite delete_insert_eq delete_delete_eq delete_delete_eq decide_True; [reflexivity|right; reflexivity]. }
          { rewrite delete_insert_ne // delete_insert_eq (delete_delete _ yf yx) delete_delete_eq (delete_delete _ yx yf) decide_True; [reflexivity|right; reflexivity]. }
        * destruct (decide (x = yf)) as [->|Hne2].
          { rewrite delete_insert_eq delete_delete_eq decide_True; [reflexivity|left; reflexivity]. }
          { rewrite delete_insert_ne // delete_insert_ne // (delete_delete _ yf x) (delete_delete _ yx x).
            rewrite decide_False; [apply IHe|intros [H|H]; congruence]. }
    - (* EBuildBytes *)
      f_equal.
      destruct x0 as [|y]; simpl; [apply IHe|].
      destruct (decide (x = y)) as [->|Hne].
      + rewrite delete_insert_eq delete_delete_eq decide_True //.
      + rewrite delete_insert_ne // delete_delete decide_False; [apply IHe|congruence].
    - (* EWithSlice *)
      rewrite IHe1 IHe2 IHe3. f_equal.
      destruct x0 as [|y]; simpl; [apply IHe4|].
      destruct (decide (x = y)) as [->|Hne].
      + rewrite delete_insert_eq delete_delete_eq decide_True //.
      + rewrite delete_insert_ne // delete_delete decide_False; [apply IHe4|congruence].
    - (* EScopedCall2 *)
      rewrite IHe2 IHe3. f_equal.
      destruct x1 as [|y1], x2 as [|y2]; simpl.
      + apply IHe1.
      + destruct (decide (x = y2)) as [->|Hne].
        * rewrite delete_insert_eq delete_delete_eq decide_True; [reflexivity|right; reflexivity].
        * rewrite delete_insert_ne // delete_delete decide_False; [apply IHe1|intros [H|H]; congruence].
      + destruct (decide (x = y1)) as [->|Hne].
        * rewrite delete_insert_eq delete_delete_eq decide_True; [reflexivity|left; reflexivity].
        * rewrite delete_insert_ne // delete_delete decide_False; [apply IHe1|intros [H|H]; congruence].
      + destruct (decide (x = y2)) as [->|Hne1].
        * destruct (decide (y2 = y1)) as [->|Hne2].
          { rewrite delete_insert_eq delete_delete_eq delete_delete_eq decide_True; [reflexivity|right; reflexivity]. }
          { rewrite delete_insert_ne // delete_insert_eq (delete_delete _ y1 y2) delete_delete_eq (delete_delete _ y2 y1) decide_True; [reflexivity|right; reflexivity]. }
        * destruct (decide (x = y1)) as [->|Hne2].
          { rewrite delete_insert_eq delete_delete_eq decide_True; [reflexivity|left; reflexivity]. }
          { rewrite delete_insert_ne // delete_insert_ne // (delete_delete _ y1 x) (delete_delete _ y2 x).
            rewrite decide_False; [apply IHe1|intros [H|H]; congruence]. }
  Qed.

  Lemma subst_map_binder_insert b v vs e :
    subst_map (binder_insert b v vs) e = subst' b v (subst_map (binder_delete b vs) e).
  Proof.
    destruct b as [|x]; simpl; [reflexivity | apply subst_map_insert].
  Qed.

  Lemma subst_subst_eq x v1 v2 e :
    subst x v2 (subst x v1 e) = subst x v1 e.
  Proof.
    induction e; simpl; try congruence;
      repeat match goal with
      | |- context[decide (?P)] => destruct (decide P); simpl; try congruence
      end.
  Qed.

  Lemma subst_subst_ne x1 v1 x2 v2 e :
    x1 ≠ x2 ->
    subst x2 v2 (subst x1 v1 e) = subst x1 v1 (subst x2 v2 e).
  Proof.
    intros Hne.
    induction e; simpl; try congruence;
      repeat match goal with
      | |- context[decide (?P)] => destruct (decide P); simpl; try congruence
      end.
  Qed.

  Lemma binder_delete_commute {A} b1 b2 (m : gmap string A) :
    binder_delete b1 (binder_delete b2 m) = binder_delete b2 (binder_delete b1 m).
  Proof.
    destruct b1 as [|x1], b2 as [|x2]; simpl; try reflexivity.
    apply delete_delete.
  Qed.

  Lemma subst_map_binder_insert_2 b1 v1 b2 v2 vs e :
    subst_map (binder_insert b1 v1 (binder_insert b2 v2 vs)) e =
    subst' b2 v2 (subst' b1 v1 (subst_map (binder_delete b2 (binder_delete b1 vs)) e)).
  Proof.
    destruct b1 as [|x1], b2 as [|x2]; simpl; try reflexivity.
    - apply subst_map_insert.
    - apply subst_map_insert.
    - rewrite subst_map_insert.
      destruct (decide (x1 = x2)) as [->|Hne].
      + rewrite delete_insert_eq delete_delete_eq.
        rewrite subst_subst_eq. reflexivity.
      + rewrite delete_insert_ne // subst_map_insert delete_delete.
        rewrite subst_subst_ne //.
  Qed.

  (* Call-by-value left-to-right evaluation contexts *)
  Inductive ectx_item : Type :=
  | LetCtx (x : binder) (e2 : expr)
  | IfCtx (t f : expr)
  | BinOpLCtx (op : bin_op) (e2 : expr)
  | BinOpRCtx (op : bin_op) (v1 : val)
  | TupleLCtx (e2 : expr)
  | TupleRCtx (v1 : val)
  | ProjCtx (idx : nat)
  | RecordLCtx (rname f1 f2 : string) (e2 : expr)
  | RecordRCtx (rname f1 f2 : string) (v1 : val)
  | FieldCtx (fname : string)
  | CopyLCtx (fname : string) (e2 : expr)
  | CopyRCtx (v1 : val) (fname : string)
  | EnumCtx (ename tag : string)
  | MatchCtx (tag1 : string) (x1 : binder) (b1 : expr)
             (tag2 : string) (x2 : binder) (b2 : expr)
  | ListConsLCtx (e2 : expr)
  | ListConsRCtx (v1 : val)
  | ListGetLCtx (e2 : expr)
  | ListGetRCtx (v1 : val)
  | BytesLenCtx
  | MutListPushLCtx (e2 : expr)
  | MutListPushRCtx (v1 : val)
  | MutListGetLCtx (e2 : expr)
  | MutListGetRCtx (v1 : val)
  | ClassNewCtx (cname fname : string)
  | ClassGetCtx (fname : string)
  | ClassSetLCtx (fname : string) (e2 : expr)
  | ClassSetRCtx (v1 : val) (fname : string)
  | AppLCtx (e2 : expr)
  | AppRCtx (v1 : val)
  | BuildBytesEndCtx (l : loc)
  | BytesPushLCtx (e2 : expr)
  | BytesPushRCtx (v1 : val)
  | WithSliceSrcCtx (off len : expr) (x : binder) (body : expr)
  | WithSliceOffCtx (vsrc : val) (len : expr) (x : binder) (body : expr)
  | WithSliceLenCtx (vsrc voff : val) (x : binder) (body : expr)
  | WithSliceEndCtx (base : loc)
  | SliceReadLCtx (e2 : expr)
  | SliceReadRCtx (v1 : val)
  | ScopedCall2LCtx (x1 x2 : binder) (body : expr) (arg2 : expr)
  | ScopedCall2RCtx (x1 x2 : binder) (body : expr) (v1 : val)
  | AllocSyncCtx
  | IoCtx
  | AwaitCtx
  | Dict2LCtx (m1 : string) (m2 : string) (e2 : expr)
  | Dict2RCtx (m1 : string) (v1 : val) (m2 : string)
  | DispatchLCtx (mname : string) (arg : expr)
  | DispatchRCtx (vdict : val) (mname : string).

  Definition fill_item (Ki : ectx_item) (e : expr) : expr :=
    match Ki with
    | LetCtx x e2 => ELet x e e2
    | IfCtx t f => EIf e t f
    | BinOpLCtx op e2 => EBinOp op e e2
    | BinOpRCtx op v1 => EBinOp op (EVal v1) e
    | TupleLCtx e2 => ETuple e e2
    | TupleRCtx v1 => ETuple (EVal v1) e
    | ProjCtx i => EProj i e
    | RecordLCtx rn f1 f2 e2 => ERecord rn f1 f2 e e2
    | RecordRCtx rn f1 f2 v1 => ERecord rn f1 f2 (EVal v1) e
    | FieldCtx fn => EField e fn
    | CopyLCtx fn e2 => ECopy e fn e2
    | CopyRCtx v1 fn => ECopy (EVal v1) fn e
    | EnumCtx en tg => EEnum en tg e
    | MatchCtx t1 x1 b1 t2 x2 b2 => EMatch e t1 x1 b1 t2 x2 b2
    | ListConsLCtx e2 => EListCons e e2
    | ListConsRCtx v1 => EListCons (EVal v1) e
    | ListGetLCtx e2 => EListGet e e2
    | ListGetRCtx v1 => EListGet (EVal v1) e
    | BytesLenCtx => EBytesLen e
    | MutListPushLCtx e2 => EMutListPush e e2
    | MutListPushRCtx v1 => EMutListPush (EVal v1) e
    | MutListGetLCtx e2 => EMutListGet e e2
    | MutListGetRCtx v1 => EMutListGet (EVal v1) e
    | ClassNewCtx cn fn => EClassNew cn fn e
    | ClassGetCtx fn => EClassGet e fn
    | ClassSetLCtx fn e2 => EClassSet e fn e2
    | ClassSetRCtx v1 fn => EClassSet (EVal v1) fn e
    | AppLCtx e2 => EApp e e2
    | AppRCtx v1 => EApp (EVal v1) e
    | BuildBytesEndCtx l => EBuildBytesEnd l e
    | BytesPushLCtx e2 => EBytesPush e e2
    | BytesPushRCtx v1 => EBytesPush (EVal v1) e
    | WithSliceSrcCtx off len x body => EWithSlice e off len x body
    | WithSliceOffCtx vsrc len x body => EWithSlice (EVal vsrc) e len x body
    | WithSliceLenCtx vsrc voff x body => EWithSlice (EVal vsrc) (EVal voff) e x body
    | WithSliceEndCtx base => EWithSliceEnd base e
    | SliceReadLCtx e2 => ESliceRead e e2
    | SliceReadRCtx v1 => ESliceRead (EVal v1) e
    | ScopedCall2LCtx x1 x2 body a2 => EScopedCall2 x1 x2 body e a2
    | ScopedCall2RCtx x1 x2 body v1 => EScopedCall2 x1 x2 body (EVal v1) e
    | AllocSyncCtx => EAllocSync e
    | IoCtx => EIo e
    | AwaitCtx => EAwait e
    | Dict2LCtx m1 m2 e2 => EDict2 m1 e m2 e2
    | Dict2RCtx m1 v1 m2 => EDict2 m1 (EVal v1) m2 e
    | DispatchLCtx mn arg => EDispatch e mn arg
    | DispatchRCtx vdict mn => EDispatch (EVal vdict) mn e
    end.

  Definition eval_bin_op (op : bin_op) (v1 v2 : val) : option val :=
    match op, v1, v2 with
    | OpAdd, VInt n1, VInt n2 => Some (VInt (n1 + n2)%Z)
    | OpLt, VInt n1, VInt n2 => Some (VBool (bool_decide (n1 < n2)%Z))
    | OpEq, VInt n1, VInt n2 => Some (VBool (bool_decide (n1 = n2)))
    | OpEq, VBool b1, VBool b2 => Some (VBool (bool_decide (b1 = b2)))
    | OpEq, VUnit, VUnit => Some (VBool true)
    | _, _, _ => None
    end.

  Inductive head_step : expr -> state -> list Empty_set -> expr -> state -> list expr -> Prop :=
  | StepLet x v e2 σ :
      head_step (ELet x (EVal v) e2) σ [] (subst' x v e2) σ []
  | StepIfTrue t f σ :
      head_step (EIf (EVal (VBool true)) t f) σ [] t σ []
  | StepIfFalse t f σ :
      head_step (EIf (EVal (VBool false)) t f) σ [] f σ []
  | StepBinOp op v1 v2 vr σ :
      eval_bin_op op v1 v2 = Some vr ->
      head_step (EBinOp op (EVal v1) (EVal v2)) σ [] (EVal vr) σ []
  (* Tuples *)
  | StepTuple v1 v2 l σ :
      σ.(st_heap) !! l = None ->
      head_step (ETuple (EVal v1) (EVal v2)) σ [] (EVal (VLoc l))
        (mkState (<[l := HOImm (IOTuple v1 v2)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepProj0 l v1 v2 σ :
      σ.(st_heap) !! l = Some (HOImm (IOTuple v1 v2)) ->
      head_step (EProj 0 (EVal (VLoc l))) σ [] (EVal v1) σ []
  | StepProj1 l v1 v2 σ :
      σ.(st_heap) !! l = Some (HOImm (IOTuple v1 v2)) ->
      head_step (EProj 1 (EVal (VLoc l))) σ [] (EVal v2) σ []
  (* Nominal records & .copy *)
  | StepRecord rn f1 f2 v1 v2 l σ :
      σ.(st_heap) !! l = None ->
      head_step (ERecord rn f1 f2 (EVal v1) (EVal v2)) σ [] (EVal (VLoc l))
        (mkState (<[l := HOImm (IORecord rn f1 v1 f2 v2)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepField1 l rn f1 v1 f2 v2 σ :
      σ.(st_heap) !! l = Some (HOImm (IORecord rn f1 v1 f2 v2)) ->
      head_step (EField (EVal (VLoc l)) f1) σ [] (EVal v1) σ []
  | StepField2 l rn f1 v1 f2 v2 σ :
      σ.(st_heap) !! l = Some (HOImm (IORecord rn f1 v1 f2 v2)) ->
      f2 ≠ f1 ->
      head_step (EField (EVal (VLoc l)) f2) σ [] (EVal v2) σ []
  | StepCopy1 l l' rn f1 v1 f2 v2 v' σ :
      σ.(st_heap) !! l = Some (HOImm (IORecord rn f1 v1 f2 v2)) ->
      σ.(st_heap) !! l' = None ->
      head_step (ECopy (EVal (VLoc l)) f1 (EVal v')) σ [] (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IORecord rn f1 v' f2 v2)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepCopy2 l l' rn f1 v1 f2 v2 v' σ :
      σ.(st_heap) !! l = Some (HOImm (IORecord rn f1 v1 f2 v2)) ->
      f2 ≠ f1 ->
      σ.(st_heap) !! l' = None ->
      head_step (ECopy (EVal (VLoc l)) f2 (EVal v')) σ [] (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IORecord rn f1 v1 f2 v')]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  (* Nominal enums & match *)
  | StepEnum en tg v l σ :
      σ.(st_heap) !! l = None ->
      head_step (EEnum en tg (EVal v)) σ [] (EVal (VLoc l))
        (mkState (<[l := HOImm (IOEnum en tg v)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepMatch1 l en t1 v x1 b1 t2 x2 b2 σ :
      σ.(st_heap) !! l = Some (HOImm (IOEnum en t1 v)) ->
      head_step (EMatch (EVal (VLoc l)) t1 x1 b1 t2 x2 b2) σ [] (subst' x1 v b1) σ []
  | StepMatch2 l en t1 t2 v x1 b1 x2 b2 σ :
      σ.(st_heap) !! l = Some (HOImm (IOEnum en t2 v)) ->
      t2 ≠ t1 ->
      head_step (EMatch (EVal (VLoc l)) t1 x1 b1 t2 x2 b2) σ [] (subst' x2 v b2) σ []
  (* Immutable List & Bytes *)
  | StepListNil l σ :
      σ.(st_heap) !! l = None ->
      head_step EListNil σ [] (EVal (VLoc l))
        (mkState (<[l := HOImm (IOList [])]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepListCons v ltl elems l σ :
      σ.(st_heap) !! ltl = Some (HOImm (IOList elems)) ->
      σ.(st_heap) !! l = None ->
      head_step (EListCons (EVal v) (EVal (VLoc ltl))) σ [] (EVal (VLoc l))
        (mkState (<[l := HOImm (IOList (v :: elems))]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepListGetSome l elems z v l' σ :
      σ.(st_heap) !! l = Some (HOImm (IOList elems)) ->
      (0 <= z)%Z ->
      elems !! Z.to_nat z = Some v ->
      σ.(st_heap) !! l' = None ->
      head_step (EListGet (EVal (VLoc l)) (EVal (VInt z))) σ [] (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IOEnum "Option" "Some" v)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepListGetNone l elems z l' σ :
      σ.(st_heap) !! l = Some (HOImm (IOList elems)) ->
      ((z < 0)%Z ∨ elems !! Z.to_nat z = None) ->
      σ.(st_heap) !! l' = None ->
      head_step (EListGet (EVal (VLoc l)) (EVal (VInt z))) σ [] (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IOEnum "Option" "None" VUnit)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepBytesNew bs l σ :
      σ.(st_heap) !! l = None ->
      head_step (EBytesNew bs) σ [] (EVal (VLoc l))
        (mkState (<[l := HOImm (IOBytes bs)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepBytesLenImm l bs σ :
      σ.(st_heap) !! l = Some (HOImm (IOBytes bs)) ->
      head_step (EBytesLen (EVal (VLoc l))) σ [] (EVal (VInt (Z.of_nat (length bs)))) σ []
  | StepBytesLenBld l bs σ :
      σ.(st_heap) !! l = Some (HOByteBuilder true bs) ->
      σ.(st_scopes) !! l ≠ None ->
      head_step (EBytesLen (EVal (VLoc l))) σ [] (EVal (VInt (Z.of_nat (length bs)))) σ []
  (* Mutable MutList & Class *)
  | StepMutListNew l σ :
      σ.(st_heap) !! l = None ->
      head_step EMutListNew σ [] (EVal (VLoc l))
        (mkState (<[l := HOMutList []]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepMutListPush l elems v σ :
      σ.(st_heap) !! l = Some (HOMutList elems) ->
      head_step (EMutListPush (EVal (VLoc l)) (EVal v)) σ [] (EVal VUnit)
        (mkState (<[l := HOMutList (elems ++ [v])]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) σ.(st_alloc_epoch)) []
  | StepMutListGetSome l elems z v l' σ :
      σ.(st_heap) !! l = Some (HOMutList elems) ->
      (0 <= z)%Z ->
      elems !! Z.to_nat z = Some v ->
      σ.(st_heap) !! l' = None ->
      head_step (EMutListGet (EVal (VLoc l)) (EVal (VInt z))) σ [] (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IOEnum "Option" "Some" v)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepMutListGetNone l elems z l' σ :
      σ.(st_heap) !! l = Some (HOMutList elems) ->
      ((z < 0)%Z ∨ elems !! Z.to_nat z = None) ->
      σ.(st_heap) !! l' = None ->
      head_step (EMutListGet (EVal (VLoc l)) (EVal (VInt z))) σ [] (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IOEnum "Option" "None" VUnit)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepClassNew cn fn v l σ :
      σ.(st_heap) !! l = None ->
      head_step (EClassNew cn fn (EVal v)) σ [] (EVal (VLoc l))
        (mkState (<[l := HOClass cn fn v]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepClassGet l cn fn v σ :
      σ.(st_heap) !! l = Some (HOClass cn fn v) ->
      head_step (EClassGet (EVal (VLoc l)) fn) σ [] (EVal v) σ []
  | StepClassSet l cn fn v v' σ :
      σ.(st_heap) !! l = Some (HOClass cn fn v) ->
      head_step (EClassSet (EVal (VLoc l)) fn (EVal v')) σ [] (EVal VUnit)
        (mkState (<[l := HOClass cn fn v']> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) σ.(st_alloc_epoch)) []
  (* Closures & Application *)
  | StepLam s f x body σ :
      head_step (ELam s f x body) σ [] (EVal (VClosure s f x body)) σ []
  | StepApp s f x body v σ :
      head_step (EApp (EVal (VClosure s f x body)) (EVal v)) σ []
        (subst' f (VClosure s f x body) (subst' x v body)) σ []
  (* Scoped Bytes Builder (O(1) freeze on build exit) *)
  | StepBuildBytesEnter x body l σ :
      σ.(st_heap) !! l = None ->
      σ.(st_scopes) !! l = None ->
      head_step (EBuildBytes x body) σ []
        (EBuildBytesEnd l (subst' x (VLoc l) body))
        (mkState (<[l := HOByteBuilder true []]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) (scope_inc l σ.(st_scopes)) (S σ.(st_alloc_epoch))) []
  | StepBuildBytesExit l bs v σ :
      σ.(st_heap) !! l = Some (HOByteBuilder true bs) ->
      σ.(st_scopes) !! l ≠ None ->
      head_step (EBuildBytesEnd l (EVal v)) σ [] (EVal (VLoc l))
        (mkState (<[l := HOImm (IOBytes bs)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) (scope_dec l σ.(st_scopes)) σ.(st_alloc_epoch)) []
  | StepBytesPush l bs z σ :
      σ.(st_heap) !! l = Some (HOByteBuilder true bs) ->
      σ.(st_scopes) !! l ≠ None ->
      head_step (EBytesPush (EVal (VLoc l)) (EVal (VInt z))) σ [] (EVal VUnit)
        (mkState (<[l := HOByteBuilder true (bs ++ [z])]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) σ.(st_alloc_epoch)) []
  (* Scoped ByteSlice Fat Handle (base, off, len) *)
  | StepWithSliceImm base bs zoff zlen x body σ :
      σ.(st_heap) !! base = Some (HOImm (IOBytes bs)) ->
      let off := if decide (0 <= zoff)%Z then Nat.min (Z.to_nat zoff) (length bs) else 0%nat in
      let len := if decide (0 <= zlen)%Z then Nat.min (Z.to_nat zlen) (length bs - off) else 0%nat in
      head_step (EWithSlice (EVal (VLoc base)) (EVal (VInt zoff)) (EVal (VInt zlen)) x body) σ []
        (EWithSliceEnd base (subst' x (VFatHandle base off len) body))
        (mkState σ.(st_heap) σ.(st_io) σ.(st_susp) (scope_inc base σ.(st_scopes)) σ.(st_alloc_epoch)) []
  | StepWithSliceBld base bs zoff zlen x body σ :
      σ.(st_heap) !! base = Some (HOByteBuilder true bs) ->
      σ.(st_scopes) !! base ≠ None ->
      let off := if decide (0 <= zoff)%Z then Nat.min (Z.to_nat zoff) (length bs) else 0%nat in
      let len := if decide (0 <= zlen)%Z then Nat.min (Z.to_nat zlen) (length bs - off) else 0%nat in
      head_step (EWithSlice (EVal (VLoc base)) (EVal (VInt zoff)) (EVal (VInt zlen)) x body) σ []
        (EWithSliceEnd base (subst' x (VFatHandle base off len) body))
        (mkState σ.(st_heap) σ.(st_io) σ.(st_susp) (scope_inc base σ.(st_scopes)) σ.(st_alloc_epoch)) []
  | StepWithSliceExit base v σ :
      σ.(st_scopes) !! base ≠ None ->
      head_step (EWithSliceEnd base (EVal v)) σ [] (EVal v)
        (mkState σ.(st_heap) σ.(st_io) σ.(st_susp) (scope_dec base σ.(st_scopes)) σ.(st_alloc_epoch)) []
  | StepSliceReadSome base off len bs zidx byte l' σ :
      σ.(st_scopes) !! base ≠ None ->
      (σ.(st_heap) !! base = Some (HOImm (IOBytes bs)) ∨
       σ.(st_heap) !! base = Some (HOByteBuilder true bs)) ->
      (off + len <= length bs)%nat ->
      (0 <= zidx)%Z ->
      (Z.to_nat zidx < len)%nat ->
      bs !! (off + Z.to_nat zidx)%nat = Some byte ->
      σ.(st_heap) !! l' = None ->
      head_step (ESliceRead (EVal (VFatHandle base off len)) (EVal (VInt zidx))) σ []
        (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IOEnum "Option" "Some" (VInt byte))]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  | StepSliceReadNone base off len bs zidx l' σ :
      σ.(st_scopes) !! base ≠ None ->
      (σ.(st_heap) !! base = Some (HOImm (IOBytes bs)) ∨
       σ.(st_heap) !! base = Some (HOByteBuilder true bs)) ->
      (off + len <= length bs)%nat ->
      ((zidx < 0)%Z ∨ (len <= Z.to_nat zidx)%nat) ->
      σ.(st_heap) !! l' = None ->
      head_step (ESliceRead (EVal (VFatHandle base off len)) (EVal (VInt zidx))) σ []
        (EVal (VLoc l'))
        (mkState (<[l' := HOImm (IOEnum "Option" "None" VUnit)]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  (* Law 2 Scoped 2-arg call: runtime check enforces distinct exclusive builder locations! *)
  | StepScopedCall2 x1 x2 body l1 l2 σ :
      l1 ≠ l2 ->
      σ.(st_scopes) !! l1 ≠ None ->
      σ.(st_scopes) !! l2 ≠ None ->
      head_step (EScopedCall2 x1 x2 body (EVal (VLoc l1)) (EVal (VLoc l2))) σ []
        (subst' x2 (VLoc l2) (subst' x1 (VLoc l1) body)) σ []
  (* Synchronous allocation / safepoint: bumps alloc_epoch and allocates an object *)
  | StepAllocSync v l σ :
      σ.(st_heap) !! l = None ->
      head_step (EAllocSync (EVal v)) σ [] (EVal v)
        (mkState (<[l := HOImm (IOBytes [])]> σ.(st_heap))
                 σ.(st_io) σ.(st_susp) σ.(st_scopes) (S σ.(st_alloc_epoch))) []
  (* Axis 3: IO & Explicit Await (Law 3 runtime enforcement: st_scopes = ∅) *)
  | StepIo z σ :
      head_step (EIo (EVal (VInt z))) σ [] (EVal VUnit)
        (mkState σ.(st_heap) (σ.(st_io) ++ [z]) σ.(st_susp) σ.(st_scopes) σ.(st_alloc_epoch)) []
  | StepAwait v σ :
      σ.(st_scopes) = ∅ ->
      head_step (EAwait (EVal v)) σ [] (EVal v)
        (mkState σ.(st_heap) σ.(st_io) (S σ.(st_susp)) σ.(st_scopes) σ.(st_alloc_epoch)) []
  (* Axis 4: Interface / Witness Dictionary & Dispatch *)
  | StepDict2 m1 v1 m2 v2 σ :
      head_step (EDict2 m1 (EVal v1) m2 (EVal v2)) σ [] (EVal (VDict m1 v1 m2 v2)) σ []
  | StepDispatch1 m1 v1 m2 v2 arg σ :
      head_step (EDispatch (EVal (VDict m1 v1 m2 v2)) m1 (EVal arg)) σ []
        (EApp (EVal v1) (EVal arg)) σ []
  | StepDispatch2 m1 v1 m2 v2 arg σ :
      m2 ≠ m1 ->
      head_step (EDispatch (EVal (VDict m1 v1 m2 v2)) m2 (EVal arg)) σ []
        (EApp (EVal v2) (EVal arg)) σ [].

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

  Lemma keel_ectxi_lang_mixin :
    EctxiLanguageMixin of_val to_val fill_item head_step.
  Proof.
    split; apply _ || eauto using to_of_val, of_to_val, val_head_stuck,
      fill_item_val, fill_item_inj, fill_item_no_val_inj, head_ctx_step_val.
  Qed.

  Canonical Structure keel_ectxi_lang := EctxiLanguage keel_ectxi_lang_mixin.
  Definition keel_lang : language := keel_ectxi_lang.

  (* Non-vacuity sanity lemmas: verify runtime stuckness on Law 3 / stale fat handle *)
  Lemma await_stuck_when_scoped_active v σ :
    σ.(st_scopes) ≠ ∅ ->
    forall κ e2 σ2 efs, ~ head_step (EAwait (EVal v)) σ κ e2 σ2 efs.
  Proof.
    intros Hne κ e2 σ2 efs Hstep.
    inversion Hstep; subst; contradiction.
  Qed.

  Lemma slice_read_stuck_when_escaped base off len idx σ :
    σ.(st_scopes) !! base = None ->
    forall κ e2 σ2 efs, ~ head_step (ESliceRead (EVal (VFatHandle base off len)) (EVal (VInt idx))) σ κ e2 σ2 efs.
  Proof.
    intros Hnone κ e2 σ2 efs Hstep.
    inversion Hstep; subst; contradiction.
  Qed.

  Lemma bytes_push_stuck_after_freeze l bs z σ :
    σ.(st_heap) !! l = Some (HOImm (IOBytes bs)) ->
    forall κ e2 σ2 efs, ~ head_step (EBytesPush (EVal (VLoc l)) (EVal (VInt z))) σ κ e2 σ2 efs.
  Proof.
    intros Himm κ e2 σ2 efs Hstep.
    inversion Hstep; subst. congruence.
  Qed.

  Lemma scoped_call2_stuck_on_alias x1 x2 body l σ :
    forall κ e2 σ2 efs,
      ~ head_step (EScopedCall2 x1 x2 body (EVal (VLoc l)) (EVal (VLoc l))) σ κ e2 σ2 efs.
  Proof.
    intros κ e2 σ2 efs Hstep.
    inversion Hstep; subst; contradiction.
  Qed.

End KeelLang.
