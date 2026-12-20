(** Keel Core v0.3 Static 5-Axis Type System for FV-1.

    Covers:
    - Axis 1: First-class types (ty) syntactically separated from second-class
              scoped bindings (scoped_ty) -> Law 1 (Non-Escape), Law 2 (Exclusivity
              via distinct scoped mut handles in T_ScopedCall2 and hiding the
              borrowed builder in T_WithSliceBld), and Law 3 (Synchronous-Only:
              no scoped handles live across EAwait or suspending calls).
    - Axis 2: Linear capability chain Data ⊂ Sendable ⊂ Any Type, with mechanized
              inclusion (data_implies_sendable) and strictness witnesses.
    - Axis 3: Finite effect rows / {IO, Async, Mut, e} with sub-effect ordering,
              explicit await, and zero-/Mut scoped builder mutation.
    - Axis 4: Interface types (TIface), unambiguous witness resolution
              (witness_env / resolve_witness_unique), and typed method dispatch. *)

From stdpp Require Import binders strings gmap list.
From KeelProofs.fv1 Require Import lang.
Import KeelLang.

Module KeelTypes.

  (* Axis 3: Finite Effect Rows / {IO, Async, Mut, e} *)
  Record eff_row : Set := mkEff {
    er_io : bool;
    er_async : bool;
    er_mut : bool;
    er_poly : bool; (* abstract effect variable e: Effect that may suspend *)
  }.

  Definition eff_pure : eff_row := mkEff false false false false.
  Definition eff_io : eff_row := mkEff true false false false.
  Definition eff_async : eff_row := mkEff false true false false.
  Definition eff_mut : eff_row := mkEff false false true false.

  Definition eff_sub (E1 E2 : eff_row) : Prop :=
    (er_io E1 = true -> er_io E2 = true) ∧
    (er_async E1 = true -> er_async E2 = true) ∧
    (er_mut E1 = true -> er_mut E2 = true) ∧
    (er_poly E1 = true -> er_poly E2 = true).

  Definition may_suspend (E : eff_row) : Prop :=
    er_async E = true ∨ er_poly E = true.

  Lemma eff_sub_refl E : eff_sub E E.
  Proof. repeat split; auto. Qed.

  Lemma eff_sub_trans E1 E2 E3 : eff_sub E1 E2 -> eff_sub E2 E3 -> eff_sub E1 E3.
  Proof.
    intros (? & ? & ? & ?) (? & ? & ? & ?). repeat split; auto.
  Qed.

  Lemma eff_pure_sub E : eff_sub eff_pure E.
  Proof. repeat split; discriminate. Qed.

  (* Axis 1: First-Class Types (Uniform Storability) *)
  Inductive ty : Type :=
  | TUnit
  | TBool
  | TInt
  | TBytes
  | TTuple (t1 t2 : ty)
  | TRecord (rname f1 : string) (t1 : ty) (f2 : string) (t2 : ty)
  | TEnum (ename tag1 : string) (t1 : ty) (tag2 : string) (t2 : ty)
  | TList (t : ty)
  | TClass (cname fname : string) (t : ty)
  | TMutList (t : ty)
  | TFn (sendable : bool) (t_arg t_ret : ty) (effs : eff_row)
  | TIface (m1 : string) (a1 r1 : ty) (e1 : eff_row)
           (m2 : string) (a2 r2 : ty) (e2 : eff_row).

  Definition TOption (t : ty) : ty := TEnum "Option" "Some" t "None" TUnit.

  (* Second-Class Scoped Types (disjoint from first-class ty -> Law 1 Non-Escape) *)
  Inductive scoped_ty : Set :=
  | STBytesMut    (* scoped mut Bytes: exclusive builder *)
  | STByteSlice.  (* scoped ByteSlice: read-only shareable fat handle *)

  (* Axis 2: Capability Lattice Data ⊂ Sendable ⊂ Any Type *)
  Fixpoint is_data (t : ty) : Prop :=
    match t with
    | TUnit | TBool | TInt | TBytes => True
    | TTuple t1 t2 => is_data t1 ∧ is_data t2
    | TRecord _ _ t1 _ t2 => is_data t1 ∧ is_data t2
    | TEnum _ _ t1 _ t2 => is_data t1 ∧ is_data t2
    | TList t1 => is_data t1
    | TClass _ _ _ | TMutList _ | TFn _ _ _ _ | TIface _ _ _ _ _ _ _ _ => False
    end.

  Fixpoint is_sendable (t : ty) : Prop :=
    match t with
    | TUnit | TBool | TInt | TBytes => True
    | TTuple t1 t2 => is_sendable t1 ∧ is_sendable t2
    | TRecord _ _ t1 _ t2 => is_sendable t1 ∧ is_sendable t2
    | TEnum _ _ t1 _ t2 => is_sendable t1 ∧ is_sendable t2
    | TList t1 => is_sendable t1
    | TFn true _ _ _ => True
    | TFn false _ _ _ => False
    | TClass _ _ _ | TMutList _ | TIface _ _ _ _ _ _ _ _ => False
    end.

  Theorem data_implies_sendable : forall t, is_data t -> is_sendable t.
  Proof.
    induction t; simpl; intros H; try assumption; try contradiction.
    - destruct H; split; auto.
    - destruct H; split; auto.
    - destruct H; split; auto.
    - auto.
  Qed.

  Lemma class_not_sendable cn fn t : ~ is_sendable (TClass cn fn t).
  Proof. simpl; auto. Qed.

  Lemma mut_list_not_sendable t : ~ is_sendable (TMutList t).
  Proof. simpl; auto. Qed.

  Lemma sendable_fn_strict a r e :
    is_sendable (TFn true a r e) ∧ ~ is_data (TFn true a r e).
  Proof. simpl; split; auto. Qed.

  Lemma plain_fn_not_sendable a r e : ~ is_sendable (TFn false a r e).
  Proof. simpl; auto. Qed.

  (* Environments *)
  Definition ty_env := gmap string ty.
  Definition sc_env := gmap string scoped_ty.

  Definition env_sendable (Γ : ty_env) : Prop :=
    forall x t, Γ !! x = Some t -> is_sendable t.

  (* Axis 4: Witness Resolution & Unambiguity *)
  Record witness_entry : Type := mkWitness {
    we_iface_name : string;
    we_target : ty;
    we_iface_ty : ty;
    we_expr : expr;
  }.

  Definition witness_env := list witness_entry.

  Definition resolve_witness_unique (W : witness_env) (iname : string) (target : ty)
      (w : witness_entry) : Prop :=
    In w W ∧
    w.(we_iface_name) = iname ∧
    w.(we_target) = target ∧
    forall w', In w' W -> w'.(we_iface_name) = iname -> w'.(we_target) = target -> w' = w.

  (* 5-Axis Core Static Typing Judgment: Γ; Σ; E ⊢ e : τ
     Note:
     - Law 1 (Non-Escape): ty and scoped_ty are disjoint; T_Var resolves only in Γ;
       T_Lam requires Σ = ∅.
     - Law 2 (Exclusivity): T_ScopedCall2 requires distinct builder bindings a1 ≠ a2;
       T_WithSliceBld removes the borrowed builder x_bld from Σ while the slice is active.
     - Law 3 (Synchronous-Only): T_Await requires Σ = ∅; T_App / T_Dispatch require
       Σ = ∅ whenever may_suspend Ef; T_BuildBytes / T_WithSlice require ~ may_suspend E. *)
  Inductive typed : ty_env -> sc_env -> eff_row -> expr -> ty -> Prop :=
  | T_Sub Γ Σ E1 E2 e τ :
      typed Γ Σ E1 e τ ->
      eff_sub E1 E2 ->
      typed Γ Σ E2 e τ
  | T_Unit Γ Σ E :
      typed Γ Σ E (EVal VUnit) TUnit
  | T_Bool Γ Σ E b :
      typed Γ Σ E (EVal (VBool b)) TBool
  | T_Int Γ Σ E z :
      typed Γ Σ E (EVal (VInt z)) TInt
  | T_Var Γ Σ E x τ :
      Γ !! x = Some τ ->
      Σ !! x = None ->
      typed Γ Σ E (EVar x) τ
  | T_Let Γ Σ E b e1 e2 τ1 τ2 :
      typed Γ Σ E e1 τ1 ->
      typed (binder_insert b τ1 Γ) (binder_delete b Σ) E e2 τ2 ->
      typed Γ Σ E (ELet b e1 e2) τ2
  | T_If Γ Σ E c t f τ :
      typed Γ Σ E c TBool ->
      typed Γ Σ E t τ ->
      typed Γ Σ E f τ ->
      typed Γ Σ E (EIf c t f) τ
  | T_BinOpAdd Γ Σ E e1 e2 :
      typed Γ Σ E e1 TInt ->
      typed Γ Σ E e2 TInt ->
      typed Γ Σ E (EBinOp OpAdd e1 e2) TInt
  | T_BinOpLt Γ Σ E e1 e2 :
      typed Γ Σ E e1 TInt ->
      typed Γ Σ E e2 TInt ->
      typed Γ Σ E (EBinOp OpLt e1 e2) TBool
  | T_BinOpEqInt Γ Σ E e1 e2 :
      typed Γ Σ E e1 TInt ->
      typed Γ Σ E e2 TInt ->
      typed Γ Σ E (EBinOp OpEq e1 e2) TBool
  | T_BinOpEqBool Γ Σ E e1 e2 :
      typed Γ Σ E e1 TBool ->
      typed Γ Σ E e2 TBool ->
      typed Γ Σ E (EBinOp OpEq e1 e2) TBool
  | T_BinOpEqUnit Γ Σ E e1 e2 :
      typed Γ Σ E e1 TUnit ->
      typed Γ Σ E e2 TUnit ->
      typed Γ Σ E (EBinOp OpEq e1 e2) TBool
  (* Tuples *)
  | T_Tuple Γ Σ E e1 e2 τ1 τ2 :
      typed Γ Σ E e1 τ1 ->
      typed Γ Σ E e2 τ2 ->
      typed Γ Σ E (ETuple e1 e2) (TTuple τ1 τ2)
  | T_Proj0 Γ Σ E e τ1 τ2 :
      typed Γ Σ E e (TTuple τ1 τ2) ->
      typed Γ Σ E (EProj 0 e) τ1
  | T_Proj1 Γ Σ E e τ1 τ2 :
      typed Γ Σ E e (TTuple τ1 τ2) ->
      typed Γ Σ E (EProj 1 e) τ2
  (* Records & .copy *)
  | T_Record Γ Σ E rn f1 f2 e1 e2 τ1 τ2 :
      f2 ≠ f1 ->
      typed Γ Σ E e1 τ1 ->
      typed Γ Σ E e2 τ2 ->
      typed Γ Σ E (ERecord rn f1 f2 e1 e2) (TRecord rn f1 τ1 f2 τ2)
  | T_Field1 Γ Σ E e rn f1 f2 τ1 τ2 :
      typed Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed Γ Σ E (EField e f1) τ1
  | T_Field2 Γ Σ E e rn f1 f2 τ1 τ2 :
      f2 ≠ f1 ->
      typed Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed Γ Σ E (EField e f2) τ2
  | T_Copy1 Γ Σ E e v rn f1 f2 τ1 τ2 :
      typed Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed Γ Σ E v τ1 ->
      typed Γ Σ E (ECopy e f1 v) (TRecord rn f1 τ1 f2 τ2)
  | T_Copy2 Γ Σ E e v rn f1 f2 τ1 τ2 :
      f2 ≠ f1 ->
      typed Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed Γ Σ E v τ2 ->
      typed Γ Σ E (ECopy e f2 v) (TRecord rn f1 τ1 f2 τ2)
  (* Enums & Exhaustive Match *)
  | T_Enum1 Γ Σ E en t1 t2 e τ1 τ2 :
      t2 ≠ t1 ->
      typed Γ Σ E e τ1 ->
      typed Γ Σ E (EEnum en t1 e) (TEnum en t1 τ1 t2 τ2)
  | T_Enum2 Γ Σ E en t1 t2 e τ1 τ2 :
      t2 ≠ t1 ->
      typed Γ Σ E e τ2 ->
      typed Γ Σ E (EEnum en t2 e) (TEnum en t1 τ1 t2 τ2)
  | T_Match Γ Σ E sc en t1 t2 x1 b1 x2 b2 τ1 τ2 τr :
      t2 ≠ t1 ->
      typed Γ Σ E sc (TEnum en t1 τ1 t2 τ2) ->
      typed (binder_insert x1 τ1 Γ) (binder_delete x1 Σ) E b1 τr ->
      typed (binder_insert x2 τ2 Γ) (binder_delete x2 Σ) E b2 τr ->
      typed Γ Σ E (EMatch sc t1 x1 b1 t2 x2 b2) τr
  (* Immutable List & Bytes *)
  | T_ListNil Γ Σ E τ :
      typed Γ Σ E EListNil (TList τ)
  | T_ListCons Γ Σ E hd tl τ :
      typed Γ Σ E hd τ ->
      typed Γ Σ E tl (TList τ) ->
      typed Γ Σ E (EListCons hd tl) (TList τ)
  | T_ListGet Γ Σ E lst idx τ :
      typed Γ Σ E lst (TList τ) ->
      typed Γ Σ E idx TInt ->
      typed Γ Σ E (EListGet lst idx) (TOption τ)
  | T_BytesNew Γ Σ E bs :
      typed Γ Σ E (EBytesNew bs) TBytes
  | T_BytesLenImm Γ Σ E e :
      typed Γ Σ E e TBytes ->
      typed Γ Σ E (EBytesLen e) TInt
  | T_BytesLenScoped Γ Σ E x :
      (* Pure query on active scoped mut Bytes *)
      Σ !! x = Some STBytesMut ->
      Γ !! x = None ->
      typed Γ Σ E (EBytesLen (EVar x)) TInt
  (* Mutable MutList & Class (/ Mut writes, pure reads) *)
  | T_MutListNew Γ Σ E τ :
      typed Γ Σ E EMutListNew (TMutList τ)
  | T_MutListPush Γ Σ E lst v τ :
      er_mut E = true ->
      typed Γ Σ E lst (TMutList τ) ->
      typed Γ Σ E v τ ->
      typed Γ Σ E (EMutListPush lst v) TUnit
  | T_MutListGet Γ Σ E lst idx τ :
      typed Γ Σ E lst (TMutList τ) ->
      typed Γ Σ E idx TInt ->
      typed Γ Σ E (EMutListGet lst idx) (TOption τ)
  | T_ClassNew Γ Σ E cn fn e τ :
      typed Γ Σ E e τ ->
      typed Γ Σ E (EClassNew cn fn e) (TClass cn fn τ)
  | T_ClassGet Γ Σ E e cn fn τ :
      typed Γ Σ E e (TClass cn fn τ) ->
      typed Γ Σ E (EClassGet e fn) τ
  | T_ClassSet Γ Σ E e v cn fn τ :
      er_mut E = true ->
      typed Γ Σ E e (TClass cn fn τ) ->
      typed Γ Σ E v τ ->
      typed Γ Σ E (EClassSet e fn v) TUnit
  (* Closures & Application:
     - Escaping closure captures ZERO scoped bindings (Law 1)
     - Sendable closure captures ONLY Sendable bindings (Axis 2)
     - Calling a suspending closure requires ZERO active scoped bindings (Law 3) *)
  | T_Lam Γ Σ E sendable f x body τa τr Ef :
      (sendable = true -> env_sendable Γ) ->
      typed (binder_insert x τa (binder_insert f (TFn sendable τa τr Ef) Γ)) ∅ Ef body τr ->
      typed Γ Σ E (ELam sendable f x body) (TFn sendable τa τr Ef)
  | T_App Γ Σ E sendable e1 e2 τa τr Ef :
      eff_sub Ef E ->
      (may_suspend Ef -> Σ = ∅) ->
      typed Γ Σ E e1 (TFn sendable τa τr Ef) ->
      typed Γ Σ E e2 τa ->
      typed Γ Σ E (EApp e1 e2) τr
  (* Axis 1: Scoped mut Bytes builder (zero / Mut needed; Law 3 non-suspending body) *)
  | T_BuildBytes Γ Σ E b body τ_body :
      ~ may_suspend E ->
      typed (binder_delete b Γ) (binder_insert b STBytesMut Σ) E body τ_body ->
      typed Γ Σ E (EBuildBytes b body) TBytes
  | T_BytesPush Γ Σ E x byte :
      Σ !! x = Some STBytesMut ->
      Γ !! x = None ->
      typed Γ Σ E byte TInt ->
      typed Γ Σ E (EBytesPush (EVar x) byte) TUnit
  (* Axis 1: Scoped ByteSlice fat handle from immutable Bytes *)
  | T_WithSliceImm Γ Σ E src off len b body τr :
      ~ may_suspend E ->
      typed Γ Σ E src TBytes ->
      typed Γ Σ E off TInt ->
      typed Γ Σ E len TInt ->
      typed (binder_delete b Γ) (binder_insert b STByteSlice Σ) E body τr ->
      typed Γ Σ E (EWithSlice src off len b body) τr
  (* Axis 1 Law 2: Scoped ByteSlice fat handle from active scoped mut Bytes
     hides x_bld from Σ inside body so buf cannot be mutated while sliced! *)
  | T_WithSliceBld Γ Σ E x_bld off len b body τr :
      ~ may_suspend E ->
      Σ !! x_bld = Some STBytesMut ->
      Γ !! x_bld = None ->
      typed Γ Σ E off TInt ->
      typed Γ Σ E len TInt ->
      typed (binder_delete b Γ) (binder_insert b STByteSlice (delete x_bld Σ)) E body τr ->
      typed Γ Σ E (EWithSlice (EVar x_bld) off len b body) τr
  | T_SliceRead Γ Σ E x idx :
      Σ !! x = Some STByteSlice ->
      Γ !! x = None ->
      typed Γ Σ E idx TInt ->
      typed Γ Σ E (ESliceRead (EVar x) idx) (TOption TInt)
  (* Axis 1 Law 2: Simultaneous 2-arg scoped mut helper call requires a1 ≠ a2 *)
  | T_ScopedCall2 Γ Σ E x1 x2 body a1 a2 τr :
      ~ may_suspend E ->
      a1 ≠ a2 ->
      x1 ≠ x2 ->
      Σ !! a1 = Some STBytesMut ->
      Σ !! a2 = Some STBytesMut ->
      Γ !! a1 = None ->
      Γ !! a2 = None ->
      typed (binder_delete x2 (binder_delete x1 Γ))
            (binder_insert x2 STBytesMut (binder_insert x1 STBytesMut (delete a2 (delete a1 Σ))))
            E body τr ->
      typed Γ Σ E (EScopedCall2 x1 x2 body (EVar a1) (EVar a2)) τr
  (* Synchronous allocation safepoint: preserves all live scoped handles & fat handles *)
  | T_AllocSync Γ Σ E e τ :
      typed Γ Σ E e τ ->
      typed Γ Σ E (EAllocSync e) τ
  (* Axis 3: Explicit / IO and / Async (Law 3: EAwait forbids any active scoped handle) *)
  | T_Io Γ Σ E e :
      er_io E = true ->
      typed Γ Σ E e TInt ->
      typed Γ Σ E (EIo e) TUnit
  | T_Await Γ E e τ :
      er_async E = true ->
      typed Γ ∅ E e τ ->
      typed Γ ∅ E (EAwait e) τ
  (* Axis 4: Interface / Witness Dictionaries & Method Dispatch *)
  | T_Dict2 Γ Σ E m1 e1 a1 r1 ef1 s1 m2 e2 a2 r2 ef2 s2 :
      m2 ≠ m1 ->
      typed Γ Σ E e1 (TFn s1 a1 r1 ef1) ->
      typed Γ Σ E e2 (TFn s2 a2 r2 ef2) ->
      typed Γ Σ E (EDict2 m1 e1 m2 e2) (TIface m1 a1 r1 ef1 m2 a2 r2 ef2)
  | T_Dispatch1 Γ Σ E dict arg m1 a1 r1 ef1 m2 a2 r2 ef2 :
      eff_sub ef1 E ->
      (may_suspend ef1 -> Σ = ∅) ->
      typed Γ Σ E dict (TIface m1 a1 r1 ef1 m2 a2 r2 ef2) ->
      typed Γ Σ E arg a1 ->
      typed Γ Σ E (EDispatch dict m1 arg) r1
  | T_Dispatch2 Γ Σ E dict arg m1 a1 r1 ef1 m2 a2 r2 ef2 :
      m2 ≠ m1 ->
      eff_sub ef2 E ->
      (may_suspend ef2 -> Σ = ∅) ->
      typed Γ Σ E dict (TIface m1 a1 r1 ef1 m2 a2 r2 ef2) ->
      typed Γ Σ E arg a2 ->
      typed Γ Σ E (EDispatch dict m2 arg) r2.

  (* Witness table well-formedness: every registered witness expression satisfies its interface type *)
  Definition witness_env_well_typed (W : witness_env) : Prop :=
    forall w, In w W -> typed ∅ ∅ eff_pure w.(we_expr) w.(we_iface_ty).

  (* ------------------------------------------------------------------------ *)
  (* Axis 4: Contextual `opaque` Nominal Types & Source-Level Opacity Erasure *)
  (* ------------------------------------------------------------------------ *)

  (* Mirrors compiler/check/types.keel NominalDecl.nd_opaque + defining module *)
  Record nominal_opacity : Set := mkNominalOpacity {
    no_opaque : bool;
    no_owner_mod : string;
  }.

  Definition opacity_env := gmap string nominal_opacity.

  (* Centralized access gate mirroring compiler/check/types.keel:
     `can_access_representation` = !nd_opaque || defining_module. *)
  Definition can_access_representation (O : opacity_env) (cur_mod nom : string) : Prop :=
    match O !! nom with
    | None => True
    | Some info => info.(no_opaque) = false ∨ info.(no_owner_mod) = cur_mod
    end.

  Lemma can_access_defining_module O owner nom info :
    O !! nom = Some info ->
    info.(no_owner_mod) = owner ->
    can_access_representation O owner nom.
  Proof.
    intros Hlu Hown. unfold can_access_representation. rewrite Hlu. right. exact Hown.
  Qed.

  Lemma cannot_access_external_opaque O owner cur_mod nom :
    O !! nom = Some (mkNominalOpacity true owner) ->
    cur_mod ≠ owner ->
    ~ can_access_representation O cur_mod nom.
  Proof.
    intros Hlu Hne Hacc. unfold can_access_representation in Hacc. rewrite Hlu in Hacc.
    simpl in Hacc. destruct Hacc as [Hfalse | Heq]; [discriminate | congruence].
  Qed.

  (* Source-level opacity-gated typing judgment: identical to `typed` except
     every representation-accessing nominal rule (record/enum/class construct,
     field read/write, .copy, and enum match) requires `can_access_representation`.
     Non-representation rules (variables, bindings, lists/tuples, functions,
     interface/witness dispatch, and Option A `is_data`/`is_sendable`) are
     unrestricted across module boundaries. *)
  Inductive typed_opaque (O : opacity_env) (cur_mod : string) :
      ty_env -> sc_env -> eff_row -> expr -> ty -> Prop :=
  | TO_Sub Γ Σ E1 E2 e τ :
      typed_opaque O cur_mod Γ Σ E1 e τ ->
      eff_sub E1 E2 ->
      typed_opaque O cur_mod Γ Σ E2 e τ
  | TO_Unit Γ Σ E :
      typed_opaque O cur_mod Γ Σ E (EVal VUnit) TUnit
  | TO_Bool Γ Σ E b :
      typed_opaque O cur_mod Γ Σ E (EVal (VBool b)) TBool
  | TO_Int Γ Σ E z :
      typed_opaque O cur_mod Γ Σ E (EVal (VInt z)) TInt
  | TO_Var Γ Σ E x τ :
      Γ !! x = Some τ ->
      Σ !! x = None ->
      typed_opaque O cur_mod Γ Σ E (EVar x) τ
  | TO_Let Γ Σ E b e1 e2 τ1 τ2 :
      typed_opaque O cur_mod Γ Σ E e1 τ1 ->
      typed_opaque O cur_mod (binder_insert b τ1 Γ) (binder_delete b Σ) E e2 τ2 ->
      typed_opaque O cur_mod Γ Σ E (ELet b e1 e2) τ2
  | TO_If Γ Σ E c t f τ :
      typed_opaque O cur_mod Γ Σ E c TBool ->
      typed_opaque O cur_mod Γ Σ E t τ ->
      typed_opaque O cur_mod Γ Σ E f τ ->
      typed_opaque O cur_mod Γ Σ E (EIf c t f) τ
  | TO_BinOpAdd Γ Σ E e1 e2 :
      typed_opaque O cur_mod Γ Σ E e1 TInt ->
      typed_opaque O cur_mod Γ Σ E e2 TInt ->
      typed_opaque O cur_mod Γ Σ E (EBinOp OpAdd e1 e2) TInt
  | TO_BinOpLt Γ Σ E e1 e2 :
      typed_opaque O cur_mod Γ Σ E e1 TInt ->
      typed_opaque O cur_mod Γ Σ E e2 TInt ->
      typed_opaque O cur_mod Γ Σ E (EBinOp OpLt e1 e2) TBool
  | TO_BinOpEqInt Γ Σ E e1 e2 :
      typed_opaque O cur_mod Γ Σ E e1 TInt ->
      typed_opaque O cur_mod Γ Σ E e2 TInt ->
      typed_opaque O cur_mod Γ Σ E (EBinOp OpEq e1 e2) TBool
  | TO_BinOpEqBool Γ Σ E e1 e2 :
      typed_opaque O cur_mod Γ Σ E e1 TBool ->
      typed_opaque O cur_mod Γ Σ E e2 TBool ->
      typed_opaque O cur_mod Γ Σ E (EBinOp OpEq e1 e2) TBool
  | TO_BinOpEqUnit Γ Σ E e1 e2 :
      typed_opaque O cur_mod Γ Σ E e1 TUnit ->
      typed_opaque O cur_mod Γ Σ E e2 TUnit ->
      typed_opaque O cur_mod Γ Σ E (EBinOp OpEq e1 e2) TBool
  | TO_Tuple Γ Σ E e1 e2 τ1 τ2 :
      typed_opaque O cur_mod Γ Σ E e1 τ1 ->
      typed_opaque O cur_mod Γ Σ E e2 τ2 ->
      typed_opaque O cur_mod Γ Σ E (ETuple e1 e2) (TTuple τ1 τ2)
  | TO_Proj0 Γ Σ E e τ1 τ2 :
      typed_opaque O cur_mod Γ Σ E e (TTuple τ1 τ2) ->
      typed_opaque O cur_mod Γ Σ E (EProj 0 e) τ1
  | TO_Proj1 Γ Σ E e τ1 τ2 :
      typed_opaque O cur_mod Γ Σ E e (TTuple τ1 τ2) ->
      typed_opaque O cur_mod Γ Σ E (EProj 1 e) τ2
  (* Gated Record representation sites *)
  | TO_Record Γ Σ E rn f1 f2 e1 e2 τ1 τ2 :
      can_access_representation O cur_mod rn ->
      f2 ≠ f1 ->
      typed_opaque O cur_mod Γ Σ E e1 τ1 ->
      typed_opaque O cur_mod Γ Σ E e2 τ2 ->
      typed_opaque O cur_mod Γ Σ E (ERecord rn f1 f2 e1 e2) (TRecord rn f1 τ1 f2 τ2)
  | TO_Field1 Γ Σ E e rn f1 f2 τ1 τ2 :
      can_access_representation O cur_mod rn ->
      typed_opaque O cur_mod Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed_opaque O cur_mod Γ Σ E (EField e f1) τ1
  | TO_Field2 Γ Σ E e rn f1 f2 τ1 τ2 :
      can_access_representation O cur_mod rn ->
      f2 ≠ f1 ->
      typed_opaque O cur_mod Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed_opaque O cur_mod Γ Σ E (EField e f2) τ2
  | TO_Copy1 Γ Σ E e v rn f1 f2 τ1 τ2 :
      can_access_representation O cur_mod rn ->
      typed_opaque O cur_mod Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed_opaque O cur_mod Γ Σ E v τ1 ->
      typed_opaque O cur_mod Γ Σ E (ECopy e f1 v) (TRecord rn f1 τ1 f2 τ2)
  | TO_Copy2 Γ Σ E e v rn f1 f2 τ1 τ2 :
      can_access_representation O cur_mod rn ->
      f2 ≠ f1 ->
      typed_opaque O cur_mod Γ Σ E e (TRecord rn f1 τ1 f2 τ2) ->
      typed_opaque O cur_mod Γ Σ E v τ2 ->
      typed_opaque O cur_mod Γ Σ E (ECopy e f2 v) (TRecord rn f1 τ1 f2 τ2)
  (* Gated Enum representation sites *)
  | TO_Enum1 Γ Σ E en t1 t2 e τ1 τ2 :
      can_access_representation O cur_mod en ->
      t2 ≠ t1 ->
      typed_opaque O cur_mod Γ Σ E e τ1 ->
      typed_opaque O cur_mod Γ Σ E (EEnum en t1 e) (TEnum en t1 τ1 t2 τ2)
  | TO_Enum2 Γ Σ E en t1 t2 e τ1 τ2 :
      can_access_representation O cur_mod en ->
      t2 ≠ t1 ->
      typed_opaque O cur_mod Γ Σ E e τ2 ->
      typed_opaque O cur_mod Γ Σ E (EEnum en t2 e) (TEnum en t1 τ1 t2 τ2)
  | TO_Match Γ Σ E sc en t1 t2 x1 b1 x2 b2 τ1 τ2 τr :
      can_access_representation O cur_mod en ->
      t2 ≠ t1 ->
      typed_opaque O cur_mod Γ Σ E sc (TEnum en t1 τ1 t2 τ2) ->
      typed_opaque O cur_mod (binder_insert x1 τ1 Γ) (binder_delete x1 Σ) E b1 τr ->
      typed_opaque O cur_mod (binder_insert x2 τ2 Γ) (binder_delete x2 Σ) E b2 τr ->
      typed_opaque O cur_mod Γ Σ E (EMatch sc t1 x1 b1 t2 x2 b2) τr
  | TO_ListNil Γ Σ E τ :
      typed_opaque O cur_mod Γ Σ E EListNil (TList τ)
  | TO_ListCons Γ Σ E hd tl τ :
      typed_opaque O cur_mod Γ Σ E hd τ ->
      typed_opaque O cur_mod Γ Σ E tl (TList τ) ->
      typed_opaque O cur_mod Γ Σ E (EListCons hd tl) (TList τ)
  | TO_ListGet Γ Σ E lst idx τ :
      typed_opaque O cur_mod Γ Σ E lst (TList τ) ->
      typed_opaque O cur_mod Γ Σ E idx TInt ->
      typed_opaque O cur_mod Γ Σ E (EListGet lst idx) (TOption τ)
  | TO_BytesNew Γ Σ E bs :
      typed_opaque O cur_mod Γ Σ E (EBytesNew bs) TBytes
  | TO_BytesLenImm Γ Σ E e :
      typed_opaque O cur_mod Γ Σ E e TBytes ->
      typed_opaque O cur_mod Γ Σ E (EBytesLen e) TInt
  | TO_BytesLenScoped Γ Σ E x :
      Σ !! x = Some STBytesMut ->
      Γ !! x = None ->
      typed_opaque O cur_mod Γ Σ E (EBytesLen (EVar x)) TInt
  | TO_MutListNew Γ Σ E τ :
      typed_opaque O cur_mod Γ Σ E EMutListNew (TMutList τ)
  | TO_MutListPush Γ Σ E lst v τ :
      er_mut E = true ->
      typed_opaque O cur_mod Γ Σ E lst (TMutList τ) ->
      typed_opaque O cur_mod Γ Σ E v τ ->
      typed_opaque O cur_mod Γ Σ E (EMutListPush lst v) TUnit
  | TO_MutListGet Γ Σ E lst idx τ :
      typed_opaque O cur_mod Γ Σ E lst (TMutList τ) ->
      typed_opaque O cur_mod Γ Σ E idx TInt ->
      typed_opaque O cur_mod Γ Σ E (EMutListGet lst idx) (TOption τ)
  (* Gated Class representation sites *)
  | TO_ClassNew Γ Σ E cn fn e τ :
      can_access_representation O cur_mod cn ->
      typed_opaque O cur_mod Γ Σ E e τ ->
      typed_opaque O cur_mod Γ Σ E (EClassNew cn fn e) (TClass cn fn τ)
  | TO_ClassGet Γ Σ E e cn fn τ :
      can_access_representation O cur_mod cn ->
      typed_opaque O cur_mod Γ Σ E e (TClass cn fn τ) ->
      typed_opaque O cur_mod Γ Σ E (EClassGet e fn) τ
  | TO_ClassSet Γ Σ E e v cn fn τ :
      can_access_representation O cur_mod cn ->
      er_mut E = true ->
      typed_opaque O cur_mod Γ Σ E e (TClass cn fn τ) ->
      typed_opaque O cur_mod Γ Σ E v τ ->
      typed_opaque O cur_mod Γ Σ E (EClassSet e fn v) TUnit
  | TO_Lam Γ Σ E sendable f x body τa τr Ef :
      (sendable = true -> env_sendable Γ) ->
      typed_opaque O cur_mod (binder_insert x τa (binder_insert f (TFn sendable τa τr Ef) Γ)) ∅ Ef body τr ->
      typed_opaque O cur_mod Γ Σ E (ELam sendable f x body) (TFn sendable τa τr Ef)
  | TO_App Γ Σ E sendable e1 e2 τa τr Ef :
      eff_sub Ef E ->
      (may_suspend Ef -> Σ = ∅) ->
      typed_opaque O cur_mod Γ Σ E e1 (TFn sendable τa τr Ef) ->
      typed_opaque O cur_mod Γ Σ E e2 τa ->
      typed_opaque O cur_mod Γ Σ E (EApp e1 e2) τr
  | TO_BuildBytes Γ Σ E b body τ_body :
      ~ may_suspend E ->
      typed_opaque O cur_mod (binder_delete b Γ) (binder_insert b STBytesMut Σ) E body τ_body ->
      typed_opaque O cur_mod Γ Σ E (EBuildBytes b body) TBytes
  | TO_BytesPush Γ Σ E x byte :
      Σ !! x = Some STBytesMut ->
      Γ !! x = None ->
      typed_opaque O cur_mod Γ Σ E byte TInt ->
      typed_opaque O cur_mod Γ Σ E (EBytesPush (EVar x) byte) TUnit
  | TO_WithSliceImm Γ Σ E src off len b body τr :
      ~ may_suspend E ->
      typed_opaque O cur_mod Γ Σ E src TBytes ->
      typed_opaque O cur_mod Γ Σ E off TInt ->
      typed_opaque O cur_mod Γ Σ E len TInt ->
      typed_opaque O cur_mod (binder_delete b Γ) (binder_insert b STByteSlice Σ) E body τr ->
      typed_opaque O cur_mod Γ Σ E (EWithSlice src off len b body) τr
  | TO_WithSliceBld Γ Σ E x_bld off len b body τr :
      ~ may_suspend E ->
      Σ !! x_bld = Some STBytesMut ->
      Γ !! x_bld = None ->
      typed_opaque O cur_mod Γ Σ E off TInt ->
      typed_opaque O cur_mod Γ Σ E len TInt ->
      typed_opaque O cur_mod (binder_delete b Γ) (binder_insert b STByteSlice (delete x_bld Σ)) E body τr ->
      typed_opaque O cur_mod Γ Σ E (EWithSlice (EVar x_bld) off len b body) τr
  | TO_SliceRead Γ Σ E x idx :
      Σ !! x = Some STByteSlice ->
      Γ !! x = None ->
      typed_opaque O cur_mod Γ Σ E idx TInt ->
      typed_opaque O cur_mod Γ Σ E (ESliceRead (EVar x) idx) (TOption TInt)
  | TO_ScopedCall2 Γ Σ E x1 x2 body a1 a2 τr :
      ~ may_suspend E ->
      a1 ≠ a2 ->
      x1 ≠ x2 ->
      Σ !! a1 = Some STBytesMut ->
      Σ !! a2 = Some STBytesMut ->
      Γ !! a1 = None ->
      Γ !! a2 = None ->
      typed_opaque O cur_mod (binder_delete x2 (binder_delete x1 Γ))
            (binder_insert x2 STBytesMut (binder_insert x1 STBytesMut (delete a2 (delete a1 Σ))))
            E body τr ->
      typed_opaque O cur_mod Γ Σ E (EScopedCall2 x1 x2 body (EVar a1) (EVar a2)) τr
  | TO_AllocSync Γ Σ E e τ :
      typed_opaque O cur_mod Γ Σ E e τ ->
      typed_opaque O cur_mod Γ Σ E (EAllocSync e) τ
  | TO_Io Γ Σ E e :
      er_io E = true ->
      typed_opaque O cur_mod Γ Σ E e TInt ->
      typed_opaque O cur_mod Γ Σ E (EIo e) TUnit
  | TO_Await Γ E e τ :
      er_async E = true ->
      typed_opaque O cur_mod Γ ∅ E e τ ->
      typed_opaque O cur_mod Γ ∅ E (EAwait e) τ
  | TO_Dict2 Γ Σ E m1 e1 a1 r1 ef1 s1 m2 e2 a2 r2 ef2 s2 :
      m2 ≠ m1 ->
      typed_opaque O cur_mod Γ Σ E e1 (TFn s1 a1 r1 ef1) ->
      typed_opaque O cur_mod Γ Σ E e2 (TFn s2 a2 r2 ef2) ->
      typed_opaque O cur_mod Γ Σ E (EDict2 m1 e1 m2 e2) (TIface m1 a1 r1 ef1 m2 a2 r2 ef2)
  | TO_Dispatch1 Γ Σ E dict arg m1 a1 r1 ef1 m2 a2 r2 ef2 :
      eff_sub ef1 E ->
      (may_suspend ef1 -> Σ = ∅) ->
      typed_opaque O cur_mod Γ Σ E dict (TIface m1 a1 r1 ef1 m2 a2 r2 ef2) ->
      typed_opaque O cur_mod Γ Σ E arg a1 ->
      typed_opaque O cur_mod Γ Σ E (EDispatch dict m1 arg) r1
  | TO_Dispatch2 Γ Σ E dict arg m1 a1 r1 ef1 m2 a2 r2 ef2 :
      m2 ≠ m1 ->
      eff_sub ef2 E ->
      (may_suspend ef2 -> Σ = ∅) ->
      typed_opaque O cur_mod Γ Σ E dict (TIface m1 a1 r1 ef1 m2 a2 r2 ef2) ->
      typed_opaque O cur_mod Γ Σ E arg a2 ->
      typed_opaque O cur_mod Γ Σ E (EDispatch dict m2 arg) r2.

  (* Opacity erasure lemma: `opaque` is a pure source-level access gate that
     erases identically to the underlying 5-Axis Core typing judgment without
     altering `is_data`, `is_sendable`, or runtime semantics. *)
  Theorem typed_opaque_erasure O cur_mod Γ Σ E e τ :
    typed_opaque O cur_mod Γ Σ E e τ ->
    typed Γ Σ E e τ.
  Proof.
    induction 1.
    - eapply T_Sub; eauto.
    - apply T_Unit.
    - apply T_Bool.
    - apply T_Int.
    - apply T_Var; assumption.
    - eapply T_Let; eauto.
    - apply T_If; assumption.
    - apply T_BinOpAdd; assumption.
    - apply T_BinOpLt; assumption.
    - apply T_BinOpEqInt; assumption.
    - apply T_BinOpEqBool; assumption.
    - apply T_BinOpEqUnit; assumption.
    - apply T_Tuple; assumption.
    - eapply T_Proj0; eauto.
    - eapply T_Proj1; eauto.
    - apply T_Record; assumption.
    - eapply T_Field1; eauto.
    - eapply T_Field2; eauto.
    - eapply T_Copy1; eauto.
    - eapply T_Copy2; eauto.
    - apply T_Enum1; assumption.
    - apply T_Enum2; assumption.
    - eapply T_Match; eauto.
    - apply T_ListNil.
    - apply T_ListCons; assumption.
    - apply T_ListGet; assumption.
    - apply T_BytesNew.
    - apply T_BytesLenImm; assumption.
    - apply T_BytesLenScoped; assumption.
    - apply T_MutListNew.
    - eapply T_MutListPush; eauto.
    - apply T_MutListGet; assumption.
    - apply T_ClassNew; assumption.
    - eapply T_ClassGet; eauto.
    - eapply T_ClassSet; eauto.
    - apply T_Lam; assumption.
    - eapply T_App; eauto.
    - eapply T_BuildBytes; eauto.
    - apply T_BytesPush; assumption.
    - eapply T_WithSliceImm; eauto.
    - eapply T_WithSliceBld; eauto.
    - apply T_SliceRead; assumption.
    - eapply T_ScopedCall2; eauto.
    - apply T_AllocSync; assumption.
    - apply T_Io; assumption.
    - apply T_Await; assumption.
    - eapply T_Dict2; eauto.
    - eapply T_Dispatch1; eauto.
    - eapply T_Dispatch2; eauto.
  Qed.

  (* Non-vacuity: external modules cannot construct opaque records, enums, or classes. *)
  Lemma opaque_external_record_rejected O owner cur_mod Γ Σ E rn f1 f2 e1 e2 τ :
    O !! rn = Some (mkNominalOpacity true owner) ->
    cur_mod ≠ owner ->
    ~ typed_opaque O cur_mod Γ Σ E (ERecord rn f1 f2 e1 e2) τ.
  Proof.
    intros Hlu Hne Hty.
    remember (ERecord rn f1 f2 e1 e2) as e eqn:He.
    induction Hty; try discriminate.
    - apply IHHty; exact He.
    - injection He as <- <- <- <- <-.
      eapply cannot_access_external_opaque; eauto.
  Qed.

  Lemma opaque_external_enum_rejected O owner cur_mod Γ Σ E en tag e τ :
    O !! en = Some (mkNominalOpacity true owner) ->
    cur_mod ≠ owner ->
    ~ typed_opaque O cur_mod Γ Σ E (EEnum en tag e) τ.
  Proof.
    intros Hlu Hne Hty.
    remember (EEnum en tag e) as expr0 eqn:He.
    induction Hty; try discriminate.
    - apply IHHty; exact He.
    - injection He as <- <- <-. eapply cannot_access_external_opaque; eauto.
    - injection He as <- <- <-. eapply cannot_access_external_opaque; eauto.
  Qed.

  Lemma opaque_external_class_rejected O owner cur_mod Γ Σ E cn fn e τ :
    O !! cn = Some (mkNominalOpacity true owner) ->
    cur_mod ≠ owner ->
    ~ typed_opaque O cur_mod Γ Σ E (EClassNew cn fn e) τ.
  Proof.
    intros Hlu Hne Hty.
    remember (EClassNew cn fn e) as expr0 eqn:He.
    induction Hty; try discriminate.
    - apply IHHty; exact He.
    - injection He as <- <- <-. eapply cannot_access_external_opaque; eauto.
  Qed.

End KeelTypes.
