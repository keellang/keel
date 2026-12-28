(** FV-4: Formal SSA IR Syntax, Effect/Capability Rules, Root-Map & Write-Barrier
    Classification for Keel Core v0.3 / v0.7.

    Directly mirrors `lib/ir/ir.ml` and `compiler/ir/ir.keel` using computable
    Gallina types (`string`, `nat`, `Z`, `bool`, `list`) so the validator
    extracts cleanly to a zero-axiom OCaml reference oracle (`extract_oracle.v`). *)

From Stdlib Require Import String Bool List Arith ZArith Lia.
Import ListNotations.
Open Scope string_scope.

Module KeelIrAst.

Inductive ir_ty : Type :=
| TUnit
| TBool
| TInt
| TFloat
| TRune
| TString
| TBytes
| TRange
| TFailure
| TNever
| TU8x16
| TI32x4
| TI64x2
| TF64x2
| TVar (name : string)
| TOption (t : ir_ty)
| TResult (ok err : ir_ty)
| TTuple (ts : list ir_ty)
| TList (t : ir_ty)
| TSet (t : ir_ty)
| TMap (k v : ir_ty)
| TMutList (t : ir_ty)
| TMutSet (t : ir_ty)
| TMutMap (k v : ir_ty)
| TAtomic (t : ir_ty)
| TMutex (t : ir_ty)
| TChannel (t : ir_ty)
| TTask (t : ir_ty)
| TNominal (name : string) (args : list ir_ty)
| TFn (sendable : bool) (params : list ir_ty) (ret : ir_ty) (effs : list string)
| TScopedMut (t : ir_ty)
| TScopedView (name : string) (args : list ir_ty)
| TScopedFn (params : list ir_ty) (ret : ir_ty) (effs : list string)
| TCell (t : ir_ty)
| TEvidence (iface : string).

Inductive ir_literal : Type :=
| LUnit
| LBool (b : bool)
| LInt (n : Z)
| LFloat (bits : Z)
| LRune (cp : nat)
| LString (s : string)
| LBytes (len : nat).

Record ir_field : Type := mkIrField {
  fld_name : string;
  fld_mut  : bool;
  fld_ty   : ir_ty;
}.

Inductive ir_schema : Type :=
| SRecord (fields : list ir_field)
| SClass (fields : list ir_field)
| SEnum (ctors : list (string * list ir_field))
| SPoly (tparams : list string) (body : ir_schema).

Inductive ir_opcode : Type :=
| OpLiteral (lit : ir_literal)
| OpConstGet (name : string)
| OpUnary (op : string)
| OpBinary (op : string)
| OpIo (op : string)
| OpAsyncIo (op : string)
| OpInt (op : string)
| OpString (op : string)
| OpTupleMake
| OpTupleGet (idx : nat)
| OpConstruct (name : string)
| OpFieldGet (fld : string)
| OpFieldSet (fld : string)
| OpCopy (flds : list string)
| OpVariant (owner tag : string)
| OpTagIs (tag : string)
| OpPayload (idx : nat)
| OpListMake
| OpIndex
| OpCollectionNew
| OpCollectionOp (op : string)
| OpBuilderNew
| OpBuilderOp (op : string)
| OpBuilderFreeze
| OpSliceBorrow
| OpSliceOp (op : string)
| OpCellNew
| OpCellGet
| OpCellSet
| OpClosureMake (fn_name : string)
| OpCallDirect (fn_name : string)
| OpCallIndirect
| OpEvidenceMake (owner : string)
| OpCallWitness (meth : string)
| OpDeferPush
| OpDeferRun
| OpRecoverEnter (handler_lbl : nat)
| OpRecoverExit
| OpPanic
| OpTrace
| OpRefEq
| OpAtomicOp (op : string)
| OpMutexOp (op : string)
| OpChannelOp (op : string)
| OpTaskOp (op : string)
| OpAsyncSpawn
| OpAsyncAwait
| OpAsyncScope
| OpAsyncPool
| OpParMap
| OpParReduce
| OpSimd (op : string).

Definition value_id := nat.
Definition ir_param := (value_id * ir_ty)%type.

Record ir_instr : Type := mkIrInstr {
  i_dst  : value_id;
  i_ty   : ir_ty;
  i_op   : ir_opcode;
  i_args : list value_id;
}.

Definition ir_edge := (nat * list value_id)%type.

Inductive ir_term : Type :=
| TGoto (e : ir_edge)
| TBranch (cond : value_id) (e_then e_else : ir_edge)
| TSwitchTag (scrut : value_id) (cases : list (string * ir_edge)) (e_def : ir_edge)
| TReturn (v : value_id)
| TTailSelf (args : list value_id)
| TUnreachable.

Record ir_block : Type := mkIrBlock {
  b_label  : nat;
  b_params : list ir_param;
  b_code   : list ir_instr;
  b_term   : ir_term;
}.

Record ir_func : Type := mkIrFunc {
  fn_name       : string;
  fn_eff_params : list string;
  fn_params     : list ir_ty;
  fn_ret        : ir_ty;
  fn_declared   : option (list string);
  fn_effects    : list string;
  fn_entry      : nat;
  fn_blocks     : list ir_block;
  fn_self_tail  : bool;
}.

Inductive ir_entry_mode : Type :=
| EvalMode
| CliMode.

Inductive ir_cli_ret : Type :=
| CliUnit
| CliInt
| CliResultUnitString.

Record ir_program : Type := mkIrProgram {
  p_schemas    : list (string * ir_schema);
  p_consts     : list (string * string);
  p_functions  : list ir_func;
  p_entry_name : string;
  p_entry_mode : ir_entry_mode;
  p_cli_ret    : option ir_cli_ret;
}.

(* -------------------------------------------------------------------------- *)
(* Computable Type Equality, Storability, Scoped, Effect & GC Classifications *)
(* -------------------------------------------------------------------------- *)

Definition str_eqb (a b : string) : bool :=
  if string_dec a b then true else false.

Fixpoint str_mem (x : string) (xs : list string) : bool :=
  match xs with
  | [] => false
  | y :: rest => orb (str_eqb x y) (str_mem x rest)
  end.

Definition eff_subb (sub sup : list string) : bool :=
  forallb (fun e => str_mem e sup) sub.

Definition eff_eqb (e1 e2 : list string) : bool :=
  andb (eff_subb e1 e2) (eff_subb e2 e1).

Fixpoint ir_ty_eqb (a b : ir_ty) : bool :=
  match a, b with
  | TUnit, TUnit | TBool, TBool | TInt, TInt | TFloat, TFloat
  | TRune, TRune | TString, TString | TBytes, TBytes | TRange, TRange
  | TFailure, TFailure | TNever, TNever
  | TU8x16, TU8x16 | TI32x4, TI32x4 | TI64x2, TI64x2 | TF64x2, TF64x2 => true
  | TVar x, TVar y => str_eqb x y
  | TOption x, TOption y | TList x, TList y | TSet x, TSet y
  | TMutList x, TMutList y | TMutSet x, TMutSet y
  | TAtomic x, TAtomic y | TMutex x, TMutex y
  | TChannel x, TChannel y | TTask x, TTask y
  | TScopedMut x, TScopedMut y | TCell x, TCell y => ir_ty_eqb x y
  | TResult a1 a2, TResult b1 b2
  | TMap a1 a2, TMap b1 b2
  | TMutMap a1 a2, TMutMap b1 b2 => andb (ir_ty_eqb a1 b1) (ir_ty_eqb a2 b2)
  | TTuple xs, TTuple ys =>
      (fix go l1 l2 :=
         match l1, l2 with
         | [], [] => true
         | x :: r1, y :: r2 => andb (ir_ty_eqb x y) (go r1 r2)
         | _, _ => false
         end) xs ys
  | TNominal n1 xs, TNominal n2 ys | TScopedView n1 xs, TScopedView n2 ys =>
      andb (str_eqb n1 n2)
        ((fix go l1 l2 :=
            match l1, l2 with
            | [], [] => true
            | x :: r1, y :: r2 => andb (ir_ty_eqb x y) (go r1 r2)
            | _, _ => false
            end) xs ys)
  | TFn s1 ps1 r1 e1, TFn s2 ps2 r2 e2 =>
      andb (Bool.eqb s1 s2)
        (andb ((fix go l1 l2 :=
                  match l1, l2 with
                  | [], [] => true
                  | x :: r1, y :: r2 => andb (ir_ty_eqb x y) (go r1 r2)
                  | _, _ => false
                  end) ps1 ps2)
              (andb (ir_ty_eqb r1 r2) (eff_eqb e1 e2)))
  | TScopedFn ps1 r1 e1, TScopedFn ps2 r2 e2 =>
      andb ((fix go l1 l2 :=
               match l1, l2 with
               | [], [] => true
               | x :: r1, y :: r2 => andb (ir_ty_eqb x y) (go r1 r2)
               | _, _ => false
               end) ps1 ps2)
           (andb (ir_ty_eqb r1 r2) (eff_eqb e1 e2))
  | TEvidence i1, TEvidence i2 => str_eqb i1 i2
  | _, _ => false
  end.

(* Subtyping / fits relation matching `Ir_rules.fits` *)
Fixpoint ir_ty_fits (a b : ir_ty) : bool :=
  if ir_ty_eqb a b then true
  else
    match a, b with
    | TNever, _ => true
    | TTuple xs, TTuple ys =>
        (fix go l1 l2 :=
           match l1, l2 with
           | [], [] => true
           | x :: r1, y :: r2 => andb (ir_ty_fits x y) (go r1 r2)
           | _, _ => false
           end) xs ys
    | TOption x, TOption y => ir_ty_fits x y
    | TResult k v, TResult l w => andb (ir_ty_fits k l) (ir_ty_fits v w)
    | TFn s xs r e1, TFn t ys q e2 =>
        andb (orb s (negb t))
          (andb ((fix go l1 l2 :=
                    match l1, l2 with
                    | [], [] => true
                    | x :: r1, y :: r2 => andb (ir_ty_eqb x y) (go r1 r2)
                    | _, _ => false
                    end) xs ys)
                (andb (ir_ty_fits r q) (eff_subb e1 e2)))
    | TFn _ xs r e1, TScopedFn ys q e2
    | TScopedFn xs r e1, TScopedFn ys q e2 =>
        andb ((fix go l1 l2 :=
                 match l1, l2 with
                 | [], [] => true
                 | x :: r1, y :: r2 => andb (ir_ty_eqb x y) (go r1 r2)
                 | _, _ => false
                 end) xs ys)
             (andb (ir_ty_fits r q) (eff_subb e1 e2))
    | _, _ => false
    end.

(* Law 1 storability matching `Ir_rules.storable` & `Ir_rules.parameter` *)
Fixpoint ty_wf_flag (allow_scoped : bool) (t : ir_ty) : bool :=
  match t with
  | TScopedMut x | TCell x =>
      if allow_scoped then ty_wf_flag false x else false
  | TScopedView _ ts =>
      if allow_scoped then
        (fix go l := match l with [] => true | a :: r => andb (ty_wf_flag false a) (go r) end) ts
      else false
  | TScopedFn ps r _ =>
      if allow_scoped then
        andb ((fix go l := match l with [] => true | a :: r => andb (ty_wf_flag true a) (go r) end) ps)
             (ty_wf_flag false r)
      else false
  | TTuple ts =>
      andb (2 <=? length ts)%nat
           ((fix go l := match l with [] => true | a :: r => andb (ty_wf_flag false a) (go r) end) ts)
  | TNominal _ ts =>
      (fix go l := match l with [] => true | a :: r => andb (ty_wf_flag false a) (go r) end) ts
  | TOption x | TList x | TSet x | TMutList x | TMutSet x
  | TAtomic x | TMutex x | TChannel x | TTask x => ty_wf_flag false x
  | TMap k v | TMutMap k v | TResult k v => andb (ty_wf_flag false k) (ty_wf_flag false v)
  | TFn _ ps r _ =>
      andb ((fix go l := match l with [] => true | a :: r => andb (ty_wf_flag true a) (go r) end) ps)
           (ty_wf_flag false r)
  | TUnit | TBool | TInt | TFloat | TRune | TString | TBytes
  | TRange | TFailure | TNever | TU8x16 | TI32x4 | TI64x2 | TF64x2
  | TVar _ | TEvidence _ => true
  end.

Definition storable_ty (t : ir_ty) : bool := ty_wf_flag false t.
Definition param_ty (t : ir_ty) : bool := ty_wf_flag true t.

Definition is_scoped_ty (t : ir_ty) : bool :=
  match t with
  | TScopedMut _ | TScopedView _ _ | TScopedFn _ _ _ => true
  | _ => false
  end.

Definition is_heap_ty (t : ir_ty) : bool :=
  match t with
  | TUnit | TBool | TInt | TFloat | TRune => false
  | _ => true
  end.

Definition is_fat_handle_ty (t : ir_ty) : bool :=
  match t with
  | TScopedView _ _ => true
  | _ => false
  end.

(* -------------------------------------------------------------------------- *)
(* Exact Runtime Root-Map Slot Bound & Write-Barrier Classification           *)
(* -------------------------------------------------------------------------- *)

Definition max_list (xs : list nat) : nat :=
  fold_right (fun a b => if Nat.leb a b then b else a) 0 xs.

Definition edge_slots (e : ir_edge) : list value_id := snd e.

Definition term_slots (t : ir_term) : list value_id :=
  match t with
  | TGoto e => edge_slots e
  | TBranch c e1 e2 => c :: edge_slots e1 ++ edge_slots e2
  | TSwitchTag s cs d => s :: concat (map (fun p => edge_slots (snd p)) cs) ++ edge_slots d
  | TReturn v => [v]
  | TTailSelf vs => vs
  | TUnreachable => []
  end.

Definition block_def_slots (b : ir_block) : list value_id :=
  map fst b.(b_params) ++ map i_dst b.(b_code).

Definition fn_def_slots (f : ir_func) : list value_id :=
  concat (map block_def_slots f.(fn_blocks)).

(* Def-only slot upper bound: maximum ONLY over defined SSA slots — block params
   and instruction destinations — NEVER over operand uses.
   Note: `compiler/llvm/llvm_emit.keel`'s `compute_slot_count` defensively scans
   both defs and uses. On any validated function, `fv4_root_map_and_barrier_sound`
   proves every operand and terminator use is a defined slot (< fn_slot_count f),
   so this def-only bound equals `Llvm_emit.compute_slot_count` on all valid IR
   as a non-trivial consequence of SSA def-before-use validation. *)
Definition fn_slot_count (f : ir_func) : nat :=
  match fn_def_slots f with
  | [] => 0
  | xs => S (max_list xs)
  end.

(* Mutable heap-store classification: every IR opcode that mutates a heap
   object's reference fields MUST lower to a runtime write-barriered helper
   in `runtime/native/keel_ops.c` / `keel_sched.c` calling `keel_gc_write_barrier` (FV-3a). *)
Definition is_mut_collection_op (op : string) : bool :=
  orb (str_eqb op "push")
    (orb (str_eqb op "set")
      (orb (str_eqb op "insert")
        (orb (str_eqb op "put")
          (orb (str_eqb op "remove")
            (orb (str_eqb op "pop")
              (orb (str_eqb op "clear") (str_eqb op "extend"))))))).

Definition is_mut_mutex_op (op : string) : bool :=
  orb (str_eqb op "set") (orb (str_eqb op "replace") (str_eqb op "with_lock")).

Definition is_mut_store_op (op : ir_opcode) : bool :=
  match op with
  | OpFieldSet _ => true
  | OpCellSet => true
  | OpCollectionOp name => is_mut_collection_op name
  | OpBuilderOp _ => true
  | OpMutexOp name => is_mut_mutex_op name
  | OpChannelOp name => str_eqb name "send"
  | _ => false
  end.

(* Runtime helper write-barrier contract: matches `keel_rt_field_set`,
   `keel_rt_cell_set`, `keel_rt_collection_op`, `keel_rt_builder_new/op`,
   `keel_rt_mutex_op`, and `keel_rt_channel_op` in `runtime/native/keel_ops.c`
   and `keel_sched.c` (each calls `keel_gc_write_barrier` on old->young edges). *)
Definition runtime_helper_has_write_barrier (op : ir_opcode) : bool :=
  match op with
  | OpFieldSet _ => true
  | OpCellSet => true
  | OpCollectionOp _ => true
  | OpBuilderOp _ => true
  | OpMutexOp _ => true
  | OpChannelOp _ => true
  | _ => false
  end.

(* Safepoint classification: every opcode whose runtime helper can allocate or
   trigger a minor/major GC collection. *)
Definition is_safepoint_op (op : ir_opcode) : bool :=
  match op with
  | OpLiteral (LString _) | OpLiteral (LBytes _) | OpConstGet _
  | OpIo _ | OpAsyncIo _ | OpString _ | OpTupleMake | OpConstruct _
  | OpCopy _ | OpVariant _ _ | OpListMake | OpCollectionNew | OpCollectionOp _
  | OpBuilderNew | OpBuilderOp _ | OpBuilderFreeze | OpSliceBorrow | OpSliceOp _
  | OpCellNew | OpClosureMake _ | OpCallDirect _ | OpCallIndirect
  | OpEvidenceMake _ | OpCallWitness _ | OpDeferPush | OpDeferRun
  | OpPanic | OpAtomicOp _ | OpMutexOp _ | OpChannelOp _ | OpTaskOp _
  | OpAsyncSpawn | OpAsyncAwait | OpAsyncScope | OpAsyncPool | OpParMap | OpParReduce
  | OpSimd _ => true
  | _ => false
  end.

Definition is_mut_collection_ty (t : ir_ty) : bool :=
  match t with
  | TMutList _ | TMutSet _ | TMutMap _ _ => true
  | _ => false
  end.

(* Exact intrinsic opcode effect requirements matching `lib/ir/ir_effect.ml` (INV-019) *)
Definition intrinsic_op_effects (op : ir_opcode) (arg_tys : list ir_ty) : list string :=
  match op, arg_tys with
  | OpIo _, _ | OpTrace, _ => ["IO"]
  | OpAsyncIo _, _ => ["IO"; "Async"]
  | OpFieldSet _, TNominal _ _ :: _ => ["Mut"]
  | OpCollectionOp name, recv :: _ =>
      if andb (is_mut_collection_ty recv)
              (orb (str_eqb name "push")
                (orb (str_eqb name "pop")
                  (orb (str_eqb name "set")
                    (orb (str_eqb name "insert") (str_eqb name "remove")))))
      then ["Mut"] else []
  | OpAtomicOp name, _ =>
      if orb (str_eqb name "store")
           (orb (str_eqb name "fetch_add") (str_eqb name "compare_exchange"))
      then ["Mut"] else []
  | OpMutexOp name, _ =>
      if str_eqb name "set" then ["Mut"] else []
  | OpChannelOp name, _ =>
      if orb (str_eqb name "send") (str_eqb name "recv") then ["Async"]
      else if str_eqb name "close" then ["Mut"] else []
  | OpTaskOp name, _ =>
      if str_eqb name "join" then ["Async"]
      else if str_eqb name "cancel" then ["Mut"] else []
  | OpAsyncSpawn, _ | OpAsyncAwait, _ | OpAsyncScope, _ | OpAsyncPool, _ => ["Async"]
  | _, _ => []
  end.

Definition intrinsic_may_suspend (op : ir_opcode) : bool :=
  match op with
  | OpAsyncSpawn | OpAsyncAwait | OpAsyncScope | OpAsyncPool | OpAsyncIo _ => true
  | OpChannelOp name => orb (str_eqb name "send") (str_eqb name "recv")
  | OpTaskOp name => str_eqb name "join"
  | _ => false
  end.

End KeelIrAst.
