(** FV-4: Symbolic Capability Propagation, Schema Expanding-Recursion Check,
    and Path-Sensitive Tag-Refinement Dataflow (`Ir_tags`).

    Mirrors `compiler/ir/ir_validate_types.keel`, `compiler/ir/ir_tags.keel`,
    `compiler/ir/ir_builtin.keel:eq_keys`, and `compiler/ir/ir_rules.keel`
    in pure, total, extraction-friendly Gallina. *)

From Stdlib Require Import String Ascii Bool List Arith ZArith Lia.
From KeelProofs.fv4 Require Import ir_ast.
Import ListNotations KeelIrAst.
Open Scope string_scope.
Open Scope list_scope.

(* -------------------------------------------------------------------------- *)
(* Shared Decidable List / Assoc / Lookup Helpers                             *)
(* -------------------------------------------------------------------------- *)

Fixpoint nat_mem (x : nat) (xs : list nat) : bool :=
  match xs with
  | [] => false
  | y :: rest => orb (Nat.eqb x y) (nat_mem x rest)
  end.

Definition nat_add (x : nat) (xs : list nat) : list nat :=
  if nat_mem x xs then xs else x :: xs.

Fixpoint nat_remove (x : nat) (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | y :: rest => if Nat.eqb x y then nat_remove x rest else y :: nat_remove x rest
  end.

Definition nat_inter (xs ys : list nat) : list nat :=
  filter (fun x => nat_mem x ys) xs.

Definition nat_union (xs ys : list nat) : list nat :=
  fold_right nat_add ys xs.

Definition nat_subb (xs ys : list nat) : bool :=
  forallb (fun x => nat_mem x ys) xs.

Definition nat_set_eqb (xs ys : list nat) : bool :=
  andb (nat_subb xs ys) (nat_subb ys xs).

Definition str_add (x : string) (xs : list string) : list string :=
  if str_mem x xs then xs else x :: xs.

Definition str_union (xs ys : list string) : list string :=
  fold_right str_add xs ys.

Definition str_subb (xs ys : list string) : bool :=
  forallb (fun x => str_mem x ys) xs.

Definition str_set_eqb (xs ys : list string) : bool :=
  andb (str_subb xs ys) (str_subb ys xs).

Fixpoint nodup_str (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: rest => andb (negb (str_mem x rest)) (nodup_str rest)
  end.

Fixpoint nodup_nat (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: rest => andb (negb (nat_mem x rest)) (nodup_nat rest)
  end.

Fixpoint assoc_str {A : Type} (k : string) (xs : list (string * A)) : option A :=
  match xs with
  | [] => None
  | (k', v) :: rest => if str_eqb k k' then Some v else assoc_str k rest
  end.

Fixpoint assoc_nat {A : Type} (k : nat) (xs : list (nat * A)) : option A :=
  match xs with
  | [] => None
  | (k', v) :: rest => if Nat.eqb k k' then Some v else assoc_nat k rest
  end.

Fixpoint lookup_func (name : string) (fns : list ir_func) : option ir_func :=
  match fns with
  | [] => None
  | f :: rest => if str_eqb name f.(fn_name) then Some f else lookup_func name rest
  end.

Definition bind_res {A B : Type} (r : sum string A) (f : A -> sum string B) : sum string B :=
  match r with
  | inl e => inl e
  | inr a => f a
  end.

Definition check_cond (b : bool) (msg : string) : sum string unit :=
  if b then inr tt else inl msg.

Fixpoint check_all {A : Type} (f : A -> sum string unit) (xs : list A) : sum string unit :=
  match xs with
  | [] => inr tt
  | x :: rest => bind_res (f x) (fun _ => check_all f rest)
  end.

Fixpoint ty_list_fits (actual expected : list ir_ty) : bool :=
  match actual, expected with
  | [], [] => true
  | a :: r1, b :: r2 => andb (ir_ty_fits a b) (ty_list_fits r1 r2)
  | _, _ => false
  end.

Fixpoint ty_list_eqb (xs ys : list ir_ty) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: r1, y :: r2 => andb (ir_ty_eqb x y) (ty_list_eqb r1 r2)
  | _, _ => false
  end.

(* -------------------------------------------------------------------------- *)
(* Schema Access, Substitution & Type Well-Formedness                         *)
(* -------------------------------------------------------------------------- *)

Definition schema_params (s : ir_schema) : list string :=
  match s with
  | SPoly ps _ => ps
  | _ => []
  end.

Definition schema_body (s : ir_schema) : ir_schema :=
  match s with
  | SPoly _ body => body
  | other => other
  end.

Definition schema_arity (s : ir_schema) : nat :=
  length (schema_params s).

Definition schema_fields (s : ir_schema) : list ir_field :=
  match schema_body s with
  | SRecord fs | SClass fs => fs
  | SEnum cs => concat (map snd cs)
  | SPoly _ _ => []
  end.

Definition is_record_schema (s : ir_schema) : bool :=
  match s with
  | SRecord _ | SPoly _ (SRecord _) => true
  | _ => false
  end.

Definition is_buildable_ty (schemas : list (string * ir_schema)) (t : ir_ty) : bool :=
  match t with
  | TBytes | TList _ | TSet _ | TMap _ _ => true
  | TNominal n _ =>
      match assoc_str n schemas with
      | Some s => is_record_schema s
      | None => false
      end
  | _ => false
  end.

Definition ty_children (t : ir_ty) : list ir_ty :=
  match t with
  | TOption x | TList x | TSet x | TMutList x | TMutSet x
  | TAtomic x | TMutex x | TChannel x | TTask x
  | TScopedMut x | TCell x => [x]
  | TMap k v | TMutMap k v | TResult k v => [k; v]
  | TTuple xs | TNominal _ xs | TScopedView _ xs => xs
  | TFn _ ps r _ | TScopedFn ps r _ => r :: ps
  | _ => []
  end.

Fixpoint ty_vars_of (t : ir_ty) : list string :=
  match t with
  | TVar n => [n]
  | TOption x | TList x | TSet x | TMutList x | TMutSet x
  | TAtomic x | TMutex x | TChannel x | TTask x
  | TScopedMut x | TCell x => ty_vars_of x
  | TResult a b | TMap a b | TMutMap a b => ty_vars_of a ++ ty_vars_of b
  | TTuple xs | TNominal _ xs | TScopedView _ xs =>
      (fix go l := match l with [] => [] | a :: r => ty_vars_of a ++ go r end) xs
  | TFn _ ps r _ | TScopedFn ps r _ =>
      (fix go l := match l with [] => [] | a :: r => ty_vars_of a ++ go r end) ps ++ ty_vars_of r
  | _ => []
  end.

Definition ty_contains_var (v : string) (t : ir_ty) : bool :=
  str_mem v (ty_vars_of t).

Fixpoint subst_ty (env : list (string * ir_ty)) (t : ir_ty) : ir_ty :=
  match t with
  | TVar n =>
      match assoc_str n env with
      | Some x => x
      | None => t
      end
  | TOption x => TOption (subst_ty env x)
  | TList x => TList (subst_ty env x)
  | TSet x => TSet (subst_ty env x)
  | TMutList x => TMutList (subst_ty env x)
  | TMutSet x => TMutSet (subst_ty env x)
  | TAtomic x => TAtomic (subst_ty env x)
  | TMutex x => TMutex (subst_ty env x)
  | TChannel x => TChannel (subst_ty env x)
  | TTask x => TTask (subst_ty env x)
  | TCell x => TCell (subst_ty env x)
  | TScopedMut x => TScopedMut (subst_ty env x)
  | TMap k v => TMap (subst_ty env k) (subst_ty env v)
  | TMutMap k v => TMutMap (subst_ty env k) (subst_ty env v)
  | TResult a b => TResult (subst_ty env a) (subst_ty env b)
  | TTuple xs =>
      TTuple ((fix go l := match l with [] => [] | a :: r => subst_ty env a :: go r end) xs)
  | TNominal n xs =>
      TNominal n ((fix go l := match l with [] => [] | a :: r => subst_ty env a :: go r end) xs)
  | TScopedView n xs =>
      TScopedView n ((fix go l := match l with [] => [] | a :: r => subst_ty env a :: go r end) xs)
  | TFn s ps r es =>
      TFn s ((fix go l := match l with [] => [] | a :: r => subst_ty env a :: go r end) ps)
            (subst_ty env r) es
  | TScopedFn ps r es =>
      TScopedFn ((fix go l := match l with [] => [] | a :: r => subst_ty env a :: go r end) ps)
                (subst_ty env r) es
  | TUnit | TBool | TInt | TFloat | TRune | TString | TBytes
  | TRange | TFailure | TNever | TU8x16 | TI32x4 | TI64x2 | TF64x2
  | TEvidence _ => t
  end.

Definition subst_fields (env : list (string * ir_ty)) (fs : list ir_field) : list ir_field :=
  map (fun f => mkIrField f.(fld_name) f.(fld_mut) (subst_ty env f.(fld_ty))) fs.

Definition instantiate_schema (schemas : list (string * ir_schema)) (name : string)
    (ts : list ir_ty) : option ir_schema :=
  match assoc_str name schemas with
  | None => None
  | Some (SPoly ps body) =>
      if Nat.eqb (length ps) (length ts) then
        let env := combine ps ts in
        match body with
        | SRecord fs => Some (SRecord (subst_fields env fs))
        | SClass fs => Some (SClass (subst_fields env fs))
        | SEnum cs => Some (SEnum (map (fun '(c, fs) => (c, subst_fields env fs)) cs))
        | SPoly _ _ => None
        end
      else None
  | Some s =>
      if Nat.eqb (length ts) 0 then Some s else None
  end.

Definition schema_shape (schemas : list (string * ir_schema)) (t : ir_ty) : option ir_schema :=
  match t with
  | TNominal n ts => instantiate_schema schemas n ts
  | TScopedMut (TNominal n ts) => instantiate_schema schemas n ts
  | _ => None
  end.

Fixpoint find_field (k : string) (fs : list ir_field) : option ir_field :=
  match fs with
  | [] => None
  | f :: rest => if str_eqb f.(fld_name) k then Some f else find_field k rest
  end.

Definition lookup_schema_field (s : ir_schema) (k : string) : option ir_field :=
  match s with
  | SRecord fs | SClass fs => find_field k fs
  | _ => None
  end.

Definition variants_of_ty (schemas : list (string * ir_schema)) (t : ir_ty)
    : option (list (string * list ir_ty)) :=
  match t with
  | TOption x => Some [("None", []); ("Some", [x])]
  | TResult v e => Some [("Ok", [v]); ("Err", [e])]
  | TNominal n ts =>
      match instantiate_schema schemas n ts with
      | Some (SEnum cs) => Some (map (fun '(c, fs) => (c, map fld_ty fs)) cs)
      | _ => None
      end
  | _ => None
  end.

Definition variant_owner (t : ir_ty) : option string :=
  match t with
  | TOption _ => Some "Option"
  | TResult _ _ => Some "Result"
  | TNominal m _ => Some m
  | _ => None
  end.

Definition showable_ty (t : ir_ty) : bool :=
  match t with
  | TUnit | TBool | TInt | TFloat | TRune | TString
  | TU8x16 | TI32x4 | TI64x2 | TF64x2 => true
  | _ => false
  end.

Definition is_evidence_ty (t : ir_ty) : bool :=
  match t with
  | TEvidence _ => true
  | _ => false
  end.

(* -------------------------------------------------------------------------- *)
(* Symbolic Capability Lattice (Data ⊂ Sendable, Key, EqOnly, HashOnly, Show) *)
(* -------------------------------------------------------------------------- *)

Inductive ir_cap : Type :=
| CapSend
| CapData
| CapKey
| CapEqOnly
| CapHashOnly
| CapKeyExec
| CapShow.

Definition cap_eqb (a b : ir_cap) : bool :=
  match a, b with
  | CapSend, CapSend | CapData, CapData | CapKey, CapKey
  | CapEqOnly, CapEqOnly | CapHashOnly, CapHashOnly
  | CapKeyExec, CapKeyExec | CapShow, CapShow => true
  | _, _ => false
  end.

Definition cap_is_send (c : ir_cap) : bool :=
  match c with CapSend => true | _ => false end.

Fixpoint ty_mem (t : ir_ty) (ts : list ir_ty) : bool :=
  match ts with
  | [] => false
  | x :: rest => orb (ir_ty_eqb t x) (ty_mem t rest)
  end.

Definition cap_req_list := list (string * ir_cap).

Definition add_cap_req (v : string) (c : ir_cap) (reqs : cap_req_list) : cap_req_list :=
  if existsb (fun p => andb (str_eqb (fst p) v) (cap_eqb (snd p) c)) reqs
  then reqs else (v, c) :: reqs.

Fixpoint structural_cap (fuel : nat) (schemas : list (string * ir_schema))
    (cap : ir_cap) (seen : list ir_ty) (t : ir_ty) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
      let send := cap_is_send cap in
      match t with
      | TVar _ => true
      | TAtomic x => andb send (orb (ir_ty_eqb x TInt) (ir_ty_eqb x TBool))
      | TMutex x | TChannel x | TTask x =>
          andb send (structural_cap fuel' schemas cap seen x)
      | TFn s _ _ _ => andb send s
      | TMutList _ | TMutSet _ | TMutMap _ _
      | TScopedMut _ | TScopedView _ _ | TScopedFn _ _ _ | TCell _ => false
      | TTuple ts =>
          andb (2 <=? length ts)%nat
               (forallb (structural_cap fuel' schemas cap seen) ts)
      | TNominal n ts =>
          if ty_mem t seen then true
          else
            match instantiate_schema schemas n ts with
            | Some (SRecord fs) =>
                forallb (fun f => andb (negb f.(fld_mut))
                                       (structural_cap fuel' schemas cap (t :: seen) f.(fld_ty))) fs
            | Some (SEnum cs) =>
                forallb (fun f => andb (negb f.(fld_mut))
                                       (structural_cap fuel' schemas cap (t :: seen) f.(fld_ty)))
                        (concat (map snd cs))
            | _ => false
            end
      | TOption x | TList x | TSet x => structural_cap fuel' schemas cap seen x
      | TMap k v | TResult k v =>
          andb (structural_cap fuel' schemas cap seen k)
               (structural_cap fuel' schemas cap seen v)
      | TUnit | TBool | TInt | TFloat | TRune | TString | TBytes
      | TRange | TFailure | TNever | TU8x16 | TI32x4 | TI64x2 | TF64x2
      | TEvidence _ => true
      end
  end.

Definition func_is_pure (f : ir_func) : bool :=
  let decl_pure := match f.(fn_declared) with None => true | Some es => Nat.eqb (length es) 0 end in
  andb (Nat.eqb (length f.(fn_effects)) 0) decl_pure.

Definition check_key_method (fns : list ir_func) (name : string)
    (args : list ir_ty) (res : ir_ty) : bool :=
  match lookup_func name fns with
  | None => false
  | Some f =>
      andb (func_is_pure f)
        (andb (Nat.eqb (length f.(fn_params)) (length args))
              (andb (ty_list_fits args f.(fn_params))
                    (ir_ty_fits f.(fn_ret) res)))
  end.

Fixpoint require_cap_aux (fuel : nat) (schemas : list (string * ir_schema))
    (fns : list ir_func) (cap : ir_cap) (t : ir_ty) : sum string unit :=
  match fuel with
  | 0 => inl "capability check fuel exhausted"
  | S fuel' =>
      match t with
      | TVar _ => inr tt
      | _ =>
          match cap with
          | CapShow => check_cond (showable_ty t) "invalid Show operand"
          | CapData =>
              check_cond (structural_cap fuel' schemas CapData [] t)
                         "type does not satisfy Data"
          | CapSend =>
              check_cond (structural_cap fuel' schemas CapSend [] t)
                         "type does not satisfy Sendable"
          | CapKey | CapEqOnly | CapHashOnly | CapKeyExec =>
              match t with
              | TUnit | TBool | TInt | TRune | TString | TBytes
              | TU8x16 | TI32x4 | TI64x2 => inr tt
              | TOption x | TList x | TSet x => require_cap_aux fuel' schemas fns cap x
              | TMap k v =>
                  bind_res (require_cap_aux fuel' schemas fns cap k) (fun _ =>
                  require_cap_aux fuel' schemas fns cap v)
              | TTuple xs =>
                  bind_res (check_cond (2 <=? length xs)%nat "tuple requires at least two elements") (fun _ =>
                  check_all (require_cap_aux fuel' schemas fns cap) xs)
              | TNominal n _ =>
                  bind_res (check_cond (structural_cap fuel' schemas CapData [] t)
                                       "key type must satisfy Data") (fun _ =>
                  bind_res (check_cond (check_key_method fns (n ++ ".eq") [t; t] TBool)
                                       "key type lacks pure Eq.eq method") (fun _ =>
                  check_cond (check_key_method fns (n ++ ".hash")
                                               [t; TScopedView "HashState" []] TUnit)
                             "key type lacks pure Hashable.hash method"))
              | _ => inl "invalid collection key type (lacks Eq+Hashable)"
              end
          end
      end
  end.

Definition require_cap (schemas : list (string * ir_schema)) (fns : list ir_func)
    (cap : ir_cap) (t : ir_ty) : sum string unit :=
  require_cap_aux (S (32 + 4 * length schemas)) schemas fns cap t.

Fixpoint ty_has_var (t : ir_ty) : bool :=
  match t with
  | TVar _ => true
  | TOption x | TList x | TSet x | TMutList x | TMutSet x
  | TAtomic x | TMutex x | TChannel x | TTask x | TScopedMut x | TCell x =>
      ty_has_var x
  | TResult a b | TMap a b | TMutMap a b => orb (ty_has_var a) (ty_has_var b)
  | TTuple xs | TNominal _ xs | TScopedView _ xs => existsb ty_has_var xs
  | TFn _ ps r _ | TScopedFn ps r _ => orb (existsb ty_has_var ps) (ty_has_var r)
  | TUnit | TBool | TInt | TFloat | TRune | TString | TBytes
  | TRange | TFailure | TNever | TU8x16 | TI32x4 | TI64x2 | TF64x2
  | TEvidence _ => false
  end.

Definition concrete_data_ty (schemas : list (string * ir_schema)) (t : ir_ty) : bool :=
  andb (negb (ty_has_var t))
       (structural_cap (32 + 4 * length schemas) schemas CapData [] t).

Fixpoint eq_keys_ok_aux (fuel : nat) (schemas : list (string * ir_schema))
    (fns : list ir_func) (seen : list ir_ty) (t : ir_ty) : sum string unit :=
  match fuel with
  | 0 => inr tt
  | S fuel' =>
      match t with
      | TSet k | TMutSet k => require_cap schemas fns CapEqOnly k
      | TMap k v | TMutMap k v =>
          bind_res (require_cap schemas fns CapEqOnly k) (fun _ =>
          eq_keys_ok_aux fuel' schemas fns seen v)
      | TList x | TOption x | TMutList x => eq_keys_ok_aux fuel' schemas fns seen x
      | TResult x y =>
          bind_res (eq_keys_ok_aux fuel' schemas fns seen x) (fun _ =>
          eq_keys_ok_aux fuel' schemas fns seen y)
      | TTuple xs => check_all (eq_keys_ok_aux fuel' schemas fns seen) xs
      | TNominal n xs =>
          if ty_mem t seen then inr tt
          else
            match instantiate_schema schemas n xs with
            | Some s => check_all (fun f => eq_keys_ok_aux fuel' schemas fns (t :: seen) f.(fld_ty))
                                  (schema_fields s)
            | None => inl "unknown schema in equality check"
            end
      | _ => inr tt
      end
  end.

Definition eq_keys_ok (schemas : list (string * ir_schema)) (fns : list ir_func) (t : ir_ty)
    : sum string unit :=
  eq_keys_ok_aux (S (32 + 4 * length schemas)) schemas fns [] t.

(* -------------------------------------------------------------------------- *)
(* Schema-Aware Well-Formedness & Expanding Generic Recursion Flow Graph      *)
(* -------------------------------------------------------------------------- *)

Fixpoint wf_ty_in (schemas : list (string * ir_schema)) (allow_scoped : bool) (t : ir_ty) : bool :=
  match t with
  | TScopedMut inner =>
      if allow_scoped then andb (wf_ty_in schemas false inner) (is_buildable_ty schemas inner)
      else false
  | TScopedView name xs =>
      if allow_scoped then
        if orb (str_eqb name "AsyncScope")
               (orb (str_eqb name "ByteSlice") (str_eqb name "HashState")) then
          Nat.eqb (length xs) 0
        else if str_eqb name "MutexGuard" then
          match xs with
          | [x] => wf_ty_in schemas false x
          | _ => false
          end
        else false
      else false
  | TCell inner =>
      if allow_scoped then wf_ty_in schemas false inner else false
  | TScopedFn ps r _ =>
      if allow_scoped then
        andb ((fix go l := match l with [] => true | a :: rest => andb (wf_ty_in schemas true a) (go rest) end) ps)
             (wf_ty_in schemas false r)
      else false
  | TTuple ts =>
      andb (2 <=? length ts)%nat
           ((fix go l := match l with [] => true | a :: rest => andb (wf_ty_in schemas false a) (go rest) end) ts)
  | TAtomic x => orb (ir_ty_eqb x TInt) (ir_ty_eqb x TBool)
  | TNominal n ts =>
      match assoc_str n schemas with
      | Some s =>
          andb (Nat.eqb (length ts) (schema_arity s))
               ((fix go l := match l with [] => true | a :: rest => andb (wf_ty_in schemas false a) (go rest) end) ts)
      | None => false
      end
  | TOption x | TList x | TSet x | TMutList x | TMutSet x
  | TMutex x | TChannel x | TTask x => wf_ty_in schemas false x
  | TMap k v | TMutMap k v | TResult k v =>
      andb (wf_ty_in schemas false k) (wf_ty_in schemas false v)
  | TFn _ ps r _ =>
      andb ((fix go l := match l with [] => true | a :: rest => andb (wf_ty_in schemas true a) (go rest) end) ps)
           (wf_ty_in schemas false r)
  | TUnit | TBool | TInt | TFloat | TRune | TString | TBytes
  | TRange | TFailure | TNever | TU8x16 | TI32x4 | TI64x2 | TF64x2
  | TVar _ | TEvidence _ => true
  end.

Definition flow_node := (string * nat * string)%type.

Definition flow_node_eqb (a b : flow_node) : bool :=
  let '(n1, c1, v1) := a in
  let '(n2, c2, v2) := b in
  andb (str_eqb n1 n2) (andb (Nat.eqb c1 c2) (str_eqb v1 v2)).

Definition flow_node_mem (x : flow_node) (xs : list flow_node) : bool :=
  existsb (flow_node_eqb x) xs.

Definition flow_edge := (flow_node * flow_node)%type.

Fixpoint schema_param_edges (schemas : list (string * ir_schema)) (src : string)
    (t : ir_ty) : list (flow_edge * bool) :=
  let direct :=
    match t with
    | TNominal n ts | TScopedView n ts =>
        match assoc_str n schemas with
        | Some s =>
            concat
              (map (fun '(p, arg) =>
                      let wraps := match arg with TVar _ => false | _ => true end in
                      map (fun v => (((src, 0%nat, v), (n, 0%nat, p)), wraps)) (ty_vars_of arg))
                   (combine (schema_params s) ts))
        | None => []
        end
    | _ => []
    end in
  let sub :=
    match t with
    | TOption x | TList x | TSet x | TMutList x | TMutSet x
    | TAtomic x | TMutex x | TChannel x | TTask x
    | TScopedMut x | TCell x => schema_param_edges schemas src x
    | TMap k v | TMutMap k v | TResult k v =>
        schema_param_edges schemas src k ++ schema_param_edges schemas src v
    | TTuple xs | TNominal _ xs | TScopedView _ xs =>
        (fix go (l : list ir_ty) :=
           match l with [] => [] | x :: r => schema_param_edges schemas src x ++ go r end) xs
    | TFn _ ps r _ | TScopedFn ps r _ =>
        schema_param_edges schemas src r ++
        (fix go (l : list ir_ty) :=
           match l with [] => [] | x :: r => schema_param_edges schemas src x ++ go r end) ps
    | _ => []
    end in
  direct ++ sub.

Definition flow_adj (edges : list flow_edge) (cur : flow_node) : list flow_node :=
  concat (map (fun e => if flow_node_eqb (fst e) cur then [snd e] else []) edges).

Fixpoint flow_reaches (fuel : nat) (edges : list flow_edge)
    (seen : list flow_node) (start cur : flow_node) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
      if flow_node_eqb cur start then true
      else if flow_node_mem cur seen then false
      else existsb (flow_reaches fuel' edges (cur :: seen) start) (flow_adj edges cur)
  end.

Definition check_flow_finite (tagged_edges : list (flow_edge * bool)) : bool :=
  let edges := map fst tagged_edges in
  let growing := map fst (filter snd tagged_edges) in
  let fuel := S (length edges + length growing) in
  forallb (fun '(s, e) => negb (flow_reaches fuel edges [] s e)) growing.

Definition check_unique_fields (fs : list ir_field) : sum string unit :=
  check_cond (nodup_str (map fld_name fs)) "duplicate schema field".

Definition check_schema_entry (schemas : list (string * ir_schema)) (entry : string * ir_schema)
    : sum string unit :=
  let '(name, sch) := entry in
  let ps := schema_params sch in
  bind_res (check_cond (nodup_str ps) "duplicate schema type parameter") (fun _ =>
  bind_res (match sch with SPoly _ (SPoly _ _) => inl "nested schema binder" | _ => inr tt end) (fun _ =>
  bind_res (match schema_body sch with
            | SRecord fs | SClass fs => check_unique_fields fs
            | SEnum cs =>
                bind_res (check_cond (nodup_str (map fst cs)) "duplicate enum variant") (fun _ =>
                check_all (fun c => check_unique_fields (snd c)) cs)
            | SPoly _ _ => inl "nested schema binder"
            end) (fun _ =>
  let fs := schema_fields sch in
  check_all (fun f =>
               bind_res (check_cond (storable_ty f.(fld_ty)) "scoped field in schema") (fun _ =>
               bind_res (check_cond (str_subb (ty_vars_of f.(fld_ty)) ps)
                                    "unbound type variable in schema") (fun _ =>
               check_cond (wf_ty_in schemas false f.(fld_ty))
                          "ill-formed field type in schema"))) fs))).

Fixpoint wf_ty_caps_aux (fuel : nat) (schemas : list (string * ir_schema)) (fns : list ir_func)
    (seen : list ir_ty) (t : ir_ty) : sum string unit :=
  match fuel with
  | 0 => inl "capability check fuel exhausted"
  | S fuel' =>
      match t with
      | TScopedView name [x] =>
          if str_eqb name "MutexGuard" then
            bind_res (require_cap schemas fns CapSend x) (fun _ =>
            wf_ty_caps_aux fuel' schemas fns seen x)
          else inr tt
      | TSet k | TMutSet k =>
          bind_res (require_cap schemas fns CapData k) (fun _ =>
          bind_res (require_cap schemas fns CapKey k) (fun _ =>
          wf_ty_caps_aux fuel' schemas fns seen k))
      | TMap k v | TMutMap k v =>
          bind_res (require_cap schemas fns CapData k) (fun _ =>
          bind_res (require_cap schemas fns CapKey k) (fun _ =>
          bind_res (wf_ty_caps_aux fuel' schemas fns seen k) (fun _ =>
          wf_ty_caps_aux fuel' schemas fns seen v)))
      | TMutex x | TChannel x | TTask x =>
          bind_res (require_cap schemas fns CapSend x) (fun _ =>
          wf_ty_caps_aux fuel' schemas fns seen x)
      | TOption x | TList x | TMutList x | TAtomic x | TScopedMut x | TCell x =>
          wf_ty_caps_aux fuel' schemas fns seen x
      | TResult a b =>
          bind_res (wf_ty_caps_aux fuel' schemas fns seen a) (fun _ =>
          wf_ty_caps_aux fuel' schemas fns seen b)
      | TTuple xs =>
          check_all (wf_ty_caps_aux fuel' schemas fns seen) xs
      | TNominal n ts =>
          bind_res (check_all (wf_ty_caps_aux fuel' schemas fns seen) ts) (fun _ =>
          if orb (ty_mem t seen) (Nat.eqb (length ts) 0) then inr tt
          else
            match instantiate_schema schemas n ts with
            | Some s =>
                check_all (fun f => wf_ty_caps_aux fuel' schemas fns (t :: seen) f.(fld_ty))
                          (schema_fields s)
            | None => inl "unknown nominal in capability check"
            end)
      | TFn _ ps r _ | TScopedFn ps r _ =>
          bind_res (check_all (wf_ty_caps_aux fuel' schemas fns seen) ps) (fun _ =>
          wf_ty_caps_aux fuel' schemas fns seen r)
      | _ => inr tt
      end
  end.

Definition wf_ty_caps (schemas : list (string * ir_schema)) (fns : list ir_func)
    (t : ir_ty) : sum string unit :=
  wf_ty_caps_aux (S (32 + 4 * length schemas)) schemas fns [] t.

Definition check_schemas (schemas : list (string * ir_schema)) (fns : list ir_func)
    : sum string unit :=
  bind_res (check_all (check_schema_entry schemas) schemas) (fun _ =>
  let edges :=
    concat (map (fun '(name, sch) =>
                   concat (map (fun f => schema_param_edges schemas name f.(fld_ty))
                               (schema_fields sch))) schemas) in
  bind_res (check_cond (check_flow_finite edges)
                       "expanding generic recursion in schema") (fun _ =>
  check_all (fun '(name, sch) =>
               let self := TNominal name (map TVar (schema_params sch)) in
               check_all (fun f => wf_ty_caps_aux (S (32 + 4 * length schemas)) schemas fns [self] f.(fld_ty))
                         (schema_fields sch)) schemas)).

(* -------------------------------------------------------------------------- *)
(* Ir_tags: Path-Sensitive Tag-Refinement Dataflow                            *)
(* -------------------------------------------------------------------------- *)

Definition tag_facts := list (value_id * list string).

Definition tag_lookup (id : value_id) (m : tag_facts) : option (list string) :=
  assoc_nat id m.

Fixpoint tag_remove (id : value_id) (m : tag_facts) : tag_facts :=
  match m with
  | [] => []
  | (k, v) :: rest => if Nat.eqb k id then tag_remove id rest else (k, v) :: tag_remove id rest
  end.

Definition tag_assign (m : tag_facts) (id : value_id) (ts : option (list string)) : tag_facts :=
  let m' := tag_remove id m in
  match ts with
  | None => m'
  | Some xs => (id, xs) :: m'
  end.

Definition tag_restrict (m : tag_facts) (id : value_id) (allowed : list string) : tag_facts :=
  let possible :=
    match tag_lookup id m with
    | None => allowed
    | Some old => filter (fun t => str_mem t old) allowed
    end in
  tag_assign m id (Some possible).

Definition tag_merge (a b : tag_facts) : tag_facts :=
  concat (map (fun '(k, ts1) =>
                 match tag_lookup k b with
                 | Some ts2 => [(k, str_union ts1 ts2)]
                 | None => []
                 end) a).

Definition tag_facts_eqb (a b : tag_facts) : bool :=
  andb (forallb (fun '(k, ts1) =>
                   match tag_lookup k b with
                   | Some ts2 => str_set_eqb ts1 ts2
                   | None => false
                   end) a)
       (forallb (fun '(k, _) =>
                   match tag_lookup k a with
                   | Some _ => true
                   | None => false
                   end) b).

Definition tag_edge (m : tag_facts) (params : list ir_param) (args : list value_id) : tag_facts :=
  fold_left (fun acc '(p, arg) => tag_assign acc (fst p) (tag_lookup arg m))
            (combine params args) m.

Definition tag_except (all remove : list string) : list string :=
  filter (fun t => negb (str_mem t remove)) all.

Definition tag_cases (schemas : list (string * ir_schema)) (ty : ir_ty) : option (list string) :=
  match variants_of_ty schemas ty with
  | Some vs => Some (map fst vs)
  | None => None
  end.

Definition check_payload_refined (schemas : list (string * ir_schema)) (ty : ir_ty)
    (facts : tag_facts) (scrut : value_id) (idx : nat) (res : ir_ty) : sum string unit :=
  match variants_of_ty schemas ty with
  | None => inl "payload requires variant receiver"
  | Some vs =>
      check_all (fun '(tag, flds) =>
                   let possible :=
                     match tag_lookup scrut facts with
                     | None => true
                     | Some ts => str_mem tag ts
                     end in
                   if possible then
                     match nth_error flds idx with
                     | Some ft => check_cond (ir_ty_fits ft res) "payload projection type mismatch"
                     | None => inl "payload projection index out of bounds"
                     end
                   else inr tt) vs
  end.

Definition switch_tags_exhaustive (schemas : list (string * ir_schema)) (ty : ir_ty)
    (case_tags : list string) : bool :=
  match tag_cases schemas ty with
  | Some all => str_subb all case_tags
  | None => false
  end.
