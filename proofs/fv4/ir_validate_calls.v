(** FV-4: Generic Instantiation Solver (`ir_instantiate`), Cross-Function
    Evidence-Token Provenance Graph & Witness Coherence (`ir_validate_calls`).

    Mirrors `compiler/ir/ir_instantiate.keel`, `compiler/ir/ir_validate_graph.keel`,
    and `compiler/ir/ir_validate_calls.keel` in pure, total Gallina. *)

From Stdlib Require Import String Bool List Arith.
From KeelProofs.fv4 Require Import ir_ast ir_validate_caps ir_validate_builtins.
Import ListNotations KeelIrAst.
Open Scope string_scope.
Open Scope list_scope.

(* -------------------------------------------------------------------------- *)
(* Effect & Type Substitution + Generic Instantiation Solver                  *)
(* -------------------------------------------------------------------------- *)

Definition is_eff_var (s : string) : bool :=
  negb (orb (str_eqb s "IO") (orb (str_eqb s "Mut") (str_eqb s "Async"))).

Definition func_declared_row (f : ir_func) : list string :=
  match f.(fn_declared) with
  | None => f.(fn_effects)
  | Some es => es
  end.

Definition norm_effs (es : list string) : list string :=
  fold_right str_add [] es.

Definition subst_effs (eenv : list (string * list string)) (es : list string) : list string :=
  norm_effs
    (concat
       (map (fun e =>
               if is_eff_var e then
                 match assoc_str e eenv with
                 | Some xs => xs
                 | None => [e]
                 end
               else [e]) es)).

Fixpoint subst_ty_eff (tenv : list (string * ir_ty)) (eenv : list (string * list string))
    (t : ir_ty) : ir_ty :=
  match t with
  | TVar n => match assoc_str n tenv with Some x => x | None => t end
  | TOption x => TOption (subst_ty_eff tenv eenv x)
  | TList x => TList (subst_ty_eff tenv eenv x)
  | TSet x => TSet (subst_ty_eff tenv eenv x)
  | TMutList x => TMutList (subst_ty_eff tenv eenv x)
  | TMutSet x => TMutSet (subst_ty_eff tenv eenv x)
  | TAtomic x => TAtomic (subst_ty_eff tenv eenv x)
  | TMutex x => TMutex (subst_ty_eff tenv eenv x)
  | TChannel x => TChannel (subst_ty_eff tenv eenv x)
  | TTask x => TTask (subst_ty_eff tenv eenv x)
  | TCell x => TCell (subst_ty_eff tenv eenv x)
  | TScopedMut x => TScopedMut (subst_ty_eff tenv eenv x)
  | TMap k v => TMap (subst_ty_eff tenv eenv k) (subst_ty_eff tenv eenv v)
  | TMutMap k v => TMutMap (subst_ty_eff tenv eenv k) (subst_ty_eff tenv eenv v)
  | TResult a b => TResult (subst_ty_eff tenv eenv a) (subst_ty_eff tenv eenv b)
  | TTuple xs =>
      TTuple ((fix go l := match l with [] => [] | a :: r => subst_ty_eff tenv eenv a :: go r end) xs)
  | TNominal n xs =>
      TNominal n ((fix go l := match l with [] => [] | a :: r => subst_ty_eff tenv eenv a :: go r end) xs)
  | TScopedView n xs =>
      TScopedView n ((fix go l := match l with [] => [] | a :: r => subst_ty_eff tenv eenv a :: go r end) xs)
  | TFn s ps r effs =>
      TFn s ((fix go l := match l with [] => [] | a :: r => subst_ty_eff tenv eenv a :: go r end) ps)
            (subst_ty_eff tenv eenv r) (subst_effs eenv effs)
  | TScopedFn ps r effs =>
      TScopedFn ((fix go l := match l with [] => [] | a :: r => subst_ty_eff tenv eenv a :: go r end) ps)
                (subst_ty_eff tenv eenv r) (subst_effs eenv effs)
  | _ => t
  end.

Fixpoint join_ty (a b : ir_ty) : option ir_ty :=
  if ir_ty_eqb a TNever then Some b
  else if orb (ir_ty_eqb b TNever) (ir_ty_eqb a b) then Some a
  else
    match a, b with
    | TTuple xs, TTuple ys =>
        if Nat.eqb (length xs) (length ys) then
          let fix go l1 l2 :=
            match l1, l2 with
            | [], [] => Some []
            | x :: r1, y :: r2 =>
                match join_ty x y, go r1 r2 with
                | Some j, Some rest => Some (j :: rest)
                | _, _ => None
                end
            | _, _ => None
            end in
          match go xs ys with Some js => Some (TTuple js) | None => None end
        else None
    | TOption x, TOption y =>
        match join_ty x y with Some j => Some (TOption j) | None => None end
    | TResult x u, TResult y v =>
        match join_ty x y, join_ty u v with
        | Some ok, Some err => Some (TResult ok err)
        | _, _ => None
        end
    | TFn s ps x es, TFn t qs y fs =>
        if ty_list_eqb ps qs then
          match join_ty x y with
          | Some ret => Some (TFn (andb s t) ps ret (norm_effs (es ++ fs)))
          | None => None
          end
        else None
    | _, _ => None
    end.

Fixpoint ty_eff_vars (t : ir_ty) : list string :=
  match t with
  | TOption x | TList x | TSet x | TMutList x | TMutSet x
  | TAtomic x | TMutex x | TChannel x | TTask x
  | TScopedMut x | TCell x => ty_eff_vars x
  | TMap k v | TMutMap k v | TResult k v => ty_eff_vars k ++ ty_eff_vars v
  | TTuple xs | TNominal _ xs | TScopedView _ xs =>
      (fix go (l : list ir_ty) :=
         match l with [] => [] | x :: r => ty_eff_vars x ++ go r end) xs
  | TFn _ ps r es | TScopedFn ps r es =>
      filter is_eff_var es ++ ty_eff_vars r ++
      (fix go (l : list ir_ty) :=
         match l with [] => [] | x :: r' => ty_eff_vars x ++ go r' end) ps
  | _ => []
  end.

Definition func_eff_vars (f : ir_func) : list string :=
  norm_effs
    (filter is_eff_var f.(fn_eff_params) ++
     concat (map ty_eff_vars f.(fn_params)) ++
     ty_eff_vars f.(fn_ret) ++
     filter is_eff_var (func_declared_row f)).

Record ir_binding : Type := mkIrBinding {
  bd_types   : list (string * ir_ty);
  bd_effects : list (string * list string);
}.

Record eff_constraint : Type := mkEffConstraint {
  ec_names  : list string;
  ec_needed : list string;
  ec_upper  : option (list string);
}.

Record solve_state : Type := mkSolveState {
  ss_types     : list (string * ir_ty);
  ss_invariant : list string;
  ss_effects   : list (string * list string);
  ss_rigid     : list string;
  ss_unions    : list eff_constraint;
  ss_fresh     : list string;
}.

Fixpoint upsert_str {A : Type} (k : string) (v : A) (m : list (string * A)) : list (string * A) :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if str_eqb k k' then (k, v) :: rest else (k', v') :: upsert_str k v rest
  end.

Definition add_eff_row (m : list (string * list string)) (k : string) (es : list string)
    : list (string * list string) :=
  let old := match assoc_str k m with Some xs => xs | None => [] end in
  upsert_str k (norm_effs (old ++ es)) m.

Fixpoint nat_to_tag (n : nat) : string :=
  match n with
  | 0 => "0"
  | S n' => String.append "s" (nat_to_tag n')
  end.

Fixpoint make_fresh_effs (idx : nat) (xs : list string) : list string :=
  match xs with
  | [] => []
  | _ :: rest => String.append "$ie" (nat_to_tag idx) :: make_fresh_effs (S idx) rest
  end.

Definition same_ty_head (a b : ir_ty) : bool :=
  match a, b with
  | TUnit, TUnit | TBool, TBool | TInt, TInt | TFloat, TFloat
  | TRune, TRune | TString, TString | TBytes, TBytes | TRange, TRange
  | TFailure, TFailure | TNever, TNever
  | TU8x16, TU8x16 | TI32x4, TI32x4 | TI64x2, TI64x2 | TF64x2, TF64x2 => true
  | TVar x, TVar y | TEvidence x, TEvidence y => str_eqb x y
  | TOption _, TOption _ | TList _, TList _ | TSet _, TSet _
  | TMutList _, TMutList _ | TMutSet _, TMutSet _
  | TAtomic _, TAtomic _ | TMutex _, TMutex _ | TChannel _, TChannel _
  | TTask _, TTask _ | TCell _, TCell _ | TScopedMut _, TScopedMut _
  | TMap _ _, TMap _ _ | TMutMap _ _, TMutMap _ _ | TResult _ _, TResult _ _ => true
  | TTuple xs, TTuple ys => Nat.eqb (length xs) (length ys)
  | TNominal n1 xs, TNominal n2 ys | TScopedView n1 xs, TScopedView n2 ys =>
      andb (str_eqb n1 n2) (Nat.eqb (length xs) (length ys))
  | TFn _ ps1 _ _, TFn _ ps2 _ _ | TScopedFn ps1 _ _, TScopedFn ps2 _ _ =>
      Nat.eqb (length ps1) (length ps2)
  | _, _ => false
  end.

Definition collect_row_constraint (st : solve_state) (output cov : bool)
    (formal actual : list string) : solve_state :=
  let fresh := st.(ss_fresh) in
  let names := filter (fun e => str_mem e formal) fresh in
  match names with
  | [] => st
  | [nm] =>
      if andb output cov then
        mkSolveState st.(ss_types) st.(ss_invariant) st.(ss_effects) st.(ss_rigid)
                     (st.(ss_unions) ++ [mkEffConstraint names [] (Some actual)]) fresh
      else
        let rem := filter (fun e => orb (negb (str_mem e formal)) (str_mem e fresh)) actual in
        let rig :=
          if andb (negb cov) (Nat.eqb (length names) (length formal))
          then st.(ss_rigid) ++ names else st.(ss_rigid) in
        let effs := add_eff_row st.(ss_effects) nm rem in
        let uns :=
          if negb cov
          then st.(ss_unions) ++ [mkEffConstraint names [] (Some actual)]
          else st.(ss_unions) in
        mkSolveState st.(ss_types) st.(ss_invariant) effs rig uns fresh
  | _ =>
      if andb output cov then
        mkSolveState st.(ss_types) st.(ss_invariant) st.(ss_effects) st.(ss_rigid)
                     (st.(ss_unions) ++ [mkEffConstraint names [] (Some actual)]) fresh
      else
        let rem := filter (fun e => orb (negb (str_mem e formal)) (str_mem e fresh)) actual in
        let rig :=
          if andb (negb cov) (andb (Nat.eqb (length names) (length formal))
                                   (Nat.eqb (length rem) 0))
          then st.(ss_rigid) ++ names else st.(ss_rigid) in
        let upper := if cov then None else Some actual in
        mkSolveState st.(ss_types) st.(ss_invariant) st.(ss_effects) rig
                     (st.(ss_unions) ++ [mkEffConstraint names rem upper]) fresh
  end.

Fixpoint collect_constraints (fuel : nat) (st : solve_state) (output cov : bool)
    (formal actual : ir_ty) : solve_state :=
  match fuel with
  | 0 => st
  | S fuel' =>
      match formal with
      | TVar n =>
          if negb (storable_ty actual) then st
          else
            let fixed := str_mem n st.(ss_invariant) in
            let inv := if andb (negb cov) (negb fixed) then n :: st.(ss_invariant) else st.(ss_invariant) in
            let ts :=
              match assoc_str n st.(ss_types) with
              | None => upsert_str n actual st.(ss_types)
              | Some prev =>
                  if andb cov (negb fixed) then
                    match join_ty prev actual with
                    | Some j => upsert_str n j st.(ss_types)
                    | None => st.(ss_types)
                    end
                  else if andb (negb cov) (andb (negb fixed)
                                                (andb (ir_ty_fits prev actual)
                                                      (negb (ir_ty_fits actual prev))))
                  then upsert_str n actual st.(ss_types)
                  else st.(ss_types)
              end in
            mkSolveState ts inv st.(ss_effects) st.(ss_rigid) st.(ss_unions) st.(ss_fresh)
      | _ =>
          match formal, actual with
          | (TFn _ ps x es | TScopedFn ps x es),
            (TFn _ qs y fs | TScopedFn qs y fs) =>
              if Nat.eqb (length ps) (length qs) then
                let st1 := collect_row_constraint st output cov es fs in
                let st2 := fold_left (fun acc '(p, q) => collect_constraints fuel' acc output false p q)
                                     (combine ps qs) st1 in
                collect_constraints fuel' st2 output cov x y
              else st
          | _, _ =>
              if same_ty_head formal actual then
                let vary :=
                  match formal, actual with
                  | TOption _, TOption _ | TResult _ _, TResult _ _ | TTuple _, TTuple _ => cov
                  | _, _ => false
                  end in
                fold_left (fun acc '(p, q) => collect_constraints fuel' acc output vary p q)
                          (combine (ty_children formal) (ty_children actual)) st
              else st
          end
      end
  end.

Fixpoint ty_depth (t : ir_ty) : nat :=
  match t with
  | TOption x | TList x | TSet x | TMutList x | TMutSet x
  | TAtomic x | TMutex x | TChannel x | TTask x
  | TScopedMut x | TCell x => S (ty_depth x)
  | TMap k v | TMutMap k v | TResult k v => S (Nat.max (ty_depth k) (ty_depth v))
  | TTuple xs | TNominal _ xs | TScopedView _ xs =>
      S ((fix go (l : list ir_ty) :=
            match l with [] => 0%nat | x :: r => Nat.max (ty_depth x) (go r) end) xs)
  | TFn _ ps r _ | TScopedFn ps r _ =>
      S (Nat.max (ty_depth r)
                 ((fix go (l : list ir_ty) :=
                     match l with [] => 0%nat | x :: r' => Nat.max (ty_depth x) (go r') end) ps))
  | _ => 1%nat
  end.

Definition constraint_allows (cs : list eff_constraint) (name eff : string) : bool :=
  forallb (fun c =>
             match c.(ec_upper) with
             | Some ub => if str_mem name c.(ec_names) then str_mem eff ub else true
             | None => true
             end) cs.

Definition choose_eff_var (st : solve_state) (names : list string) (e : string) : string :=
  if andb (str_mem e names) (constraint_allows st.(ss_unions) e e) then e
  else
    let score (v : string) :=
      (if str_mem v st.(ss_rigid) then 0 else 2) +
      (if constraint_allows st.(ss_unions) v e then 1 else 0) in
    match names with
    | [] => e
    | hd :: tl =>
        fst (fold_left (fun '(best, bsc) v =>
                          let sc := score v in
                          if (bsc <? sc)%nat then (v, sc) else (best, bsc))
                       tl (hd, score hd))
    end.

Fixpoint expand_eff_env (fuel : nat) (env : list (string * list string))
    : list (string * list string) :=
  match fuel with
  | 0 => env
  | S fuel' =>
      let next :=
        map (fun '(k, es) => (k, norm_effs (es ++ subst_effs env es))) env in
      let changed :=
        existsb (fun '(k, es) =>
                   match assoc_str k env with
                   | Some old => negb (str_set_eqb es old)
                   | None => true
                   end) next in
      if changed then expand_eff_env fuel' next else next
  end.

Definition resolve_eff_bindings (st : solve_state) (orig : list string)
    : list (string * list string) :=
  let env0 :=
    fold_left (fun acc c =>
                 let covered := subst_effs acc c.(ec_names) in
                 fold_left (fun acc2 e =>
                              if str_mem e covered then acc2
                              else add_eff_row acc2 (choose_eff_var st c.(ec_names) e) [e])
                           c.(ec_needed) acc)
              st.(ss_unions) st.(ss_effects) in
  let env1 :=
    fold_left (fun acc v =>
                 match assoc_str v acc with
                 | Some _ => acc
                 | None => upsert_str v [] acc
                 end) st.(ss_fresh) env0 in
  let env2 := expand_eff_env (S (length st.(ss_fresh))) env1 in
  map (fun '(o, fr) =>
         let es := match assoc_str fr env2 with Some xs => xs | None => [] end in
         let fixed := filter (fun e => orb (str_eqb e fr)
                                           (match assoc_str e env2 with None => true | Some _ => false end)) es in
         (o, fixed)) (combine orig st.(ss_fresh)).

Definition inst_signature (f : ir_func) (args : list ir_ty) (output : ir_ty)
    : sum string ir_binding :=
  if negb (Nat.eqb (length f.(fn_params)) (length args)) then
    inl "invalid call arity"
  else
    let orig := func_eff_vars f in
    let fresh := make_fresh_effs 0 orig in
    let rename := map (fun '(o, fr) => (o, [fr])) (combine orig fresh) in
    let fuel := S (fold_right Nat.max 0 (map ty_depth (f.(fn_ret) :: f.(fn_params)))) in
    let st0 := mkSolveState [] [] [] [] [] fresh in
    let st1 :=
      fold_left (fun acc '(p, a) => collect_constraints fuel acc false true (subst_ty_eff [] rename p) a)
                (combine f.(fn_params) args) st0 in
    let st2 := collect_constraints fuel st1 true true (subst_ty_eff [] rename f.(fn_ret)) output in
    let es := resolve_eff_bindings st2 orig in
    let ps := map (subst_ty_eff st2.(ss_types) es) f.(fn_params) in
    let ret' := subst_ty_eff st2.(ss_types) es f.(fn_ret) in
    if andb (ty_list_fits args ps) (ir_ty_fits ret' output)
    then inr (mkIrBinding st2.(ss_types) es)
    else inl "invalid generic instantiation signature".

(* -------------------------------------------------------------------------- *)
(* Evidence-Token Provenance & Witness Coherence                              *)
(* -------------------------------------------------------------------------- *)

Inductive ev_token : Type :=
| EvSite (fn_nm : string) (id : value_id)
| EvParam (owner : string) (idx : nat)
| EvCall (fn_nm : string) (id : value_id)
| EvUnknown.

Definition ev_token_eqb (a b : ev_token) : bool :=
  match a, b with
  | EvSite f1 i1, EvSite f2 i2 | EvCall f1 i1, EvCall f2 i2 =>
      andb (str_eqb f1 f2) (Nat.eqb i1 i2)
  | EvParam o1 i1, EvParam o2 i2 =>
      andb (str_eqb o1 o2) (Nat.eqb i1 i2)
  | EvUnknown, EvUnknown => true
  | _, _ => false
  end.

Definition ev_token_add (t : ev_token) (xs : list ev_token) : list ev_token :=
  if existsb (ev_token_eqb t) xs then xs else t :: xs.

Definition ev_token_union (xs ys : list ev_token) : list ev_token :=
  fold_right ev_token_add ys xs.

Definition ev_token_set_eqb (xs ys : list ev_token) : bool :=
  andb (forallb (fun t => existsb (ev_token_eqb t) ys) xs)
       (forallb (fun t => existsb (ev_token_eqb t) xs) ys).

Definition lookup_site_tokens (id : value_id) (m : list (value_id * list ev_token))
    : list ev_token :=
  match assoc_nat id m with Some xs => xs | None => [] end.

Definition site_key := (string * value_id)%type.

Definition site_key_eqb (a b : site_key) : bool :=
  andb (str_eqb (fst a) (fst b)) (Nat.eqb (snd a) (snd b)).

Fixpoint assoc_site {A : Type} (k : site_key) (xs : list (site_key * A)) : option A :=
  match xs with
  | [] => None
  | (k', v) :: rest => if site_key_eqb k k' then Some v else assoc_site k rest
  end.

Record ev_site_def : Type := mkEvSiteDef {
  esd_owner   : string;
  esd_deps    : list ir_ty;
  esd_origins : list (list ev_token);
}.

Record ev_call_result : Type := mkEvCallResult {
  ecr_callee : string;
  ecr_args   : list (list ev_token);
}.

Record ev_graph_env : Type := mkEvGraphEnv {
  ege_sites   : list (site_key * ev_site_def);
  ege_results : list (site_key * ev_call_result);
  ege_returns : list (string * list ev_token);
}.

Fixpoint ev_expand (fuel : nat) (env : ev_graph_env) (seen : list site_key)
    (ts : list ev_token) : sum string (list ev_token) :=
  match fuel with
  | 0 => inl "evidence provenance expansion fuel exhausted"
  | S fuel' =>
      fold_left
        (fun acc tok =>
           bind_res acc (fun found =>
           match tok with
           | EvUnknown => inl "unknown evidence provenance"
           | EvParam _ _ | EvSite _ _ => inr (ev_token_add tok found)
           | EvCall fn_nm cid =>
               let sk := (fn_nm, cid) in
               if existsb (site_key_eqb sk) seen then
                 inl "cyclic evidence result"
               else
                 match assoc_site sk env.(ege_results) with
                 | None => inl "unknown evidence result"
                 | Some res =>
                     match assoc_str res.(ecr_callee) env.(ege_returns) with
                     | None | Some [] => inl "missing evidence result"
                     | Some ret =>
                         bind_res (ev_expand fuel' env (sk :: seen) ret) (fun vals =>
                         fold_left
                           (fun acc2 v =>
                              bind_res acc2 (fun f2 =>
                              match v with
                              | EvParam _ idx =>
                                  match nth_error res.(ecr_args) idx with
                                  | Some arg_toks =>
                                      match arg_toks with
                                      | [] => inl "missing evidence argument"
                                      | _ =>
                                          bind_res (ev_expand fuel' env (sk :: seen) arg_toks)
                                                   (fun rv => inr (ev_token_union rv f2))
                                      end
                                  | None => inr (ev_token_add v f2)
                                  end
                              | _ => inr (ev_token_add v f2)
                              end))
                           vals (inr found))
                     end
                 end
           end))
        ts (inr [])
  end.

Definition compute_func_tokens (f : ir_func)
    (edge_xfers : list (value_id * value_id))
    (defs : list (value_id * ir_ty))
    : list (value_id * list ev_token) :=
  let entry_seed :=
    match filter (fun b => Nat.eqb b.(b_label) f.(fn_entry)) f.(fn_blocks) with
    | eb :: _ =>
        snd (fold_left
               (fun '(idx, acc) '(v, t) =>
                  let acc' :=
                    match t with
                    | TEvidence _ => (v, [EvParam f.(fn_name) idx]) :: acc
                    | _ => acc
                    end in
                  (S idx, acc'))
               eb.(b_params) (0%nat, []))
    | [] => []
    end in
  let instr_seed :=
    concat
      (map (fun b =>
              concat
                (map (fun i =>
                        match i.(i_op), i.(i_ty) with
                        | OpEvidenceMake _, TEvidence _ =>
                            [(i.(i_dst), [EvSite f.(fn_name) i.(i_dst)])]
                        | OpCallDirect _, TEvidence _ =>
                            [(i.(i_dst), [EvCall f.(fn_name) i.(i_dst)])]
                        | _, TEvidence _ =>
                            [(i.(i_dst), [EvUnknown])]
                        | _, _ => []
                        end) b.(b_code))) f.(fn_blocks)) in
  let seed := entry_seed ++ instr_seed in
  let fix loop fuel (m : list (value_id * list ev_token)) :=
    match fuel with
    | 0 => m
    | S fuel' =>
        let '(m', ch) :=
          fold_left
            (fun '(cur, changed) '(src, dst) =>
               let stoks := lookup_site_tokens src cur in
               match stoks with
               | [] => (cur, changed)
               | _ =>
                   let prev := lookup_site_tokens dst cur in
                   let next := ev_token_union prev stoks in
                   if ev_token_set_eqb prev next then (cur, changed)
                   else ((dst, next) :: filter (fun p => negb (Nat.eqb (fst p) dst)) cur, true)
               end)
            edge_xfers (m, false) in
        if ch then loop fuel' m' else m'
    end in
  loop (S (length defs * 2)) seed.

Definition witness_site_coherent (schemas : list (string * ir_schema)) (fns : list ir_func)
    (env : ev_graph_env) (caller_effs : list string) (iface method : string)
    (req_args : list ir_ty) (req_res : ir_ty) (sk : site_key) : sum string unit :=
  match assoc_site sk env.(ege_sites) with
  | None => inl "unknown evidence site"
  | Some sdef =>
      let target := String.append sdef.(esd_owner) (String.append "." method) in
      let is_show := andb (str_eqb iface "Show") (str_eqb method "show") in
      let is_eq := andb (str_eqb iface "Eq") (str_eqb method "eq") in
      let is_hash := andb (str_eqb iface "Hashable") (str_eqb method "hash") in
      match lookup_func target fns with
      | Some tf =>
          bind_res (inst_signature tf (sdef.(esd_deps) ++ req_args) req_res) (fun bd =>
          let row := subst_effs bd.(bd_effects) (func_declared_row tf) in
          bind_res (if orb is_eq (orb is_hash is_show)
                    then check_cond (Nat.eqb (length row) 0)
                                    "prelude witness method must be pure"
                    else inr tt) (fun _ =>
          check_cond (eff_subb row caller_effs)
                     "caller is missing effect for call.witness"))
      | None =>
          match req_args with
          | [a0] =>
              if andb is_show (ir_ty_fits TString req_res)
              then require_cap schemas fns CapShow a0
              else inl "unknown witness method"
          | [a0; a1] =>
              if andb is_eq (andb (ir_ty_eqb a0 a1) (ir_ty_fits TBool req_res))
              then require_cap schemas fns CapEqOnly a0
              else if andb is_hash (andb (ir_ty_eqb a1 (TScopedView "HashState" []))
                                        (ir_ty_fits TUnit req_res))
              then require_cap schemas fns CapHashOnly a0
              else inl "unknown witness method"
          | _ => inl "unknown witness method"
          end
      end
  end.
