(** FV-4: Computable Rocq SSA IR Validator Specification (Stage v0.9a Complete).

    Pure, total, axiom-free Gallina validator `validate_program : ir_program -> sum string unit`
    integrating:
    - `fv4/ir_validate_caps.v`: symbolic capabilities (`Data ⊂ Sendable`, `Key`,
      `EqOnly`, `HashOnly`, `KeyExec`, `Show`), `eq_keys`, schema-level expanding
      generic recursion checks, and `Ir_tags` path-sensitive tag refinement.
    - `fv4/ir_validate_builtins.v`: complete per-method builtin opcode tables
      and `LRune` Unicode scalar range validation.
    - `fv4/ir_validate_calls.v`: full generic instantiation solver
      (`inst_signature`), cross-function evidence-token provenance expansion
      (`ev_expand`), and witness coherence (`witness_site_coherent`).
    - `CliMode` `main` signature checks, closed-ADT `TSwitchTag` exhaustiveness,
      and forged raw `OpIo "file_lock"` rejection across suspension. *)

From Stdlib Require Import String Ascii Bool List Arith ZArith Lia.
From KeelProofs.fv4 Require Export ir_ast ir_validate_caps ir_validate_builtins ir_validate_calls.
Import ListNotations KeelIrAst.
Open Scope string_scope.
Open Scope list_scope.

(* -------------------------------------------------------------------------- *)
(* SSA Value Environment, Suspension & Effect Classification                  *)
(* -------------------------------------------------------------------------- *)

Fixpoint lookup_block (lbl : nat) (bs : list ir_block) : option ir_block :=
  match bs with
  | [] => None
  | b :: rest => if Nat.eqb lbl b.(b_label) then Some b else lookup_block lbl rest
  end.

Definition func_defs (f : ir_func) : list (value_id * ir_ty) :=
  concat (map (fun b => b.(b_params) ++ map (fun i => (i.(i_dst), i.(i_ty))) b.(b_code)) f.(fn_blocks)).

Definition callback_effects (t : ir_ty) : list string :=
  match t with
  | TFn _ _ _ es | TScopedFn _ _ es => es
  | _ => []
  end.

Definition may_suspend_eff (_eff_params : list string) (e : string) : bool :=
  orb (str_eqb e "Async") (is_eff_var e).

Fixpoint collect_eff_bindings (eparams : list string) (ps args : list ir_ty)
    : list (string * list string) :=
  match ps, args with
  | (TFn _ _ _ pes | TScopedFn _ _ pes) :: pr,
    (TFn _ _ _ aes | TScopedFn _ _ aes) :: ar =>
      let here :=
        concat (map (fun pe => if str_mem pe eparams then [(pe, aes)] else []) pes) in
      here ++ collect_eff_bindings eparams pr ar
  | _ :: pr, _ :: ar => collect_eff_bindings eparams pr ar
  | _, _ => []
  end.

Definition subst_eff_row (binds : list (string * list string)) (effs : list string) : list string :=
  concat
    (map (fun e =>
            let matches := concat (map (fun p => if str_eqb (fst p) e then snd p else []) binds) in
            match matches with
            | [] => [e]
            | _ => matches
            end)
         effs).

Definition call_direct_effs (callee : ir_func) (arg_tys : list ir_ty) : list string :=
  let raw := match callee.(fn_declared) with Some d => d | None => callee.(fn_effects) end in
  let binds := collect_eff_bindings callee.(fn_eff_params) callee.(fn_params) arg_tys in
  subst_eff_row binds raw.

Definition instr_may_suspend (fns : list ir_func) (caller_eparams : list string)
    (defs : list (value_id * ir_ty)) (i : ir_instr) : bool :=
  if intrinsic_may_suspend i.(i_op) then true
  else
    match i.(i_op), i.(i_args) with
    | OpCallDirect name, vs =>
        match lookup_func name fns with
        | Some callee =>
            let arg_tys :=
              map (fun v => match assoc_nat v defs with Some t => t | None => TUnit end) vs in
            let effs :=
              match inst_signature callee arg_tys i.(i_ty) with
              | inr bd => subst_effs bd.(bd_effects) (func_declared_row callee)
              | inl _ => call_direct_effs callee arg_tys
              end in
            existsb (may_suspend_eff caller_eparams) effs
        | None => false
        end
    | OpCallIndirect, cb :: _ | OpDeferPush, cb :: _ =>
        match assoc_nat cb defs with
        | Some ty => existsb (may_suspend_eff caller_eparams) (callback_effects ty)
        | None => false
        end
    | OpCollectionOp op, [_; cb] =>
        if orb (str_eqb op "map") (str_eqb op "for_each") then
          match assoc_nat cb defs with
          | Some ty => existsb (may_suspend_eff caller_eparams) (callback_effects ty)
          | None => false
          end
        else false
    | _, _ => false
    end.

Definition is_scoped_handle_ty (t : ir_ty) : bool :=
  match t with
  | TScopedMut _ | TScopedView _ _ => true
  | _ => false
  end.

Definition is_cell_ty (t : ir_ty) : bool :=
  match t with
  | TCell _ => true
  | _ => false
  end.

Definition func_edge_transfers (f : ir_func) : list (value_id * value_id) :=
  let add_edge (e : ir_edge) :=
    match lookup_block (fst e) f.(fn_blocks) with
    | Some b => combine (snd e) (map fst b.(b_params))
    | None => []
    end in
  concat
    (map (fun b =>
            match b.(b_term) with
            | TGoto e => add_edge e
            | TBranch _ e1 e2 => add_edge e1 ++ add_edge e2
            | TSwitchTag _ cs d => concat (map (fun p => add_edge (snd p)) cs) ++ add_edge d
            | TTailSelf vs => add_edge (f.(fn_entry), vs)
            | TReturn _ | TUnreachable => []
            end)
         f.(fn_blocks)).

Definition func_closure_transfers (f : ir_func) : list (value_id * value_id) :=
  concat
    (map (fun b =>
            concat
              (map (fun i =>
                      match i.(i_op) with
                      | OpClosureMake _ => map (fun src => (src, i.(i_dst))) i.(i_args)
                      | _ => []
                      end)
                   b.(b_code)))
         f.(fn_blocks)).

Fixpoint propagate_nat_set (fuel : nat) (edges : list (value_id * value_id))
    (s : list value_id) : list value_id :=
  match fuel with
  | 0 => s
  | S fuel' =>
      let '(s', changed) :=
        fold_left
          (fun '(cur, ch) '(src, dst) =>
             if andb (nat_mem src cur) (negb (nat_mem dst cur))
             then (dst :: cur, true)
             else (cur, ch))
          edges (s, false) in
      if changed then propagate_nat_set fuel' edges s' else s'
  end.

Definition compute_scoped_origins (f : ir_func) (defs : list (value_id * ir_ty)) : list value_id :=
  let edge_xfers := func_edge_transfers f in
  let clos_xfers := func_closure_transfers f in
  let cell_seed :=
    concat (map (fun '(v, t) => if is_cell_ty t then [v] else []) defs) in
  let cells := propagate_nat_set (S (length defs)) edge_xfers cell_seed in
  let entry_scoped_seed :=
    match lookup_block f.(fn_entry) f.(fn_blocks) with
    | Some eb =>
        concat (map (fun '(v, t) => if orb (is_scoped_ty t) (is_cell_ty t) then [v] else []) eb.(b_params))
    | None => []
    end in
  let handle_seed :=
    concat (map (fun '(v, t) => if is_scoped_handle_ty t then [v] else []) defs) in
  let cap_from_cells :=
    concat (map (fun '(src, dst) => if nat_mem src cells then [dst] else []) clos_xfers) in
  let seed := nat_union entry_scoped_seed (nat_union handle_seed cap_from_cells) in
  propagate_nat_set (S (length defs)) (edge_xfers ++ clos_xfers) seed.

Definition compute_evidence_origins (f : ir_func) : list value_id :=
  let entry_seed :=
    match lookup_block f.(fn_entry) f.(fn_blocks) with
    | Some eb =>
        concat (map (fun '(v, t) => match t with TEvidence _ => [v] | _ => [] end) eb.(b_params))
    | None => []
    end in
  let instr_seed :=
    concat
      (map (fun b =>
              concat
                (map (fun i =>
                        match i.(i_op), i.(i_ty) with
                        | OpEvidenceMake _, TEvidence _ => [i.(i_dst)]
                        | OpCallDirect _, TEvidence _ => [i.(i_dst)]
                        | _, _ => []
                        end)
                     b.(b_code)))
           f.(fn_blocks)) in
  let seed := nat_union entry_seed instr_seed in
  propagate_nat_set (S (length (func_defs f))) (func_edge_transfers f) seed.

Definition compute_tag_predicates (f : ir_func) : list (value_id * (value_id * string)) :=
  concat
    (map (fun b =>
            concat
              (map (fun i =>
                      match i.(i_op), i.(i_args) with
                      | OpTagIs tag, [scrut] => [(i.(i_dst), (scrut, tag))]
                      | _, _ => []
                      end) b.(b_code))) f.(fn_blocks)).

(* Identify `file_unlock` closure targets & lock-token payload derivations so
   legitimate `io.with_file_lock` guards pass while forged raw `OpIo "file_lock"`
   crossing a suspension point unguarded is rejected. *)
Definition func_invokes_file_unlock (f : ir_func) : bool :=
  match lookup_block f.(fn_entry) f.(fn_blocks) with
  | Some eb =>
      match eb.(b_params) with
      | [(p0, TInt)] =>
          existsb (fun b =>
                     existsb (fun i =>
                                match i.(i_op), i.(i_args) with
                                | OpIo op, [a0] => andb (str_eqb op "file_unlock") (Nat.eqb a0 p0)
                                | _, _ => false
                                end) b.(b_code)) f.(fn_blocks)
      | _ => false
      end
  | None => false
  end.

Definition compute_unlock_guards (fns : list ir_func) (f : ir_func)
    : list (value_id * value_id) :=
  let payload_src :=
    concat
      (map (fun b =>
              concat
                (map (fun i =>
                        match i.(i_op), i.(i_args) with
                        | OpPayload 0, [lock_id] => [(i.(i_dst), lock_id)]
                        | _, _ => []
                        end) b.(b_code))) f.(fn_blocks)) in
  concat
    (map (fun b =>
            concat
              (map (fun i =>
                      match i.(i_op), i.(i_args) with
                      | OpClosureMake target, [tok] =>
                          match lookup_func target fns with
                          | Some tf =>
                              if func_invokes_file_unlock tf then
                                match assoc_nat tok payload_src with
                                | Some lock_id => [(i.(i_dst), lock_id)]
                                | None => [(i.(i_dst), tok)]
                                end
                              else []
                          | None => []
                          end
                      | _, _ => []
                      end) b.(b_code))) f.(fn_blocks)).

Definition mark_scoped_stale (defs : list (value_id * ir_ty)) (scoped_ids : list value_id)
    (defined stale : list value_id) : list value_id :=
  fold_right
    (fun v acc =>
       let ty_scoped :=
         match assoc_nat v defs with
         | Some t => is_scoped_ty t
         | None => false
         end in
       if orb ty_scoped (nat_mem v scoped_ids) then nat_add v acc else acc)
    stale defined.

(* Guard stack (defer cleanups & recover handlers) *)
Inductive ir_guard : Type :=
| GCleanup (scoped_cap : bool)
| GHandler (lbl : nat).

Definition guard_is_scoped_cleanup (g : ir_guard) : bool :=
  match g with
  | GCleanup true => true
  | _ => false
  end.

Definition guard_eqb (a b : ir_guard) : bool :=
  match a, b with
  | GCleanup x, GCleanup y => Bool.eqb x y
  | GHandler x, GHandler y => Nat.eqb x y
  | _, _ => false
  end.

Fixpoint guards_eqb (xs ys : list ir_guard) : bool :=
  match xs, ys with
  | [], [] => true
  | a :: r1, b :: r2 => andb (guard_eqb a b) (guards_eqb r1 r2)
  | _, _ => false
  end.

Fixpoint merge_guards (xs ys : list ir_guard) : option (list ir_guard) :=
  match xs, ys with
  | [], [] => Some []
  | GCleanup a :: r1, GCleanup b :: r2 =>
      match merge_guards r1 r2 with
      | Some r => Some (GCleanup (orb a b) :: r)
      | None => None
      end
  | GHandler a :: r1, GHandler b :: r2 =>
      if Nat.eqb a b then
        match merge_guards r1 r2 with
        | Some r => Some (GHandler a :: r)
        | None => None
        end
      else None
  | _, _ => None
  end.

(* -------------------------------------------------------------------------- *)
(* Forward Must-Def, May-Stale, Guard-Stack, Tag-Fact & Raw-Lock Fixed-Point  *)
(* -------------------------------------------------------------------------- *)

Record block_in : Type := mkBlockIn {
  bi_def    : list value_id;
  bi_stale  : list value_id;
  bi_guards : list ir_guard;
  bi_tags   : tag_facts;
  bi_locks  : list value_id;
}.

Definition incoming_map := list (nat * block_in).

Fixpoint upsert_incoming (lbl : nat) (bi : block_in) (m : incoming_map) : incoming_map :=
  match m with
  | [] => [(lbl, bi)]
  | (k, v) :: rest =>
      if Nat.eqb k lbl then (k, bi) :: rest else (k, v) :: upsert_incoming lbl bi rest
  end.

Definition arrive_edge (f : ir_func) (lbl : nat) (def_out stale_out : list value_id)
    (guards_out : list ir_guard) (tags_out : tag_facts) (locks_out : list value_id)
    (inc : incoming_map) : incoming_map * bool :=
  match lookup_block lbl f.(fn_blocks) with
  | None => (inc, false)
  | Some b =>
      let def_b := fold_right (fun p acc => nat_add (fst p) acc) def_out b.(b_params) in
      let stale_b := fold_right (fun p acc => nat_remove (fst p) acc) stale_out b.(b_params) in
      match assoc_nat lbl inc with
      | None =>
          let bi := mkBlockIn def_b (nat_inter def_b stale_b) guards_out tags_out
                              (nat_inter def_b locks_out) in
          (upsert_incoming lbl bi inc, true)
      | Some prev =>
          let common := nat_inter def_b prev.(bi_def) in
          let merged_stale := nat_inter common (nat_union prev.(bi_stale) stale_b) in
          let merged_guards :=
            match merge_guards prev.(bi_guards) guards_out with
            | Some gs => gs
            | None => prev.(bi_guards)
            end in
          let merged_tags := tag_merge prev.(bi_tags) tags_out in
          let merged_locks := nat_inter common (nat_union prev.(bi_locks) locks_out) in
          let changed :=
            orb (orb (negb (nat_set_eqb common prev.(bi_def)))
                     (negb (nat_set_eqb merged_stale prev.(bi_stale))))
                (orb (negb (guards_eqb merged_guards prev.(bi_guards)))
                     (orb (negb (tag_facts_eqb merged_tags prev.(bi_tags)))
                          (negb (nat_set_eqb merged_locks prev.(bi_locks))))) in
          if changed then
            (upsert_incoming lbl (mkBlockIn common merged_stale merged_guards merged_tags merged_locks) inc, true)
          else (inc, false)
      end
  end.

Definition step_guards (scoped_ids : list value_id) (guards : list ir_guard)
    (i : ir_instr) : list ir_guard :=
  match i.(i_op), i.(i_args) with
  | OpDeferPush, [cb_id] => GCleanup (nat_mem cb_id scoped_ids) :: guards
  | OpDeferRun, [] => match guards with GCleanup _ :: rest => rest | _ => guards end
  | OpRecoverEnter hlbl, [] => GHandler hlbl :: guards
  | OpRecoverExit, [] => match guards with GHandler _ :: rest => rest | _ => guards end
  | _, _ => guards
  end.

Definition step_tags (facts : tag_facts) (i : ir_instr) : tag_facts :=
  match i.(i_op) with
  | OpVariant _ tag => tag_assign facts i.(i_dst) (Some [tag])
  | _ => tag_assign facts i.(i_dst) None
  end.

Definition step_locks (unlock_map : list (value_id * value_id))
    (locks : list value_id) (i : ir_instr) : list value_id :=
  match i.(i_op), i.(i_args) with
  | OpIo op, _ => if str_eqb op "file_lock" then nat_add i.(i_dst) locks else locks
  | OpDeferPush, [cb_id] =>
      match assoc_nat cb_id unlock_map with
      | Some lock_id => nat_remove lock_id locks
      | None => locks
      end
  | _, _ => locks
  end.

(* -------------------------------------------------------------------------- *)
(* Wave 6.5 Auto-Transient Local Unaliased MutList & Dense SSA Slot Bounds    *)
(* -------------------------------------------------------------------------- *)

Definition ssa_p256 : nat := (16 * 16)%nat.
Definition ssa_p4096 : nat := (16 * ssa_p256)%nat.
Definition max_ssa_slot_count : nat := (ssa_p256 * ssa_p4096)%nat. (* 1,048,576 *)
Definition max_block_label : nat := (1000 * (1000 * 1000))%nat. (* 1,000,000,000 *)

Definition ssa_dense_limit (num_defs : nat) : nat :=
  let cand := (num_defs * 16 + ssa_p4096)%nat in
  if Nat.leb cand max_ssa_slot_count then cand else max_ssa_slot_count.

Definition has_tail_self (f : ir_func) : bool :=
  existsb (fun b => match b.(b_term) with TTailSelf _ => true | _ => false end) f.(fn_blocks).

Definition local_mutlist_arg_ok (id : value_id) (ins : ir_instr) (idx : nat) (a : value_id) : bool :=
  if Nat.eqb a id then
    andb (Nat.eqb idx 0)
      (match ins.(i_op) with
       | OpCollectionOp op =>
           if str_eqb op "push" then Nat.eqb (length ins.(i_args)) 2
           else if str_eqb op "len" then Nat.eqb (length ins.(i_args)) 1
           else if str_eqb op "get" then Nat.eqb (length ins.(i_args)) 2
           else false
       | OpFieldGet fld =>
           andb (str_eqb fld "len") (Nat.eqb (length ins.(i_args)) 1)
       | OpIndex => Nat.eqb (length ins.(i_args)) 2
       | _ => false
       end)
  else true.

Fixpoint local_mutlist_args_ok_from (id : value_id) (ins : ir_instr)
    (idx : nat) (xs : list value_id) : bool :=
  match xs with
  | [] => true
  | a :: rest =>
      andb (local_mutlist_arg_ok id ins idx a)
           (local_mutlist_args_ok_from id ins (S idx) rest)
  end.

Definition local_mutlist_use_ok (id : value_id) (ins : ir_instr) : bool :=
  local_mutlist_args_ok_from id ins 0 ins.(i_args).

Definition local_mutlist_def_ok (id : value_id) (ins : ir_instr) : bool :=
  if Nat.eqb ins.(i_dst) id then
    match ins.(i_op), ins.(i_ty) with
    | OpCollectionNew, TMutList _ => true
    | _, _ => false
    end
  else true.

Definition count_instr_defs (id : value_id) (f : ir_func) : nat :=
  fold_right
    (fun b acc =>
       acc + length (filter (fun ins => Nat.eqb ins.(i_dst) id) b.(b_code)))
    0%nat f.(fn_blocks).

(* Exact mirror of `compiler/ir/ir_validate_cfg.keel:is_local_unaliased_mutlist` *)
Definition is_local_unaliased_mutlist (f : ir_func) (id : value_id) : bool :=
  andb (forallb (fun b => negb (existsb (fun p => Nat.eqb (fst p) id) b.(b_params))) f.(fn_blocks))
    (andb (forallb (fun b => forallb (fun ins => andb (local_mutlist_def_ok id ins)
                                                      (local_mutlist_use_ok id ins)) b.(b_code)) f.(fn_blocks))
      (andb (forallb (fun b => negb (nat_mem id (term_slots b.(b_term)))) f.(fn_blocks))
            (Nat.eqb (count_instr_defs id f) 1))).

Definition skip_local_mut_effect (f : ir_func) (i : ir_instr) (arg_tys : list ir_ty) : bool :=
  match i.(i_op), i.(i_args), arg_tys with
  | OpCollectionOp op, [recv_id; _], [TMutList _; _] =>
      andb (str_eqb op "push")
           (andb (negb (str_mem "Mut" f.(fn_effects)))
                 (is_local_unaliased_mutlist f recv_id))
  | _, _, _ => false
  end.

Definition effective_intrinsic_effects (f : ir_func) (i : ir_instr) (arg_tys : list ir_ty)
    : list string :=
  if skip_local_mut_effect f i arg_tys then []
  else intrinsic_op_effects i.(i_op) arg_tys.

Definition build_ev_graph_env (p : ir_program) : ev_graph_env :=
  fold_left
    (fun env f =>
       let defs := func_defs f in
       let xfers := func_edge_transfers f in
       let toks := compute_func_tokens f xfers defs in
       fold_left
         (fun env_b b =>
            let env_i :=
              fold_left
                (fun cur i =>
                   let sk := (f.(fn_name), i.(i_dst)) in
                   match i.(i_op) with
                   | OpEvidenceMake owner =>
                       let deps := map (fun id => match assoc_nat id defs with Some t => t | None => TUnit end) i.(i_args) in
                       let origins := map (fun id => lookup_site_tokens id toks) i.(i_args) in
                       mkEvGraphEnv ((sk, mkEvSiteDef owner deps origins) :: cur.(ege_sites))
                                    cur.(ege_results) cur.(ege_returns)
                   | OpCallDirect callee =>
                       if is_evidence_ty i.(i_ty) then
                         let srcs := map (fun id => lookup_site_tokens id toks) i.(i_args) in
                         mkEvGraphEnv cur.(ege_sites)
                                      ((sk, mkEvCallResult callee srcs) :: cur.(ege_results))
                                      cur.(ege_returns)
                       else cur
                   | _ => cur
                   end) b.(b_code) env_b in
            match b.(b_term) with
            | TReturn rv =>
                match assoc_nat rv defs with
                | Some (TEvidence _) =>
                    let prev := match assoc_str f.(fn_name) env_i.(ege_returns) with Some xs => xs | None => [] end in
                    let next := ev_token_union prev (lookup_site_tokens rv toks) in
                    mkEvGraphEnv env_i.(ege_sites) env_i.(ege_results)
                                 (upsert_str f.(fn_name) next env_i.(ege_returns))
                | _ => env_i
                end
            | _ => env_i
            end) f.(fn_blocks) env) p.(p_functions) (mkEvGraphEnv [] [] []).

Definition witness_site_may_suspend (fns : list ir_func) (env : ev_graph_env)
    (method : string) (req_args : list ir_ty) (req_res : ir_ty) (sk : site_key) : bool :=
  match assoc_site sk env.(ege_sites) with
  | None => false
  | Some sdef =>
      let target := String.append sdef.(esd_owner) (String.append "." method) in
      match lookup_func target fns with
      | None => false
      | Some tf =>
          match inst_signature tf (sdef.(esd_deps) ++ req_args) req_res with
          | inr bd =>
              existsb (may_suspend_eff []) (subst_effs bd.(bd_effects) (func_declared_row tf))
          | inl _ => false
          end
      end
  end.

Definition compute_witness_suspends (p : ir_program) : list site_key :=
  let env := build_ev_graph_env p in
  let fuel := S (4 * (length env.(ege_sites) + length env.(ege_results) + length p.(p_functions))) in
  concat
    (map (fun f =>
            let defs := func_defs f in
            let toks := compute_func_tokens f (func_edge_transfers f) defs in
            concat
              (map (fun b =>
                      concat
                        (map (fun i =>
                                match i.(i_op), i.(i_args) with
                                | OpCallWitness meth, ev_id :: rest =>
                                    match ev_expand fuel env [] (lookup_site_tokens ev_id toks) with
                                    | inr resolved =>
                                        let arg_tys :=
                                          map (fun id => match assoc_nat id defs with Some t => t | None => TUnit end) rest in
                                        let susp :=
                                          existsb
                                            (fun tok =>
                                               match tok with
                                               | EvSite sfn sid =>
                                                   witness_site_may_suspend p.(p_functions) env meth arg_tys i.(i_ty) (sfn, sid)
                                               | _ => false
                                               end) resolved in
                                        if susp then [(f.(fn_name), i.(i_dst))] else []
                                    | inl _ => []
                                    end
                                | _, _ => []
                                end) b.(b_code))) f.(fn_blocks))) p.(p_functions)).

Definition instr_may_suspend_with (susp_sites : list site_key) (fn_nm : string)
    (fns : list ir_func) (caller_eparams : list string)
    (defs : list (value_id * ir_ty)) (i : ir_instr) : bool :=
  if instr_may_suspend fns caller_eparams defs i then true
  else
    match i.(i_op) with
    | OpCallWitness _ => existsb (site_key_eqb (fn_nm, i.(i_dst))) susp_sites
    | _ => false
    end.

Definition step_instr_state_with (susp_sites : list site_key) (fn_nm : string)
    (fns : list ir_func) (caller_eparams : list string)
    (defs : list (value_id * ir_ty)) (scoped_ids : list value_id)
    (st : list value_id * list value_id * list ir_guard) (i : ir_instr)
    : list value_id * list value_id * list ir_guard :=
  let '(d, stale, guards) := st in
  let guards1 := step_guards scoped_ids guards i in
  let stale1 :=
    if instr_may_suspend_with susp_sites fn_nm fns caller_eparams defs i
    then mark_scoped_stale defs scoped_ids d stale
    else stale in
  let stale2 := nat_remove i.(i_dst) stale1 in
  let d1 := nat_add i.(i_dst) d in
  (d1, stale2, guards1).

Definition step_instr_full_with (susp_sites : list site_key) (fn_nm : string)
    (fns : list ir_func) (caller_eparams : list string)
    (defs : list (value_id * ir_ty)) (scoped_ids : list value_id)
    (unlock_map : list (value_id * value_id))
    (st : list value_id * list value_id * list ir_guard * tag_facts * list value_id)
    (i : ir_instr)
    : list value_id * list value_id * list ir_guard * tag_facts * list value_id :=
  let '(d, stale, guards, facts, locks) := st in
  let '(d1, stale1, guards1) :=
    step_instr_state_with susp_sites fn_nm fns caller_eparams defs scoped_ids (d, stale, guards) i in
  (d1, stale1, guards1, step_tags facts i, step_locks unlock_map locks i).

Fixpoint arrive_handlers_on_suspend (f : ir_func) (d st : list value_id)
    (gs : list ir_guard) (tgs : tag_facts) (lks : list value_id)
    (inc : incoming_map) (ch : bool) : incoming_map * bool :=
  match gs with
  | [] => (inc, ch)
  | GHandler hlbl :: rest =>
      let '(inc1, ch1) := arrive_edge f hlbl d st rest tgs lks inc in
      arrive_handlers_on_suspend f d st rest tgs lks inc1 (orb ch ch1)
  | GCleanup _ :: rest =>
      arrive_handlers_on_suspend f d st rest tgs lks inc ch
  end.

Definition step_instr_state (fns : list ir_func) (caller_eparams : list string)
    (defs : list (value_id * ir_ty)) (scoped_ids : list value_id)
    (st : list value_id * list value_id * list ir_guard) (i : ir_instr)
    : list value_id * list value_id * list ir_guard :=
  step_instr_state_with [] "" fns caller_eparams defs scoped_ids st i.

Definition step_instr_full (fns : list ir_func) (caller_eparams : list string)
    (defs : list (value_id * ir_ty)) (scoped_ids : list value_id)
    (unlock_map : list (value_id * value_id))
    (st : list value_id * list value_id * list ir_guard * tag_facts * list value_id)
    (i : ir_instr)
    : list value_id * list value_id * list ir_guard * tag_facts * list value_id :=
  step_instr_full_with [] "" fns caller_eparams defs scoped_ids unlock_map st i.

Definition edge_tags_for (f : ir_func) (lbl : nat) (args : list value_id)
    (facts : tag_facts) : tag_facts :=
  match lookup_block lbl f.(fn_blocks) with
  | Some dest => tag_edge facts dest.(b_params) args
  | None => facts
  end.

Definition step_block_flow (schemas : list (string * ir_schema)) (fns : list ir_func)
    (susp_sites : list site_key)
    (f : ir_func) (defs : list (value_id * ir_ty)) (scoped_ids : list value_id)
    (preds : list (value_id * (value_id * string)))
    (unlock_map : list (value_id * value_id))
    (b : ir_block) (inc : incoming_map) : incoming_map * bool :=
  match assoc_nat b.(b_label) inc with
  | None => (inc, false)
  | Some bi =>
      let '(def_end, stale_end, guards_end, tags_end, locks_end, inc_rec, ch_rec) :=
        fold_left
          (fun '(d, st, gs, tgs, lks, inc_cur, ch_cur) i =>
             let tgs_next := step_tags tgs i in
             let '(inc1, ch1) :=
               match i.(i_op) with
               | OpRecoverEnter hlbl =>
                   let '(inc2, ch2) := arrive_edge f hlbl d st gs tgs_next lks inc_cur in
                   (inc2, orb ch_cur ch2)
               | _ => (inc_cur, ch_cur)
               end in
             let gs_next := step_guards scoped_ids gs i in
             let susp := instr_may_suspend_with susp_sites f.(fn_name) fns f.(fn_eff_params) defs i in
             let '(inc2, ch2) :=
               if susp then
                 let st_susp := mark_scoped_stale defs scoped_ids d st in
                 arrive_handlers_on_suspend f d st_susp gs_next tgs_next lks inc1 ch1
               else (inc1, ch1) in
             let '(d1, st1, gs1, tgs1, lks1) :=
               step_instr_full_with susp_sites f.(fn_name) fns f.(fn_eff_params) defs scoped_ids unlock_map
                                    (d, st, gs, tgs, lks) i in
             (d1, st1, gs1, tgs1, lks1, inc2, ch2))
          b.(b_code) (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks), inc, false) in
      let push_edge (acc : incoming_map * bool) (e : ir_edge) (tgs : tag_facts) (lks : list value_id) :=
        let '(m, ch) := acc in
        let '(m', ch') := arrive_edge f (fst e) def_end stale_end guards_end
                                      (edge_tags_for f (fst e) (snd e) tgs) lks m in
        (m', orb ch ch') in
      match b.(b_term) with
      | TGoto e => push_edge (inc_rec, ch_rec) e tags_end locks_end
      | TBranch cond e1 e2 =>
          match assoc_nat cond preds with
          | Some (scrut, tag) =>
              match assoc_nat scrut defs with
              | Some sty =>
                  match tag_cases schemas sty with
                  | Some all =>
                      let t_yes := tag_restrict tags_end scrut [tag] in
                      let t_no := tag_restrict tags_end scrut (tag_except all [tag]) in
                      let l_no :=
                        if str_eqb tag "Ok" then nat_remove scrut locks_end else locks_end in
                      let r1 := push_edge (inc_rec, ch_rec) e1 t_yes locks_end in
                      push_edge r1 e2 t_no l_no
                  | None =>
                      push_edge (push_edge (inc_rec, ch_rec) e1 tags_end locks_end) e2 tags_end locks_end
                  end
              | None =>
                  push_edge (push_edge (inc_rec, ch_rec) e1 tags_end locks_end) e2 tags_end locks_end
              end
          | None =>
              push_edge (push_edge (inc_rec, ch_rec) e1 tags_end locks_end) e2 tags_end locks_end
          end
      | TSwitchTag scrut cs d =>
          match assoc_nat scrut defs with
          | Some sty =>
              match tag_cases schemas sty with
              | Some all =>
                  let r1 :=
                    fold_left (fun acc '(tag, e) =>
                                 push_edge acc e (tag_restrict tags_end scrut [tag]) locks_end)
                              cs (inc_rec, ch_rec) in
                  push_edge r1 d (tag_restrict tags_end scrut (tag_except all (map fst cs))) locks_end
              | None =>
                  let r1 := fold_left (fun acc '(_, e) => push_edge acc e tags_end locks_end)
                                      cs (inc_rec, ch_rec) in
                  push_edge r1 d tags_end locks_end
              end
          | None =>
              let r1 := fold_left (fun acc '(_, e) => push_edge acc e tags_end locks_end)
                                  cs (inc_rec, ch_rec) in
              push_edge r1 d tags_end locks_end
          end
      | TReturn _ | TTailSelf _ | TUnreachable => (inc_rec, ch_rec)
      end
  end.

Fixpoint compute_flow_loop (fuel : nat) (schemas : list (string * ir_schema)) (fns : list ir_func)
    (susp_sites : list site_key)
    (f : ir_func) (defs : list (value_id * ir_ty)) (scoped_ids : list value_id)
    (preds : list (value_id * (value_id * string)))
    (unlock_map : list (value_id * value_id))
    (inc : incoming_map) : incoming_map :=
  match fuel with
  | 0 => inc
  | S fuel' =>
      let '(inc', changed) :=
        fold_left
          (fun '(m, ch) b =>
             let '(m1, ch1) := step_block_flow schemas fns susp_sites f defs scoped_ids preds unlock_map b m in
             (m1, orb ch ch1))
          f.(fn_blocks) (inc, false) in
      if changed then compute_flow_loop fuel' schemas fns susp_sites f defs scoped_ids preds unlock_map inc' else inc'
  end.

Definition compute_incoming_full (schemas : list (string * ir_schema)) (fns : list ir_func)
    (susp_sites : list site_key)
    (f : ir_func) (defs : list (value_id * ir_ty)) (scoped_ids : list value_id) : incoming_map :=
  let preds := compute_tag_predicates f in
  let unlock_map := compute_unlock_guards fns f in
  let '(inc0, _) := arrive_edge f f.(fn_entry) [] [] [] [] [] [] in
  let fuel := S (length f.(fn_blocks) * (S (length defs + length preds))) in
  compute_flow_loop fuel schemas fns susp_sites f defs scoped_ids preds unlock_map inc0.

Definition compute_incoming (p : ir_program) (f : ir_func)
    (defs : list (value_id * ir_ty)) (scoped_ids : list value_id) : incoming_map :=
  compute_incoming_full p.(p_schemas) p.(p_functions) (compute_witness_suspends p) f defs scoped_ids.

Definition block_state_before (p : ir_program) (f : ir_func) (b : ir_block) (idx : nat)
    : list value_id * list value_id * list ir_guard :=
  let defs := func_defs f in
  let scoped_ids := compute_scoped_origins f defs in
  let susp_sites := compute_witness_suspends p in
  let inc := compute_incoming_full p.(p_schemas) p.(p_functions) susp_sites f defs scoped_ids in
  match assoc_nat b.(b_label) inc with
  | None => ([], [], [])
  | Some bi =>
      fold_left (step_instr_state_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs scoped_ids)
                (firstn idx b.(b_code))
                (bi.(bi_def), bi.(bi_stale), bi.(bi_guards))
  end.

Definition block_full_state_before (p : ir_program) (f : ir_func) (b : ir_block) (idx : nat)
    : list value_id * list value_id * list ir_guard * tag_facts * list value_id :=
  let defs := func_defs f in
  let scoped_ids := compute_scoped_origins f defs in
  let unlock_map := compute_unlock_guards p.(p_functions) f in
  let susp_sites := compute_witness_suspends p in
  let inc := compute_incoming_full p.(p_schemas) p.(p_functions) susp_sites f defs scoped_ids in
  match assoc_nat b.(b_label) inc with
  | None => ([], [], [], [], [])
  | Some bi =>
      fold_left (step_instr_full_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map)
                (firstn idx b.(b_code))
                (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks))
  end.

(* -------------------------------------------------------------------------- *)
(* Operand, Edge, Opcode, Effect, Evidence & Write-Barrier Checking           *)
(* -------------------------------------------------------------------------- *)

Definition check_operand (defs : list (value_id * ir_ty))
    (defined stale : list value_id) (v : value_id) : sum string ir_ty :=
  bind_res (check_cond (nat_mem v defined) "undefined or non-dominating SSA value") (fun _ =>
  bind_res (check_cond (negb (nat_mem v stale)) "scoped value used after suspension") (fun _ =>
  match assoc_nat v defs with
  | Some ty => inr ty
  | None => inl "missing SSA definition type"
  end)).

Fixpoint check_operands (defs : list (value_id * ir_ty))
    (defined stale : list value_id) (vs : list value_id) : sum string (list ir_ty) :=
  match vs with
  | [] => inr []
  | v :: rest =>
      bind_res (check_operand defs defined stale v) (fun t =>
      bind_res (check_operands defs defined stale rest) (fun ts =>
      inr (t :: ts)))
  end.

Definition check_edge (f : ir_func) (defs : list (value_id * ir_ty))
    (defined stale : list value_id) (e : ir_edge) : sum string unit :=
  let '(lbl, args) := e in
  match lookup_block lbl f.(fn_blocks) with
  | None => inl "unknown edge target block"
  | Some b =>
      bind_res (check_operands defs defined stale args) (fun arg_tys =>
      check_cond (ty_list_fits arg_tys (map snd b.(b_params)))
                 "block edge argument arity or type mismatch")
  end.

Definition non_poly_effs (eff_params effs : list string) : list string :=
  filter (fun e => negb (str_mem e eff_params)) effs.

Definition check_unary_ty (op : string) (arg res : ir_ty) : bool :=
  if str_eqb op "-" then
    orb (andb (ir_ty_eqb arg TInt) (ir_ty_eqb res TInt))
        (andb (ir_ty_eqb arg TFloat) (ir_ty_eqb res TFloat))
  else if str_eqb op "~" then
    andb (ir_ty_eqb arg TInt) (ir_ty_eqb res TInt)
  else if str_eqb op "!" then
    andb (ir_ty_eqb arg TBool) (ir_ty_eqb res TBool)
  else false.

Definition check_binary_ty (schemas : list (string * ir_schema)) (fns : list ir_func)
    (op : string) (a b res : ir_ty) : sum string unit :=
  if orb (str_eqb op "==") (str_eqb op "!=") then
    bind_res (check_cond (andb (orb (ir_ty_fits a b) (ir_ty_fits b a)) (ir_ty_eqb res TBool))
                         "equality operand or result mismatch") (fun _ =>
    bind_res (require_cap schemas fns CapData a) (fun _ =>
    eq_keys_ok schemas fns a))
  else if orb (str_eqb op "&&") (str_eqb op "||") then
    check_cond (andb (andb (ir_ty_eqb a TBool) (ir_ty_eqb b TBool)) (ir_ty_eqb res TBool))
               "boolean binary operand or result mismatch"
  else if orb (str_eqb op "+") (orb (str_eqb op "-") (orb (str_eqb op "*") (str_eqb op "/"))) then
    check_cond
      (orb (andb (andb (ir_ty_eqb a TInt) (ir_ty_eqb b TInt)) (ir_ty_eqb res TInt))
           (andb (andb (ir_ty_eqb a TFloat) (ir_ty_eqb b TFloat)) (ir_ty_eqb res TFloat)))
      "arithmetic binary operand or result mismatch"
  else if orb (str_eqb op "%") (orb (str_eqb op "|") (orb (str_eqb op "&")
          (orb (str_eqb op "^") (orb (str_eqb op "<<") (orb (str_eqb op ">>") (str_eqb op ">>>")))))) then
    check_cond (andb (andb (ir_ty_eqb a TInt) (ir_ty_eqb b TInt)) (ir_ty_eqb res TInt))
               "bitwise binary operand or result mismatch"
  else if orb (str_eqb op "..") (str_eqb op "..<") then
    check_cond (andb (andb (ir_ty_eqb a TInt) (ir_ty_eqb b TInt)) (ir_ty_eqb res TRange))
               "range binary operand or result mismatch"
  else if orb (str_eqb op "<") (orb (str_eqb op "<=") (orb (str_eqb op ">") (str_eqb op ">="))) then
    check_cond
      (andb (ir_ty_eqb res TBool)
        (orb (andb (ir_ty_eqb a TInt) (ir_ty_eqb b TInt))
          (orb (andb (ir_ty_eqb a TFloat) (ir_ty_eqb b TFloat))
            (orb (andb (ir_ty_eqb a TRune) (ir_ty_eqb b TRune))
                 (andb (ir_ty_eqb a TString) (ir_ty_eqb b TString))))))
      "ordering binary operand or result mismatch"
  else inl "unknown binary operator".

Definition has_len_field_ty (t : ir_ty) : bool :=
  match t with
  | TBytes | TList _ | TSet _ | TMap _ _
  | TMutList _ | TMutSet _ | TMutMap _ _
  | TScopedMut TBytes | TScopedMut (TList _)
  | TScopedMut (TSet _) | TScopedMut (TMap _ _) => true
  | TScopedView name [] => str_eqb name "ByteSlice"
  | _ => false
  end.

Fixpoint check_copy_fields (fs : list ir_field) (ks : list string) (vs : list ir_ty)
    : sum string unit :=
  match ks, vs with
  | [], [] => inr tt
  | k :: kr, v :: vr =>
      match find_field k fs with
      | Some fld =>
          bind_res (check_cond (ir_ty_fits v fld.(fld_ty)) "invalid copy field type") (fun _ =>
          check_copy_fields fs kr vr)
      | None => inl "unknown copy field"
      end
  | _, _ => inl "copy arg count mismatch"
  end.

Definition check_builtin_result (r : sum string ir_ty) (target : ir_ty) : sum string unit :=
  bind_res r (fun actual => check_cond (ir_ty_fits actual target) "builtin result type mismatch").

Definition check_instr_effects_and_typing (p : ir_program) (f : ir_func)
    (ev_origins : list value_id) (facts : tag_facts) (i : ir_instr) (arg_tys : list ir_ty)
    : sum string unit :=
  (* 1. INV-019: Intrinsic opcode effects must be allowed by function effects
        (with Wave 6.5 auto-transient exemption for local unaliased TMutList push) *)
  bind_res (check_cond (eff_subb (effective_intrinsic_effects f i arg_tys) f.(fn_effects))
                       "INV-019: instruction effect exceeds function effect row") (fun _ =>
  (* 2. FV-3a bridge: every mutable heap store lowers to a write-barriered helper *)
  bind_res (check_cond (implb (is_mut_store_op i.(i_op))
                              (runtime_helper_has_write_barrier i.(i_op)))
                       "FV-3a: unbarriered mutable heap store") (fun _ =>
  (* 3. Full opcode typing, capability, tag-refinement & instantiation checks *)
  match i.(i_op) with
  | OpLiteral LUnit =>
      check_cond (andb (Nat.eqb (length arg_tys) 0) (ir_ty_eqb i.(i_ty) TUnit)) "bad LUnit"
  | OpLiteral (LBool _) =>
      check_cond (andb (Nat.eqb (length arg_tys) 0) (ir_ty_eqb i.(i_ty) TBool)) "bad LBool"
  | OpLiteral (LInt _) =>
      check_cond (andb (Nat.eqb (length arg_tys) 0) (ir_ty_eqb i.(i_ty) TInt)) "bad LInt"
  | OpLiteral (LFloat _) =>
      check_cond (andb (Nat.eqb (length arg_tys) 0) (ir_ty_eqb i.(i_ty) TFloat)) "bad LFloat"
  | OpLiteral (LRune cp) =>
      check_cond (andb (Nat.eqb (length arg_tys) 0)
                       (andb (is_valid_rune_cp cp) (ir_ty_eqb i.(i_ty) TRune)))
                 "invalid LRune scalar value or type"
  | OpLiteral (LString _) =>
      check_cond (andb (Nat.eqb (length arg_tys) 0) (ir_ty_eqb i.(i_ty) TString)) "bad LString"
  | OpLiteral (LBytes _) =>
      check_cond (andb (Nat.eqb (length arg_tys) 0) (ir_ty_eqb i.(i_ty) TBytes)) "bad LBytes"
  | OpConstGet name =>
      bind_res (check_cond (Nat.eqb (length arg_tys) 0) "const_get takes 0 args") (fun _ =>
      match assoc_str name p.(p_consts) with
      | Some init_fn =>
          match lookup_func init_fn p.(p_functions) with
          | Some fc => check_cond (ir_ty_fits fc.(fn_ret) i.(i_ty)) "const_get type mismatch"
          | None => inl "unknown constant initializer"
          end
      | None => inl "unknown constant"
      end)
  | OpUnary op =>
      match arg_tys with
      | [a] => check_cond (check_unary_ty op a i.(i_ty)) "unary operand or result type mismatch"
      | _ => inl "unary expects 1 arg"
      end
  | OpBinary op =>
      match arg_tys with
      | [a; b] => check_binary_ty p.(p_schemas) p.(p_functions) op a b i.(i_ty)
      | _ => inl "binary expects 2 args"
      end
  | OpIo op => check_builtin_result (check_sync_io_op op arg_tys) i.(i_ty)
  | OpAsyncIo op => check_builtin_result (check_async_io_op op arg_tys) i.(i_ty)
  | OpInt op => check_builtin_result (check_int_op op arg_tys) i.(i_ty)
  | OpString op => check_builtin_result (check_string_op op arg_tys) i.(i_ty)
  | OpSimd op => check_builtin_result (check_simd_op op arg_tys) i.(i_ty)
  | OpIndex => check_builtin_result (check_index_op arg_tys) i.(i_ty)
  | OpCollectionNew =>
      check_builtin_result (check_collection_new p.(p_schemas) p.(p_functions) i.(i_ty) arg_tys) i.(i_ty)
  | OpCollectionOp op =>
      bind_res (check_builtin_result (check_collection_op p.(p_schemas) p.(p_functions) op arg_tys) i.(i_ty)) (fun _ =>
      if orb (str_eqb op "map") (str_eqb op "for_each") then
        match arg_tys with
        | [_; cb] =>
            check_cond (eff_subb (non_poly_effs f.(fn_eff_params) (callback_effects cb)) f.(fn_effects))
                       "INV-019: collection callback effect exceeds caller effect row"
        | _ => inr tt
        end
      else inr tt)
  | OpBuilderOp op =>
      check_builtin_result (check_builder_op p.(p_schemas) p.(p_functions) op arg_tys) i.(i_ty)
  | OpSliceBorrow => check_builtin_result (check_slice_borrow arg_tys) i.(i_ty)
  | OpSliceOp op => check_builtin_result (check_slice_op op arg_tys) i.(i_ty)
  | OpAtomicOp op => check_builtin_result (check_atomic_op op i.(i_ty) arg_tys) i.(i_ty)
  | OpMutexOp op =>
      bind_res (check_builtin_result (check_mutex_op p.(p_schemas) p.(p_functions) f.(fn_eff_params) op i.(i_ty) arg_tys) i.(i_ty)) (fun _ =>
      if str_eqb op "with_lock" then
        match arg_tys with
        | [_; cb] =>
            check_cond (eff_subb (non_poly_effs f.(fn_eff_params) (callback_effects cb)) f.(fn_effects))
                       "INV-019: mutex with_lock callback effect exceeds caller effect row"
        | _ => inr tt
        end
      else inr tt)
  | OpChannelOp op =>
      check_builtin_result (check_channel_op p.(p_schemas) p.(p_functions) op i.(i_ty) arg_tys) i.(i_ty)
  | OpTaskOp op => check_builtin_result (check_task_op op arg_tys) i.(i_ty)
  | OpAsyncSpawn =>
      check_builtin_result (check_async_spawn p.(p_schemas) p.(p_functions) arg_tys) i.(i_ty)
  | OpAsyncScope =>
      bind_res (check_builtin_result (check_async_scope arg_tys) i.(i_ty)) (fun _ =>
      match arg_tys with
      | [cb] =>
          check_cond (eff_subb (non_poly_effs f.(fn_eff_params) (callback_effects cb)) f.(fn_effects))
                     "INV-019: async.scope callback effect exceeds caller effect row"
      | _ => inr tt
      end)
  | OpAsyncPool =>
      bind_res (check_builtin_result (check_async_pool arg_tys) i.(i_ty)) (fun _ =>
      match arg_tys with
      | [_; cb] =>
          check_cond (eff_subb (non_poly_effs f.(fn_eff_params) (callback_effects cb)) f.(fn_effects))
                     "INV-019: async.pool callback effect exceeds caller effect row"
      | _ => inr tt
      end)
  | OpParMap =>
      check_builtin_result (check_par_map p.(p_schemas) p.(p_functions) arg_tys) i.(i_ty)
  | OpParReduce =>
      check_builtin_result (check_par_reduce p.(p_schemas) p.(p_functions) arg_tys) i.(i_ty)
  | OpTrace =>
      match arg_tys with
      | [a] => check_cond (andb (ir_ty_fits a TString) (ir_ty_eqb i.(i_ty) TUnit))
                          "trace expects String and returns Unit"
      | _ => inl "trace expects 1 arg"
      end
  | OpTupleMake =>
      check_cond (andb (2 <=? length arg_tys)%nat
                       (andb (forallb storable_ty arg_tys) (ir_ty_eqb i.(i_ty) (TTuple arg_tys))))
                 "tuple_make type mismatch"
  | OpTupleGet idx =>
      match arg_tys with
      | [TTuple ts] =>
          match nth_error ts idx with
          | Some et => check_cond (ir_ty_eqb i.(i_ty) et) "tuple_get type mismatch"
          | None => inl "tuple_get index out of bounds"
          end
      | _ => inl "tuple_get requires tuple receiver"
      end
  | OpConstruct name =>
      bind_res (check_cond (forallb storable_ty arg_tys) "construct requires first-class operands") (fun _ =>
      match i.(i_ty) with
      | TNominal m ts =>
          bind_res (check_cond (str_eqb name m) "construct result nominal mismatch") (fun _ =>
          match instantiate_schema p.(p_schemas) name ts with
          | Some (SRecord fs) | Some (SClass fs) =>
              check_cond (ty_list_fits arg_tys (map fld_ty fs))
                         "construct field count or type mismatch"
          | Some (SEnum _) => inl "cannot construct enum as a record"
          | _ => inl "unknown or invalid schema in construct"
          end)
      | _ => inl "construct requires Nominal result type"
      end)
  | OpFieldGet k =>
      match arg_tys with
      | [recv] =>
          match recv with
          | TNominal _ _ | TScopedMut (TNominal _ _) =>
              match schema_shape p.(p_schemas) recv with
              | Some s =>
                  match lookup_schema_field s k with
                  | Some fld => check_cond (ir_ty_fits fld.(fld_ty) i.(i_ty)) "field_get result type mismatch"
                  | None => inl "unknown field in field_get"
                  end
              | None => inl "invalid nominal receiver in field_get"
              end
          | TRange =>
              if orb (str_eqb k "start") (orb (str_eqb k "stop") (str_eqb k "len")) then
                check_cond (ir_ty_fits TInt i.(i_ty)) "range field_get result type mismatch"
              else if str_eqb k "inclusive" then
                check_cond (ir_ty_fits TBool i.(i_ty)) "range inclusive field_get result type mismatch"
              else inl "unknown Range field in field_get"
          | TFailure =>
              if str_eqb k "primary" then
                check_cond (ir_ty_fits TString i.(i_ty)) "failure primary field_get result type mismatch"
              else if str_eqb k "suppressed" then
                check_cond (ir_ty_fits (TList TString) i.(i_ty)) "failure suppressed field_get result type mismatch"
              else inl "unknown Failure field in field_get"
          | _ =>
              if andb (str_eqb k "len") (has_len_field_ty recv) then
                check_cond (ir_ty_fits TInt i.(i_ty)) "len field_get result type mismatch"
              else inl "invalid field_get receiver or field"
          end
      | _ => inl "field_get expects 1 arg"
      end
  | OpFieldSet k =>
      match arg_tys with
      | [recv; vty] =>
          bind_res (check_cond (storable_ty vty) "field_set value must be storable") (fun _ =>
          match schema_shape p.(p_schemas) recv with
          | Some s =>
              match lookup_schema_field s k with
              | Some fld =>
                  let writable :=
                    match recv, s with
                    | TScopedMut (TNominal _ _), SRecord _ => true
                    | TNominal _ _, SClass _ => fld.(fld_mut)
                    | _, _ => false
                    end in
                  check_cond (andb writable (andb (ir_ty_fits vty fld.(fld_ty)) (ir_ty_eqb i.(i_ty) TUnit)))
                             "field_set target not writable or type mismatch"
              | None => inl "unknown field in field_set"
              end
          | None => inl "invalid nominal receiver in field_set"
          end)
      | _ => inl "field_set expects 2 args"
      end
  | OpCopy flds =>
      bind_res (check_cond (forallb storable_ty arg_tys) "copy requires first-class operands") (fun _ =>
      match arg_tys with
      | recv :: vals =>
          bind_res (check_cond (Nat.eqb (length vals) (length flds)) "copy arg count mismatch") (fun _ =>
          bind_res (check_cond (nodup_str flds) "duplicate copy field") (fun _ =>
          match schema_shape p.(p_schemas) recv with
          | Some (SRecord fs) =>
              bind_res (check_copy_fields fs flds vals) (fun _ =>
              check_cond (ir_ty_fits recv i.(i_ty)) "copy result type mismatch")
          | _ => inl "expected record for copy"
          end))
      | [] => inl "copy requires receiver operand"
      end)
  | OpVariant name tag =>
      bind_res (check_cond (forallb storable_ty arg_tys) "variant requires first-class operands") (fun _ =>
      match variant_owner i.(i_ty) with
      | Some owner =>
          bind_res (check_cond (str_eqb owner name) "variant owner mismatch") (fun _ =>
          match variants_of_ty p.(p_schemas) i.(i_ty) with
          | Some vs =>
              match assoc_str tag vs with
              | Some expected =>
                  check_cond (ty_list_fits arg_tys expected) "variant payload count or type mismatch"
              | None => inl "unknown variant tag"
              end
          | None => inl "invalid variant type"
          end)
      | None => inl "invalid variant type"
      end)
  | OpTagIs tag =>
      match arg_tys with
      | [recv] =>
          match variants_of_ty p.(p_schemas) recv with
          | Some vs =>
              check_cond (andb (str_mem tag (map fst vs)) (ir_ty_eqb i.(i_ty) TBool))
                         "tag_is unknown tag or non-Bool result"
          | None => inl "tag_is requires variant receiver"
          end
      | _ => inl "tag_is expects 1 arg"
      end
  | OpPayload idx =>
      match i.(i_args), arg_tys with
      | [scrut], [sty] => check_payload_refined p.(p_schemas) sty facts scrut idx i.(i_ty)
      | _, _ => inl "payload expects 1 arg"
      end
  | OpBuilderNew =>
      match i.(i_ty) with
      | TScopedMut TBytes | TScopedMut (TList _) =>
          check_cond (Nat.eqb (length arg_tys) 0) "collection builder_new expects 0 args"
      | TScopedMut (TSet k) | TScopedMut (TMap k _) =>
          bind_res (check_cond (Nat.eqb (length arg_tys) 0) "collection builder_new expects 0 args") (fun _ =>
          require_cap p.(p_schemas) p.(p_functions) CapKey k)
      | TScopedMut ((TNominal _ _) as inner) =>
          match arg_tys with
          | [a0] =>
              match schema_shape p.(p_schemas) inner with
              | Some (SRecord _) =>
                  check_cond (ir_ty_fits a0 inner) "record builder_new seed type mismatch"
              | _ => inl "expected record builder"
              end
          | _ => inl "record builder_new expects 1 seed arg"
          end
      | _ => inl "invalid builder type in builder_new"
      end
  | OpBuilderFreeze =>
      match arg_tys with
      | [TScopedMut inner] =>
          check_cond (ir_ty_fits inner i.(i_ty)) "builder_freeze result type mismatch"
      | _ => inl "builder_freeze expects scoped mut builder"
      end
  | OpListMake =>
      match i.(i_ty) with
      | TList elem =>
          check_cond (andb (forallb storable_ty arg_tys)
                           (forallb (fun a => ir_ty_fits a elem) arg_tys))
                     "list_make element type mismatch"
      | _ => inl "list_make requires List result type"
      end
  | OpCellNew =>
      match arg_tys, i.(i_ty) with
      | [a0], TCell t =>
          check_cond (andb (storable_ty a0) (andb (storable_ty t) (ir_ty_fits a0 t)))
                     "cell_new type mismatch"
      | _, _ => inl "cell_new expects 1 storable arg and TCell result"
      end
  | OpCellGet =>
      match arg_tys with
      | [TCell t] => check_cond (ir_ty_fits t i.(i_ty)) "cell_get type mismatch"
      | _ => inl "cell_get expects Cell arg"
      end
  | OpCellSet =>
      match arg_tys with
      | [TCell t; v] =>
          check_cond (andb (storable_ty v) (andb (ir_ty_fits v t) (ir_ty_eqb i.(i_ty) TUnit)))
                     "cell_set type mismatch"
      | _ => inl "cell_set expects Cell and value"
      end
  | OpClosureMake fn_name =>
      match lookup_func fn_name p.(p_functions) with
      | None => inl "unknown closure target function"
      | Some target =>
          match callback_sig i.(i_ty) with
          | None => inl "closure_make requires function result type"
          | Some (cb_ps, cb_ret, cb_effs) =>
              bind_res (check_cond (negb (existsb is_evidence_ty cb_ps))
                                   "closure cannot accept Evidence parameter") (fun _ =>
              bind_res (match i.(i_ty) with
                        | TFn send _ _ _ =>
                            bind_res (check_cond (forallb storable_ty arg_tys)
                                                 "scoped closure capture") (fun _ =>
                            if send then check_all (require_cap p.(p_schemas) p.(p_functions) CapSend) arg_tys
                            else inr tt)
                        | _ => inr tt
                        end) (fun _ =>
              bind_res (inst_signature target (arg_tys ++ cb_ps) cb_ret) (fun bd =>
              let effs := subst_effs bd.(bd_effects) (func_declared_row target) in
              check_cond (eff_subb (non_poly_effs f.(fn_eff_params) effs) cb_effs)
                         "closure type omits effects of target")))
          end
      end
  | OpCallDirect fn_name =>
      match lookup_func fn_name p.(p_functions) with
      | None => inl "unknown direct call target"
      | Some callee =>
          bind_res (check_cond (Nat.eqb (length arg_tys) (length callee.(fn_params)))
                               "direct call arity mismatch") (fun _ =>
          bind_res (inst_signature callee arg_tys i.(i_ty)) (fun bd =>
          let subst_effs_row := subst_effs bd.(bd_effects) (func_declared_row callee) in
          let req_effs := non_poly_effs (callee.(fn_eff_params) ++ f.(fn_eff_params)) subst_effs_row in
          check_cond (eff_subb req_effs f.(fn_effects))
                     "INV-019: direct call effect exceeds caller effect row"))
      end
  | OpCallIndirect =>
      match arg_tys with
      | TFn _ ps ret es :: rest | TScopedFn ps ret es :: rest =>
          bind_res (check_cond (negb (existsb is_evidence_ty rest))
                               "indirect call cannot pass Evidence argument") (fun _ =>
          bind_res (check_cond (ty_list_fits rest ps) "indirect call arg mismatch") (fun _ =>
          bind_res (check_cond (ir_ty_fits ret i.(i_ty)) "indirect call return mismatch") (fun _ =>
          check_cond (eff_subb (non_poly_effs f.(fn_eff_params) es) f.(fn_effects))
                     "INV-019: indirect call effect exceeds caller effect row")))
      | _ => inl "call_indirect requires function receiver"
      end
  | OpEvidenceMake _ =>
      bind_res (check_cond (is_evidence_ty i.(i_ty)) "evidence_make requires Evidence result") (fun _ =>
      check_cond (forallb is_evidence_ty arg_tys) "invalid evidence dependency")
  | OpCallWitness _ =>
      match i.(i_args), arg_tys with
      | ev_id :: _, TEvidence _ :: _ =>
          check_cond (nat_mem ev_id ev_origins) "missing evidence provenance in call.witness"
      | _, _ => inl "call.witness requires Evidence first operand"
      end
  | OpRecoverEnter hlbl =>
      bind_res (check_cond (Nat.eqb (length arg_tys) 0) "recover_enter expects 0 args") (fun _ =>
      match lookup_block hlbl f.(fn_blocks) with
      | Some hb =>
          match hb.(b_params) with
          | [(_, TFailure)] => check_cond (ir_ty_eqb i.(i_ty) TUnit) "recover_enter returns Unit"
          | _ => inl "recover handler block must take single Failure parameter"
          end
      | None => inl "unknown recover handler block"
      end)
  | OpRecoverExit | OpDeferRun =>
      check_cond (andb (Nat.eqb (length arg_tys) 0) (ir_ty_eqb i.(i_ty) TUnit))
                 "guard op expects 0 args and Unit result"
  | OpDeferPush =>
      match arg_tys with
      | [TFn _ [] TUnit es] | [TScopedFn [] TUnit es] =>
          bind_res (check_cond (negb (existsb (may_suspend_eff f.(fn_eff_params)) es))
                               "Law 3: defer callback cannot suspend") (fun _ =>
          check_cond (andb (eff_subb (non_poly_effs f.(fn_eff_params) es) f.(fn_effects))
                           (ir_ty_eqb i.(i_ty) TUnit))
                     "defer_push callback effect or result mismatch")
      | _ => inl "defer_push expects zero-arg Unit callback"
      end
  | OpPanic =>
      match arg_tys with
      | [TString] => check_cond (ir_ty_eqb i.(i_ty) TNever) "panic returns Never"
      | _ => inl "panic expects String message"
      end
  | OpRefEq => check_builtin_result (check_ref_eq_op p.(p_schemas) arg_tys) i.(i_ty)
  | OpAsyncAwait =>
      match arg_tys with
      | [t] => check_cond (andb (storable_ty t) (ir_ty_fits t i.(i_ty)))
                          "async_await expects storable operand matching result type"
      | _ => inl "async_await expects 1 arg"
      end
  end)).

Definition check_guard_transition (guards : list ir_guard) (i : ir_instr) : sum string unit :=
  match i.(i_op) with
  | OpDeferRun =>
      match guards with
      | GCleanup _ :: _ => inr tt
      | _ => inl "unbalanced defer.run"
      end
  | OpRecoverExit =>
      match guards with
      | GHandler _ :: _ => inr tt
      | _ => inl "unbalanced recover.exit"
      end
  | _ => inr tt
  end.

Fixpoint check_block_code_full (p : ir_program) (f : ir_func)
    (defs : list (value_id * ir_ty)) (scoped_ids ev_origins : list value_id)
    (unlock_map : list (value_id * value_id))
    (susp_sites : list site_key)
    (defined stale : list value_id) (guards : list ir_guard)
    (facts : tag_facts) (locks : list value_id)
    (code : list ir_instr)
    : sum string (list value_id * list value_id * list ir_guard * tag_facts * list value_id) :=
  match code with
  | [] => inr (defined, stale, guards, facts, locks)
  | i :: rest =>
      bind_res (check_operands defs defined stale i.(i_args)) (fun arg_tys =>
      bind_res (check_instr_effects_and_typing p f ev_origins facts i arg_tys) (fun _ =>
      bind_res (check_guard_transition guards i) (fun _ =>
      let susp := instr_may_suspend_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs i in
      let guards1 := step_guards scoped_ids guards i in
      bind_res (check_cond (implb susp (negb (existsb guard_is_scoped_cleanup guards1)))
                           "Law 3: cannot suspend while a defer cleanup holds a scoped handle") (fun _ =>
      bind_res (check_cond (implb susp (Nat.eqb (length locks) 0))
                           "raw file_lock cannot cross suspension point unguarded") (fun _ =>
      let '(def1, stale1, guards_next, facts1, locks1) :=
        step_instr_full_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map
                             (defined, stale, guards, facts, locks) i in
      check_block_code_full p f defs scoped_ids ev_origins unlock_map susp_sites
                            def1 stale1 guards_next facts1 locks1 rest)))))
  end.

Definition check_block_code (p : ir_program) (f : ir_func)
    (defs : list (value_id * ir_ty)) (scoped_ids ev_origins : list value_id)
    (defined stale : list value_id) (guards : list ir_guard)
    (code : list ir_instr) : sum string (list value_id * list value_id * list ir_guard) :=
  let unlock_map := compute_unlock_guards p.(p_functions) f in
  let susp_sites := compute_witness_suspends p in
  bind_res (check_block_code_full p f defs scoped_ids ev_origins unlock_map susp_sites
                                  defined stale guards [] [] code)
           (fun '(d, s, g, _, _) => inr (d, s, g)).

Definition is_unreachable_stub (f : ir_func) (lbl : nat) : bool :=
  match lookup_block lbl f.(fn_blocks) with
  | Some b =>
      match b.(b_code), b.(b_term) with
      | [], TUnreachable => true
      | _, _ => false
      end
  | None => false
  end.

Definition check_term_in (schemas : list (string * ir_schema)) (f : ir_func)
    (defs : list (value_id * ir_ty)) (defined stale : list value_id)
    (guards : list ir_guard) (term : ir_term) : sum string unit :=
  match term with
  | TGoto e => check_edge f defs defined stale e
  | TBranch c e1 e2 =>
      bind_res (check_operand defs defined stale c) (fun ct =>
      bind_res (check_cond (ir_ty_eqb ct TBool) "branch condition must be Bool") (fun _ =>
      bind_res (check_edge f defs defined stale e1) (fun _ =>
      check_edge f defs defined stale e2)))
  | TSwitchTag s cs d =>
      bind_res (check_operand defs defined stale s) (fun sty =>
      match tag_cases schemas sty with
      | None => inl "switch_tag requires variant scrutinee"
      | Some all =>
          let names := map fst cs in
          bind_res (check_cond (nodup_str names) "duplicate switch_tag case") (fun _ =>
          bind_res (check_cond (str_subb names all) "unknown switch_tag case") (fun _ =>
          bind_res (check_cond (implb (is_unreachable_stub f (fst d))
                                      (switch_tags_exhaustive schemas sty names))
                               "non-exhaustive switch_tag with unreachable default") (fun _ =>
          bind_res (check_all (fun p => check_edge f defs defined stale (snd p)) cs) (fun _ =>
          check_edge f defs defined stale d))))
      end)
  | TReturn v =>
      bind_res (check_operand defs defined stale v) (fun vt =>
      bind_res (check_cond (storable_ty vt) "Law 1: scoped value cannot be returned") (fun _ =>
      bind_res (check_cond (match guards with [] => true | _ => false end)
                           "return crosses active defer/recover") (fun _ =>
      check_cond (ir_ty_fits vt f.(fn_ret)) "return value type mismatch")))
  | TTailSelf vs =>
      bind_res (check_cond (match guards with [] => true | _ => false end)
                           "self-tail call crosses active defer/recover") (fun _ =>
      bind_res (check_cond (negb (existsb is_scoped_ty f.(fn_params)))
                           "self-tail call crosses scoped parameter") (fun _ =>
      bind_res (check_operands defs defined stale vs) (fun vtys =>
      check_cond (ty_list_fits vtys f.(fn_params)) "tail_self argument mismatch")))
  | TUnreachable => inr tt
  end.

Definition check_block (p : ir_program) (f : ir_func)
    (defs : list (value_id * ir_ty)) (scoped_ids ev_origins : list value_id)
    (susp_sites : list site_key)
    (inc : incoming_map) (b : ir_block) : sum string unit :=
  let unlock_map := compute_unlock_guards p.(p_functions) f in
  match assoc_nat b.(b_label) inc with
  | None => inl "unreachable block"
  | Some bi =>
      bind_res (check_block_code_full p f defs scoped_ids ev_origins unlock_map susp_sites
                                      bi.(bi_def) bi.(bi_stale) bi.(bi_guards)
                                      bi.(bi_tags) bi.(bi_locks) b.(b_code))
        (fun '(def_end, stale_end, guards_end, _, _) =>
           check_term_in p.(p_schemas) f defs def_end stale_end guards_end b.(b_term))
  end.

Definition validate_func (p : ir_program) (f : ir_func) : sum string unit :=
  bind_res (check_cond (nodup_nat (map b_label f.(fn_blocks))) "duplicate block label") (fun _ =>
  let defs := func_defs f in
  bind_res (check_cond (nodup_nat (map fst defs)) "duplicate SSA value definition") (fun _ =>
  bind_res (check_cond (andb (storable_ty f.(fn_ret)) (wf_ty_in p.(p_schemas) false f.(fn_ret)))
                       "Law 1: invalid or non-storable function return type") (fun _ =>
  bind_res (check_cond (forallb (fun t => andb (param_ty t) (wf_ty_in p.(p_schemas) true t)) f.(fn_params))
                       "invalid function parameter type") (fun _ =>
  bind_res (check_cond (forallb (fun d => wf_ty_in p.(p_schemas) true (snd d)) defs)
                       "ill-formed SSA value type") (fun _ =>
  bind_res (wf_ty_caps p.(p_schemas) p.(p_functions) f.(fn_ret)) (fun _ =>
  bind_res (check_all (wf_ty_caps p.(p_schemas) p.(p_functions)) f.(fn_params)) (fun _ =>
  bind_res (check_all (fun d => wf_ty_caps p.(p_schemas) p.(p_functions) (snd d)) defs) (fun _ =>
  bind_res (check_cond (eff_subb f.(fn_effects) (func_declared_row f))
                       "inferred effects exceed the declared row") (fun _ =>
  bind_res (check_cond (forallb (fun b => Nat.ltb b.(b_label) max_block_label) f.(fn_blocks))
                       "block label out of range") (fun _ =>
  bind_res (check_cond (forallb (fun d => Nat.ltb (fst d) max_ssa_slot_count) defs)
                       "SSA value id out of range") (fun _ =>
  bind_res (check_cond (Nat.leb (fn_slot_count f) (ssa_dense_limit (length defs)))
                       "sparse SSA slot_count exceeds dense bound") (fun _ =>
  bind_res (check_cond (Bool.eqb (has_tail_self f) f.(fn_self_tail))
                       "incorrect self-tail metadata") (fun _ =>
  match lookup_block f.(fn_entry) f.(fn_blocks) with
  | None => inl "missing entry block"
  | Some eb =>
      bind_res (check_cond (ty_list_eqb (map snd eb.(b_params)) f.(fn_params))
                           "entry block parameters differ from function signature") (fun _ =>
      let scoped_ids := compute_scoped_origins f defs in
      let ev_origins := compute_evidence_origins f in
      let susp_sites := compute_witness_suspends p in
      let inc := compute_incoming_full p.(p_schemas) p.(p_functions) susp_sites f defs scoped_ids in
      check_all (check_block p f defs scoped_ids ev_origins susp_sites inc) f.(fn_blocks))
  end))))))))))))).

(* -------------------------------------------------------------------------- *)
(* Cross-Function Evidence Provenance Graph & Witness Coherence (INV-036)     *)
(* -------------------------------------------------------------------------- *)

Definition check_witness_coherence (p : ir_program) : sum string unit :=
  let env := build_ev_graph_env p in
  let fuel := S (4 * (length env.(ege_sites) + length env.(ege_results) + length p.(p_functions))) in
  check_all
    (fun f =>
       let defs := func_defs f in
       let toks := compute_func_tokens f (func_edge_transfers f) defs in
       check_all
         (fun b =>
            check_all
              (fun i =>
                 match i.(i_op), i.(i_args) with
                 | OpCallWitness meth, ev_id :: rest =>
                     match assoc_nat ev_id defs with
                     | Some (TEvidence iface) =>
                         let raw := lookup_site_tokens ev_id toks in
                         bind_res (check_cond (negb (Nat.eqb (length raw) 0))
                                              "missing evidence provenance in call.witness") (fun _ =>
                         bind_res (ev_expand fuel env [] raw) (fun resolved =>
                         let arg_tys :=
                           map (fun id => match assoc_nat id defs with Some t => t | None => TUnit end) rest in
                         check_all
                           (fun tok =>
                              match tok with
                              | EvSite sfn sid =>
                                  witness_site_coherent p.(p_schemas) p.(p_functions) env
                                                        f.(fn_effects) iface meth arg_tys i.(i_ty)
                                                        (sfn, sid)
                              | EvParam _ _ => inr tt
                              | EvCall _ _ | EvUnknown => inl "unresolved evidence provenance in call.witness"
                              end) resolved))
                     | _ => inl "call.witness requires Evidence first operand"
                     end
                 | _, _ => inr tt
                 end) b.(b_code)) f.(fn_blocks)) p.(p_functions).

Definition func_param_tvars (f : ir_func) : list string :=
  concat (map ty_vars_of f.(fn_params)).

Fixpoint str_ends_with_dot (s suffix : string) : bool :=
  match s with
  | EmptyString => false
  | String c rest =>
      if andb (Ascii.eqb c "."%char) (str_eqb rest suffix) then true
      else str_ends_with_dot rest suffix
  end.

Definition func_direct_callees (f : ir_func) : list string :=
  concat (map (fun b =>
    concat (map (fun i =>
      match i.(i_op) with
      | OpCallDirect callee => [callee]
      | _ => []
      end) b.(b_code))) f.(fn_blocks)).

Definition func_wraps_evidence_param (f : ir_func) : bool :=
  let defs := func_defs f in
  let has_ev_param := existsb is_evidence_ty f.(fn_params) in
  andb has_ev_param
    (existsb (fun b =>
       existsb (fun i =>
         match i.(i_op) with
         | OpEvidenceMake _ =>
             existsb (fun a =>
               match assoc_nat a defs with
               | Some (TEvidence _) => true
               | _ => false
               end) i.(i_args)
         | _ => false
         end) b.(b_code)) f.(fn_blocks)).

Definition func_has_expanding_witness_self_call (f : ir_func) : bool :=
  let defs := func_defs f in
  let tvars := func_param_tvars f in
  existsb (fun b =>
    existsb (fun i =>
      match i.(i_op) with
      | OpCallWitness meth =>
          andb (str_ends_with_dot f.(fn_name) meth)
            (existsb (fun a =>
               match assoc_nat a defs with
               | Some aty =>
                   existsb (fun v => andb (ty_contains_var v aty) (negb (ir_ty_eqb aty (TVar v)))) tvars
               | None => false
               end) i.(i_args))
      | _ => false
      end) b.(b_code)) f.(fn_blocks).

Fixpoint can_reach_fn (fuel : nat) (fns : list ir_func) (visited : list string)
    (cur target : string) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
      match lookup_func cur fns with
      | None => false
      | Some f =>
          let callees := func_direct_callees f in
          if str_mem target callees then true
          else
            existsb
              (fun next =>
                 if str_mem next visited then false
                 else can_reach_fn fuel' fns (next :: visited) next target)
              callees
      end
  end.

Definition check_inv036_witness_graph (p : ir_program) : bool :=
  let n := S (length p.(p_functions)) in
  forallb
    (fun f =>
       andb (negb (func_has_expanding_witness_self_call f))
         (if func_wraps_evidence_param f then
            negb (can_reach_fn n p.(p_functions) [f.(fn_name)] f.(fn_name) f.(fn_name))
          else true))
    p.(p_functions).

(* -------------------------------------------------------------------------- *)
(* Entrypoint Check (`EvalMode` & `CliMode`) & Top-Level Program Validator    *)
(* -------------------------------------------------------------------------- *)

Definition check_const_init (schemas : list (string * ir_schema)) (fns : list ir_func)
    (c : string * string) : sum string unit :=
  let '(_, init_fn) := c in
  match lookup_func init_fn fns with
  | Some f =>
      check_cond
        (andb (Nat.eqb (length f.(fn_params)) 0)
          (andb (Nat.eqb (length f.(fn_eff_params)) 0)
            (andb (func_is_pure f)
                  (concrete_data_ty schemas f.(fn_ret)))))
        "INV-019: constant initializer must be pure with zero arguments and concrete Data result"
  | None => inl "unknown constant initializer function"
  end.

Definition check_entry (p : ir_program) : sum string unit :=
  match p.(p_entry_mode) with
  | EvalMode =>
      match p.(p_cli_ret) with
      | Some _ => inl "Eval_mode program cannot specify cli_ret"
      | None =>
          if orb (str_eqb p.(p_entry_name) "") (str_eqb p.(p_entry_name) "main")
          then inr tt
          else match lookup_func p.(p_entry_name) p.(p_functions) with
               | Some _ => inr tt
               | None => inl "unknown entry function"
               end
      end
  | CliMode =>
      match p.(p_cli_ret) with
      | None => inl "Cli_mode program requires cli_ret"
      | Some cret =>
          let expected_ret :=
            match cret with
            | CliUnit => TUnit
            | CliInt => TInt
            | CliResultUnitString => TResult TUnit TString
            end in
          match lookup_func p.(p_entry_name) p.(p_functions) with
          | None => inl "unknown CLI entry function"
          | Some f =>
              bind_res (check_cond (Nat.eqb (length f.(fn_eff_params)) 0)
                                   "CLI entry function cannot declare effect parameters") (fun _ =>
              bind_res (check_cond
                          (match f.(fn_params) with
                           | [] | [TList TString] => true
                           | _ => false
                           end)
                          "CLI entry function must take () or (List[String])") (fun _ =>
              bind_res (check_cond (eff_subb (func_declared_row f ++ f.(fn_effects))
                                             ["IO"; "Async"; "Mut"])
                                   "invalid CLI effect row") (fun _ =>
              check_cond (ir_ty_eqb expected_ret f.(fn_ret))
                         "CLI entry function return type does not match cli_ret")))
          end
      end
  end.

Definition validate_program (p : ir_program) : sum string unit :=
  bind_res (check_cond (nodup_str (map fst p.(p_schemas))) "duplicate schema name") (fun _ =>
  bind_res (check_cond (nodup_str (map fst p.(p_consts))) "duplicate constant name") (fun _ =>
  bind_res (check_cond (nodup_str (map fn_name p.(p_functions))) "duplicate function name") (fun _ =>
  bind_res (check_schemas p.(p_schemas) p.(p_functions)) (fun _ =>
  bind_res (check_all (check_const_init p.(p_schemas) p.(p_functions)) p.(p_consts)) (fun _ =>
  bind_res (check_entry p) (fun _ =>
  bind_res (check_all (validate_func p) p.(p_functions)) (fun _ =>
  bind_res (check_witness_coherence p) (fun _ =>
  check_cond (check_inv036_witness_graph p)
             "INV-036: expanding witness recursion detected")))))))).
