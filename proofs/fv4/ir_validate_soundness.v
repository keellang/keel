(** FV-4: Formal Soundness Proofs for Keel `Ir_validate` and Bridge to `FV-3a`.

    Proves three top-level theorems (zero unproven obligations, 0 axioms — `Closed under the
    global context`) for the computable validator `validate_program` in
    `fv4/ir_validate_spec.v`:
    1. `fv4_ssa_typing_sound` — Every accepted program has unique symbols/blocks/SSA
       definitions, schema-well-formed types, storable returns (Law 1), matching
       entry signatures, dominating def-before-use operands, balanced guard stacks,
       and valid block edges & opcode types.
    2. `fv4_inv019_inv036_sound` — Every accepted program obeys:
       - `INV-019` (const initializers are pure 0-arg; intrinsic & substituted
         direct-call effects lie inside `fn_effects`; pure `/ {}` functions execute
         zero `IO`/`Async`/`Mut` ops),
       - Non-vacuous Law 3 (at every instruction index `idx`, relative to the
         EXACT deterministic CFG state `block_state_before p f b idx`, every
         operand is defined & non-stale, and no suspending instruction runs under
         an active scoped `defer` cleanup), and
       - `INV-036` (non-expanding witness recursion).
    3. `fv4_root_map_and_barrier_sound` — For `fn_slot_count f` defined strictly
       over DEFINED slots only (matching `Llvm_emit.compute_slot_count`'s defs+uses
       scan on all validated functions precisely because every use is a def),
       every accepted program satisfies `v < fn_slot_count f` for all block params,
       instruction destinations, instruction operands (deduced via SSA def-before-use),
       and terminator operands (deduced via SSA def-before-use), and every mutable
       heap store (`OpFieldSet`, `OpCellSet`, `OpCollectionOp`, `OpBuilderOp`,
       `OpMutexOp`, `OpChannelOp "send"`) lowers to a write-barriered helper. *)

From Stdlib Require Import String Bool List Arith ZArith Lia Utf8.
From KeelProofs.fv4 Require Import ir_ast ir_validate_spec.
Import ListNotations KeelIrAst.
Open Scope string_scope.
Open Scope list_scope.

Ltac split_conj := repeat match goal with |- _ ∧ _ => split end.

(* -------------------------------------------------------------------------- *)
(* General Helper Lemmas for Decidable Combinators & Slot Bounds              *)
(* -------------------------------------------------------------------------- *)

Lemma bind_res_inr {A B : Type} (r : sum string A) (f : A -> sum string B) (b : B) :
  bind_res r f = inr b -> exists a, r = inr a ∧ f a = inr b.
Proof.
  destruct r as [e | a]; simpl; [discriminate | intros H; exists a; auto].
Qed.

Lemma check_cond_inr (b : bool) (msg : string) :
  check_cond b msg = inr tt -> b = true.
Proof.
  destruct b; simpl; [auto | discriminate].
Qed.

Lemma check_all_inr {A : Type} (f : A -> sum string unit) (xs : list A) :
  check_all f xs = inr tt -> forall x, In x xs -> f x = inr tt.
Proof.
  induction xs as [|a rest IH]; simpl; intros H x Hin.
  - contradiction.
  - apply bind_res_inr in H as ([] & Ha & Hrest).
    destruct Hin as [<- | Hrest_in]; [exact Ha | apply IH; assumption].
Qed.

Lemma str_eqb_eq (a b : string) : str_eqb a b = true <-> a = b.
Proof.
  unfold str_eqb. destruct (string_dec a b); split; intros H; try congruence; try reflexivity.
Qed.

Lemma str_mem_In (x : string) (xs : list string) : str_mem x xs = true <-> In x xs.
Proof.
  induction xs as [|y rest IH]; simpl.
  - split; [discriminate | contradiction].
  - rewrite orb_true_iff, str_eqb_eq, IH. split; intros [H | H]; [left; symmetry; exact H | right; exact H | left; symmetry; exact H | right; exact H].
Qed.

Lemma eff_subb_In (sub sup : list string) :
  eff_subb sub sup = true -> forall e, In e sub -> In e sup.
Proof.
  unfold eff_subb. rewrite forallb_forall. intros H e Hin.
  apply str_mem_In, H, Hin.
Qed.

Lemma nat_mem_In (x : nat) (xs : list nat) : nat_mem x xs = true <-> In x xs.
Proof.
  induction xs as [|y rest IH]; simpl.
  - split; [discriminate | contradiction].
  - rewrite orb_true_iff, Nat.eqb_eq, IH. split; intros [H | H]; [left; symmetry; exact H | right; exact H | left; symmetry; exact H | right; exact H].
Qed.

Lemma nodup_str_NoDup (xs : list string) : nodup_str xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; simpl; intros H.
  - constructor.
  - apply andb_true_iff in H as [Hnot Hrest].
    constructor; [|apply IH; exact Hrest].
    intros Hin. apply str_mem_In in Hin. rewrite Hin in Hnot. discriminate.
Qed.

Lemma nodup_nat_NoDup (xs : list nat) : nodup_nat xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; simpl; intros H.
  - constructor.
  - apply andb_true_iff in H as [Hnot Hrest].
    constructor; [|apply IH; exact Hrest].
    intros Hin. apply nat_mem_In in Hin. rewrite Hin in Hnot. discriminate.
Qed.

Lemma lookup_func_In (name : string) (fns : list ir_func) (f : ir_func) :
  lookup_func name fns = Some f -> In f fns ∧ f.(fn_name) = name.
Proof.
  induction fns as [|g rest IH]; simpl; [discriminate|].
  destruct (str_eqb name g.(fn_name)) eqn:Heq.
  - intros H. injection H as <-. apply str_eqb_eq in Heq. auto.
  - intros H. destruct (IH H) as [Hin Hnm]. auto.
Qed.

Lemma assoc_nat_In {A : Type} (k : nat) (xs : list (nat * A)) (v : A) :
  assoc_nat k xs = Some v -> In (k, v) xs.
Proof.
  induction xs as [|[k' v'] rest IH]; simpl; [discriminate|].
  destruct (Nat.eqb k k') eqn:Heq.
  - intros H. injection H as <-. apply Nat.eqb_eq in Heq; subst. left; reflexivity.
  - intros H. right; apply IH; exact H.
Qed.

Lemma max_list_ge (xs : list nat) (x : nat) : In x xs -> x <= max_list xs.
Proof.
  induction xs as [|y ys IH]; simpl; intros Hin; [contradiction|].
  destruct Hin as [<- | Hrest]; [lia | specialize (IH Hrest); lia].
Qed.

Lemma slot_in_def_lt_slot_count (f : ir_func) (v : value_id) :
  In v (fn_def_slots f) -> v < fn_slot_count f.
Proof.
  intros Hin. unfold fn_slot_count.
  destruct (fn_def_slots f) as [|x xs] eqn:Heq; [inversion Hin|].
  pose proof (max_list_ge (x :: xs) v Hin). lia.
Qed.

Lemma map_concat {A B : Type} (g : A -> B) (xs : list (list A)) :
  map g (concat xs) = concat (map (map g) xs).
Proof.
  induction xs as [|x rest IH]; simpl; [reflexivity|].
  rewrite map_app, IH. reflexivity.
Qed.

Lemma map_fst_func_defs_eq_fn_def_slots (f : ir_func) :
  map fst (func_defs f) = fn_def_slots f.
Proof.
  unfold func_defs, fn_def_slots, block_def_slots.
  rewrite map_concat, map_map. f_equal. apply map_ext.
  intros b. rewrite map_app, map_map. reflexivity.
Qed.

Lemma assoc_func_defs_lt_slot_count (f : ir_func) (v : value_id) (t : ir_ty) :
  assoc_nat v (func_defs f) = Some t -> v < fn_slot_count f.
Proof.
  intros Hlk. apply slot_in_def_lt_slot_count.
  rewrite <- map_fst_func_defs_eq_fn_def_slots.
  apply assoc_nat_In in Hlk.
  change v with (fst (v, t)). apply in_map. exact Hlk.
Qed.

Lemma in_concat_map {A B : Type} (g : A -> list B) (xs : list A) (a : A) (b : B) :
  In a xs -> In b (g a) -> In b (concat (map g xs)).
Proof.
  intros Ha Hb. apply in_concat. exists (g a). split; [apply in_map; exact Ha | exact Hb].
Qed.

Lemma block_param_in_def_slots (f : ir_func) (b : ir_block) (v : value_id) (ty : ir_ty) :
  In b f.(fn_blocks) -> In (v, ty) b.(b_params) -> In v (fn_def_slots f).
Proof.
  intros Hb Hp. unfold fn_def_slots.
  eapply in_concat_map; [exact Hb|].
  unfold block_def_slots. apply in_or_app. left.
  change v with (fst (v, ty)). apply in_map; exact Hp.
Qed.

Lemma instr_dst_in_def_slots (f : ir_func) (b : ir_block) (i : ir_instr) :
  In b f.(fn_blocks) -> In i b.(b_code) -> In i.(i_dst) (fn_def_slots f).
Proof.
  intros Hb Hi. unfold fn_def_slots.
  eapply in_concat_map; [exact Hb|].
  unfold block_def_slots. apply in_or_app. right.
  apply in_map; exact Hi.
Qed.

(* -------------------------------------------------------------------------- *)
(* Extraction of Per-Instruction & Terminator Properties                      *)
(* -------------------------------------------------------------------------- *)

Lemma check_operand_spec defs defined stale v t :
  check_operand defs defined stale v = inr t ->
  In v defined ∧ ~ In v stale ∧ assoc_nat v defs = Some t.
Proof.
  unfold check_operand. intros Hv.
  apply bind_res_inr in Hv as ([] & Hdef & Hv1).
  apply bind_res_inr in Hv1 as ([] & Hnst & Hv2).
  apply check_cond_inr in Hdef. apply nat_mem_In in Hdef.
  apply check_cond_inr in Hnst.
  destruct (assoc_nat v defs) as [tx|] eqn:Hlk; [|discriminate].
  injection Hv2 as <-. split_conj; try assumption; try reflexivity.
  intros Hst. apply nat_mem_In in Hst. rewrite Hst in Hnst. discriminate.
Qed.

Lemma check_operands_spec defs defined stale vs tys :
  check_operands defs defined stale vs = inr tys ->
  length vs = length tys ∧
  (forall v, In v vs -> In v defined ∧ ~ In v stale ∧ exists t, assoc_nat v defs = Some t).
Proof.
  revert tys. induction vs as [|v rest IH]; intros tys H; simpl in H.
  - injection H as <-. split; [reflexivity | intros v Hin; contradiction].
  - apply bind_res_inr in H as (t & Hv & Hrest).
    apply bind_res_inr in Hrest as (ts & Hts & Heq). injection Heq as <-.
    destruct (IH ts Hts) as [Hlen Hall].
    split; [simpl; lia|].
    intros x [<- | Hxin]; [|apply Hall; exact Hxin].
    destruct (check_operand_spec _ _ _ _ _ Hv) as (Hdef & Hnst & Hlk).
    split_conj; try assumption; eauto.
Qed.

Lemma check_edge_slots_defined f defs defined stale e :
  check_edge f defs defined stale e = inr tt ->
  forall v, In v (edge_slots e) -> exists t, assoc_nat v defs = Some t.
Proof.
  destruct e as [lbl vs]; simpl. unfold check_edge.
  destruct (lookup_block lbl f.(fn_blocks)) as [tb|]; [|discriminate].
  intros H v Hv. apply bind_res_inr in H as (arg_tys & Hops & _).
  destruct (check_operands_spec _ _ _ _ _ Hops) as [_ Hall].
  destruct (Hall v Hv) as (_ & _ & Ht). exact Ht.
Qed.

Lemma check_term_in_slots_defined schemas f defs defined stale guards term :
  check_term_in schemas f defs defined stale guards term = inr tt ->
  forall v, In v (term_slots term) -> exists t, assoc_nat v defs = Some t.
Proof.
  destruct term as [e | c e1 e2 | s cs d | r | vs | ]; simpl; intros H v Hv.
  - eapply check_edge_slots_defined; eauto.
  - apply bind_res_inr in H as (ct & Hc & H1).
    apply bind_res_inr in H1 as ([] & _ & H2).
    apply bind_res_inr in H2 as ([] & He1 & He2).
    destruct Hv as [<- | Hv].
    + destruct (check_operand_spec _ _ _ _ _ Hc) as (_ & _ & Hlk); eauto.
    + apply in_app_or in Hv as [Hv1 | Hv2];
        [eapply check_edge_slots_defined; [exact He1 | exact Hv1]
        |eapply check_edge_slots_defined; [exact He2 | exact Hv2]].
  - apply bind_res_inr in H as (st & Hs & H1).
    destruct (tag_cases schemas st) as [all|]; [|discriminate].
    apply bind_res_inr in H1 as ([] & _ & H2).
    apply bind_res_inr in H2 as ([] & _ & H3).
    apply bind_res_inr in H3 as ([] & _ & H4).
    apply bind_res_inr in H4 as ([] & Hcs & Hd).
    destruct Hv as [<- | Hv].
    + destruct (check_operand_spec _ _ _ _ _ Hs) as (_ & _ & Hlk); eauto.
    + apply in_app_or in Hv as [Hv1 | Hv2].
      * apply in_concat in Hv1 as (es & Hes_in & Hv_in).
        apply in_map_iff in Hes_in as ([tag edge] & <- & Hin_cs).
        pose proof (check_all_inr _ _ Hcs (tag, edge) Hin_cs) as Hedge.
        eapply check_edge_slots_defined; [exact Hedge | exact Hv_in].
      * eapply check_edge_slots_defined; [exact Hd | exact Hv2].
  - destruct Hv as [<- | []].
    apply bind_res_inr in H as (vt & Hret & _).
    destruct (check_operand_spec _ _ _ _ _ Hret) as (_ & _ & Hlk); eauto.
  - apply bind_res_inr in H as ([] & _ & H1).
    apply bind_res_inr in H1 as ([] & _ & H2).
    apply bind_res_inr in H2 as (vtys & Hops & _).
    destruct (check_operands_spec _ _ _ _ _ Hops) as [_ Hall].
    destruct (Hall v Hv) as (_ & _ & Ht). exact Ht.
  - contradiction.
Qed.

Lemma step_instr_full_proj fns eparams defs scoped_ids unlock_map code d st gs tgs lks :
  let '(d1, st1, gs1, _, _) :=
    fold_left (step_instr_full fns eparams defs scoped_ids unlock_map) code (d, st, gs, tgs, lks) in
  (d1, st1, gs1) =
    fold_left (step_instr_state fns eparams defs scoped_ids) code (d, st, gs).
Proof.
  revert d st gs tgs lks.
  induction code as [|hd tl IH]; intros d st gs tgs lks; [reflexivity|].
  change (let '(d1, st1, gs1, _, _) :=
            fold_left (step_instr_full fns eparams defs scoped_ids unlock_map) tl
                      (step_instr_full fns eparams defs scoped_ids unlock_map (d, st, gs, tgs, lks) hd) in
          (d1, st1, gs1) =
            fold_left (step_instr_state fns eparams defs scoped_ids) tl
                      (step_instr_state fns eparams defs scoped_ids (d, st, gs) hd)).
  unfold step_instr_full at 2.
  destruct (step_instr_state fns eparams defs scoped_ids (d, st, gs) hd) as [[d' st'] gs'].
  exact (IH d' st' gs' (step_tags tgs hd) (step_locks unlock_map lks hd)).
Qed.

Lemma check_block_code_full_nth p f defs scoped_ids ev_origins unlock_map
    defined stale guards facts locks code res idx i :
  check_block_code_full p f defs scoped_ids ev_origins unlock_map
                        defined stale guards facts locks code = inr res ->
  nth_error code idx = Some i ->
  let '(def_i, stale_i, guards_i, facts_i, locks_i) :=
    fold_left (step_instr_full p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map)
              (firstn idx code) (defined, stale, guards, facts, locks) in
  exists arg_tys,
    check_operands defs def_i stale_i i.(i_args) = inr arg_tys ∧
    check_instr_effects_and_typing p f ev_origins facts_i i arg_tys = inr tt ∧
    (instr_may_suspend p.(p_functions) f.(fn_eff_params) defs i = true ->
       existsb guard_is_scoped_cleanup (step_guards scoped_ids guards_i i) = false) ∧
    (instr_may_suspend p.(p_functions) f.(fn_eff_params) defs i = true ->
       locks_i = []).
Proof.
  revert defined stale guards facts locks res idx.
  induction code as [|hd tl IH]; intros defined stale guards facts locks res idx H Hnth.
  - destruct idx; discriminate.
  - simpl in H.
    apply bind_res_inr in H as (arg_tys & Hops & H1).
    apply bind_res_inr in H1 as ([] & Hty & H2).
    apply bind_res_inr in H2 as ([] & Hgt & H3).
    apply bind_res_inr in H3 as ([] & Hsusp & H4).
    apply bind_res_inr in H4 as ([] & Hlock & Htl).
    apply check_cond_inr in Hsusp.
    apply check_cond_inr in Hlock.
    destruct idx as [|idx']; simpl in Hnth.
    + injection Hnth as <-. simpl. exists arg_tys. split_conj; try assumption.
      * intros Hs. rewrite Hs in Hsusp. simpl in Hsusp.
        apply negb_true_iff in Hsusp. exact Hsusp.
      * intros Hs. rewrite Hs in Hlock. simpl in Hlock.
        apply Nat.eqb_eq in Hlock. apply length_zero_iff_nil in Hlock. exact Hlock.
    + simpl.
      destruct (step_instr_full p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map
                                (defined, stale, guards, facts, locks) hd)
        as [[[[def1 stale1] guards1] facts1] locks1] eqn:Hst.
      eapply IH; eauto.
Qed.

Lemma check_block_code_full_end p f defs scoped_ids ev_origins unlock_map
    defined stale guards facts locks code def_end stale_end guards_end facts_end locks_end :
  check_block_code_full p f defs scoped_ids ev_origins unlock_map
                        defined stale guards facts locks code =
    inr (def_end, stale_end, guards_end, facts_end, locks_end) ->
  (def_end, stale_end, guards_end, facts_end, locks_end) =
    fold_left (step_instr_full p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map)
              code (defined, stale, guards, facts, locks).
Proof.
  revert defined stale guards facts locks.
  induction code as [|hd tl IH]; intros defined stale guards facts locks H; simpl in H.
  - injection H as -> -> -> -> ->. reflexivity.
  - apply bind_res_inr in H as (arg_tys & _ & H1).
    apply bind_res_inr in H1 as ([] & _ & H2).
    apply bind_res_inr in H2 as ([] & _ & H3).
    apply bind_res_inr in H3 as ([] & _ & H4).
    apply bind_res_inr in H4 as ([] & _ & Htl).
    simpl.
    destruct (step_instr_full p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map
                              (defined, stale, guards, facts, locks) hd)
      as [[[[def1 stale1] guards1] facts1] locks1].
    exact (IH _ _ _ _ _ Htl).
Qed.

Lemma in_nth_error {A : Type} (xs : list A) (x : A) :
  In x xs -> exists idx, nth_error xs idx = Some x.
Proof.
  induction xs as [|a rest IH]; simpl; [contradiction|].
  intros [<- | Hrest].
  - exists 0; reflexivity.
  - destruct (IH Hrest) as [idx Hidx]. exists (S idx); exact Hidx.
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 1: FV-4 SSA Well-Typedness, Dominance & Law 1 Return Soundness     *)
(* -------------------------------------------------------------------------- *)

Theorem fv4_ssa_typing_sound (p : ir_program) :
  validate_program p = inr tt ->
  NoDup (map fst p.(p_schemas)) ∧
  NoDup (map fst p.(p_consts)) ∧
  NoDup (map fn_name p.(p_functions)) ∧
  (forall f, In f p.(p_functions) ->
     NoDup (map b_label f.(fn_blocks)) ∧
     NoDup (map fst (func_defs f)) ∧
     storable_ty f.(fn_ret) = true ∧
     wf_ty_in p.(p_schemas) false f.(fn_ret) = true ∧
     (forall ty, In ty f.(fn_params) -> param_ty ty = true ∧ wf_ty_in p.(p_schemas) true ty = true) ∧
     (forall v ty, In (v, ty) (func_defs f) -> wf_ty_in p.(p_schemas) true ty = true) ∧
     (exists eb, lookup_block f.(fn_entry) f.(fn_blocks) = Some eb ∧
                 length eb.(b_params) = length f.(fn_params)) ∧
     (forall b, In b f.(fn_blocks) ->
        exists bi def_end stale_end guards_end facts_end locks_end,
          assoc_nat b.(b_label) (compute_incoming p f (func_defs f)
                                   (compute_scoped_origins f (func_defs f))) = Some bi ∧
          check_block_code_full p f (func_defs f) (compute_scoped_origins f (func_defs f))
                                (compute_evidence_origins f)
                                (compute_unlock_guards p.(p_functions) f)
                                bi.(bi_def) bi.(bi_stale) bi.(bi_guards)
                                bi.(bi_tags) bi.(bi_locks)
                                b.(b_code) =
            inr (def_end, stale_end, guards_end, facts_end, locks_end) ∧
          check_term_in p.(p_schemas) f (func_defs f) def_end stale_end guards_end b.(b_term) = inr tt)).
Proof.
  intros Hval. unfold validate_program in Hval.
  apply bind_res_inr in Hval as ([] & Hsch & H1).
  apply bind_res_inr in H1 as ([] & Hcon & H2).
  apply bind_res_inr in H2 as ([] & Hfdup & H3).
  apply bind_res_inr in H3 as ([] & _ & H4).
  apply bind_res_inr in H4 as ([] & Hcinit & H5).
  apply bind_res_inr in H5 as ([] & Hent & H6).
  apply bind_res_inr in H6 as ([] & Hfns & _).
  split_conj.
  - apply check_cond_inr in Hsch; apply nodup_str_NoDup; exact Hsch.
  - apply check_cond_inr in Hcon; apply nodup_str_NoDup; exact Hcon.
  - apply check_cond_inr in Hfdup; apply nodup_str_NoDup; exact Hfdup.
  - intros f Hf.
    pose proof (check_all_inr (validate_func p) p.(p_functions) Hfns f Hf) as Hvf.
    unfold validate_func in Hvf. cbv zeta in Hvf.
    apply bind_res_inr in Hvf as ([] & Hbdup & Vf1).
    apply bind_res_inr in Vf1 as ([] & Hddup & Vf2).
    apply bind_res_inr in Vf2 as ([] & Hret & Vf3).
    apply bind_res_inr in Vf3 as ([] & Hpars & Vf4).
    apply bind_res_inr in Vf4 as ([] & Hdefwf & Vf5).
    apply bind_res_inr in Vf5 as ([] & _ & Vf6).
    apply bind_res_inr in Vf6 as ([] & _ & Vf7).
    apply bind_res_inr in Vf7 as ([] & _ & Vf8).
    destruct (lookup_block f.(fn_entry) f.(fn_blocks)) as [eb|] eqn:Heb; [|discriminate].
    apply bind_res_inr in Vf8 as ([] & Hep & Hblks).
    apply check_cond_inr in Hbdup. apply nodup_nat_NoDup in Hbdup.
    apply check_cond_inr in Hddup. apply nodup_nat_NoDup in Hddup.
    apply check_cond_inr in Hret. apply andb_true_iff in Hret as [Hret_st Hret_wf].
    apply check_cond_inr in Hpars. rewrite forallb_forall in Hpars.
    apply check_cond_inr in Hdefwf. rewrite forallb_forall in Hdefwf.
    apply check_cond_inr in Hep.
    split_conj; try assumption.
    + intros ty Hty. apply andb_true_iff. apply Hpars; exact Hty.
    + intros v ty Hvt. exact (Hdefwf (v, ty) Hvt).
    + exists eb. split; [reflexivity|].
      assert (Hlen_aux : forall xs ys, ty_list_eqb xs ys = true -> length xs = length ys).
      { induction xs as [|x r1 IHx]; destruct ys as [|y r2]; simpl; try discriminate; auto.
        intros Hgo. apply andb_true_iff in Hgo as [_ Hr]. f_equal; auto. }
      pose proof (Hlen_aux _ _ Hep) as Hlen. rewrite length_map in Hlen. exact Hlen.
    + intros b Hb.
      pose proof (check_all_inr _ _ Hblks b Hb) as Hcb.
      unfold check_block in Hcb.
      destruct (assoc_nat b.(b_label) (compute_incoming p f (func_defs f)
                                         (compute_scoped_origins f (func_defs f)))) as [bi|] eqn:Hbi;
        [|discriminate].
      apply bind_res_inr in Hcb as ([[[[def_end stale_end] guards_end] facts_end] locks_end] & Hcode & Hterm).
      exists bi, def_end, stale_end, guards_end, facts_end, locks_end.
      split_conj; try reflexivity; assumption.
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 2: FV-4 INV-019 Effect Soundness, Non-Vacuous Law 3 Scoped         *)
(*            Suspension & Defer Safety, and INV-036 Witness Recursion        *)
(* -------------------------------------------------------------------------- *)

Theorem fv4_inv019_inv036_sound (p : ir_program) :
  validate_program p = inr tt ->
  (* 1. INV-019: Constant initializers are pure zero-arg functions *)
  (forall cname init_fn, In (cname, init_fn) p.(p_consts) ->
     exists f, In f p.(p_functions) ∧ f.(fn_name) = init_fn ∧
               f.(fn_params) = [] ∧ f.(fn_effects) = []) ∧
  (* 2. INV-019: Every instruction's intrinsic & substituted direct-call effects lie inside
        fn_effects; pure / {} functions execute zero IO/Async/Mut ops *)
  (forall f b idx i,
     In f p.(p_functions) -> In b f.(fn_blocks) -> nth_error b.(b_code) idx = Some i ->
     exists arg_tys,
       (forall e, In e (intrinsic_op_effects i.(i_op) arg_tys) -> In e f.(fn_effects)) ∧
       (f.(fn_effects) = [] -> intrinsic_op_effects i.(i_op) arg_tys = []) ∧
       (forall callee_name, i.(i_op) = OpCallDirect callee_name ->
          exists callee bd,
            In callee p.(p_functions) ∧ callee.(fn_name) = callee_name ∧
            inst_signature callee arg_tys i.(i_ty) = inr bd ∧
            forall e,
              In e (non_poly_effs (callee.(fn_eff_params) ++ f.(fn_eff_params))
                                  (subst_effs bd.(bd_effects) (func_declared_row callee))) ->
              In e f.(fn_effects))) ∧
  (* 3. Non-vacuous Law 3: Relative to the EXACT deterministic CFG state
        `block_state_before p f b idx`, every operand is defined & non-stale,
        and no suspending instruction runs while a scoped `defer` cleanup is active *)
  (forall f b idx i,
     In f p.(p_functions) -> In b f.(fn_blocks) -> nth_error b.(b_code) idx = Some i ->
     let '(def_i, stale_i, guards_i) := block_state_before p f b idx in
     (forall v, In v i.(i_args) -> In v def_i ∧ ~ In v stale_i) ∧
     (instr_may_suspend p.(p_functions) f.(fn_eff_params) (func_defs f) i = true ->
        existsb guard_is_scoped_cleanup
                (step_guards (compute_scoped_origins f (func_defs f)) guards_i i) = false)) ∧
  (* 4. INV-036: Non-expanding witness recursion *)
  check_inv036_witness_graph p = true.
Proof.
  intros Hval.
  pose proof (fv4_ssa_typing_sound p Hval) as (_ & _ & _ & Hfns_ok).
  unfold validate_program in Hval.
  apply bind_res_inr in Hval as ([] & _ & H1).
  apply bind_res_inr in H1 as ([] & _ & H2).
  apply bind_res_inr in H2 as ([] & _ & H3).
  apply bind_res_inr in H3 as ([] & _ & H4).
  apply bind_res_inr in H4 as ([] & Hcinit & H5).
  apply bind_res_inr in H5 as ([] & _ & H6).
  apply bind_res_inr in H6 as ([] & _ & H7).
  apply bind_res_inr in H7 as ([] & _ & Hinv36).
  apply check_cond_inr in Hinv36.
  split_conj; try exact Hinv36.
  - intros cname init_fn Hcin.
    pose proof (check_all_inr _ _ Hcinit (cname, init_fn) Hcin) as Hci.
    unfold check_const_init in Hci.
    destruct (lookup_func init_fn p.(p_functions)) as [f|] eqn:Hlk; [|discriminate].
    apply lookup_func_In in Hlk as [Hfin Hfnm].
    apply check_cond_inr in Hci. apply andb_true_iff in Hci as [Hp He].
    apply Nat.eqb_eq in Hp. apply length_zero_iff_nil in Hp.
    apply Nat.eqb_eq in He. apply length_zero_iff_nil in He.
    exists f; auto.
  - intros f b idx i Hf Hb Hnth.
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & Hblks).
    destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & _).
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full p.(p_functions) f.(fn_eff_params) (func_defs f)
                           (compute_scoped_origins f (func_defs f))
                           (compute_unlock_guards p.(p_functions) f))
                        (firstn idx b.(b_code))
                        (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks)))
      as [[[[def_i stale_i] guards_i] facts_i] locks_i].
    destruct Hstep as (arg_tys & _ & Hity & _ & _).
    unfold check_instr_effects_and_typing in Hity.
    apply bind_res_inr in Hity as ([] & Heff & Hity1).
    apply bind_res_inr in Hity1 as ([] & _ & Hity2).
    apply check_cond_inr in Heff.
    pose proof (eff_subb_In _ _ Heff) as Heff_in.
    exists arg_tys. split_conj.
    + exact Heff_in.
    + intros Hpure. destruct (intrinsic_op_effects i.(i_op) arg_tys) as [|e rest] eqn:Hie; [reflexivity|].
      exfalso. pose proof (Heff_in e (or_introl eq_refl)). rewrite Hpure in H. contradiction.
    + intros callee_name Hcd. rewrite Hcd in Hity2.
      destruct (lookup_func callee_name p.(p_functions)) as [callee|] eqn:Hlk; [|discriminate].
      apply lookup_func_In in Hlk as [Hcin Hcnm].
      apply bind_res_inr in Hity2 as ([] & _ & Hity3).
      apply bind_res_inr in Hity3 as (bd & Hinst & Hceff).
      apply check_cond_inr in Hceff.
      exists callee, bd. split_conj; try assumption.
      apply eff_subb_In; exact Hceff.
  - intros f b idx i Hf Hb Hnth.
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & Hblks).
    destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & _).
    unfold block_state_before. rewrite Hbi.
    pose proof (step_instr_full_proj p.(p_functions) f.(fn_eff_params) (func_defs f)
                                     (compute_scoped_origins f (func_defs f))
                                     (compute_unlock_guards p.(p_functions) f)
                                     (firstn idx b.(b_code))
                                     bi.(bi_def) bi.(bi_stale) bi.(bi_guards) bi.(bi_tags) bi.(bi_locks)) as Hproj.
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full p.(p_functions) f.(fn_eff_params) (func_defs f)
                           (compute_scoped_origins f (func_defs f))
                           (compute_unlock_guards p.(p_functions) f))
                        (firstn idx b.(b_code))
                        (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks)))
      as [[[[def_i stale_i] guards_i] facts_i] locks_i].
    rewrite <- Hproj.
    destruct Hstep as (arg_tys & Hops & _ & Hsusp & _).
    apply check_operands_spec in Hops as [_ Hops_in].
    split; [|exact Hsusp].
    intros v Hv. destruct (Hops_in v Hv) as (Hdef & Hnst & _). auto.
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 3: Non-Trivial FV-4 Safepoint Root-Map Coverage & Write-Barrier    *)
(*            Soundness (Discharging FV-3a GC Preconditions)                  *)
(* -------------------------------------------------------------------------- *)

Theorem fv4_root_map_and_barrier_sound (p : ir_program) :
  validate_program p = inr tt ->
  forall f b,
    In f p.(p_functions) ->
    In b f.(fn_blocks) ->
    (* 1. Every block parameter slot (including heap/fat-handle slots) is < fn_slot_count f *)
    (forall v ty, In (v, ty) b.(b_params) -> v < fn_slot_count f) ∧
    (* 2. Every instruction result AND operand slot is < fn_slot_count f (operands
          deduced non-trivially from SSA def-before-use since fn_slot_count counts defs only!) *)
    (forall i, In i b.(b_code) ->
       i.(i_dst) < fn_slot_count f ∧
       (forall v, In v i.(i_args) -> v < fn_slot_count f)) ∧
    (* 3. Every terminator operand slot is < fn_slot_count f (deduced from SSA def-before-use!) *)
    (forall v, In v (term_slots b.(b_term)) -> v < fn_slot_count f) ∧
    (* 4. Every mutable heap store (record/class fields, cells, collections, builders,
          mutexes, channel sends) lowers to a write-barriered helper *)
    (forall i, In i b.(b_code) ->
       is_mut_store_op i.(i_op) = true ->
       runtime_helper_has_write_barrier i.(i_op) = true).
Proof.
  intros Hval f b Hf Hb.
  pose proof (fv4_ssa_typing_sound p Hval) as (_ & _ & _ & Hfns_ok).
  destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & Hblks).
  destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & Hterm).
  split_conj.
  - intros v ty Hp. apply slot_in_def_lt_slot_count. eapply block_param_in_def_slots; eauto.
  - intros i Hi. split.
    + apply slot_in_def_lt_slot_count. eapply instr_dst_in_def_slots; eauto.
    + intros v Hv.
      destruct (in_nth_error b.(b_code) i Hi) as [idx Hnth].
      pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
      destruct (fold_left (step_instr_full p.(p_functions) f.(fn_eff_params) (func_defs f)
                             (compute_scoped_origins f (func_defs f))
                             (compute_unlock_guards p.(p_functions) f))
                          (firstn idx b.(b_code))
                          (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks)))
        as [[[[def_i stale_i] guards_i] facts_i] locks_i].
      destruct Hstep as (arg_tys & Hops & _ & _ & _).
      apply check_operands_spec in Hops as [_ Hops_in].
      destruct (Hops_in v Hv) as (_ & _ & [t Hlk]).
      eapply assoc_func_defs_lt_slot_count; eauto.
  - intros v Hv.
    destruct (check_term_in_slots_defined _ _ _ _ _ _ _ Hterm v Hv) as [t Hlk].
    eapply assoc_func_defs_lt_slot_count; eauto.
  - intros i Hi Hmut.
    destruct (in_nth_error b.(b_code) i Hi) as [idx Hnth].
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full p.(p_functions) f.(fn_eff_params) (func_defs f)
                           (compute_scoped_origins f (func_defs f))
                           (compute_unlock_guards p.(p_functions) f))
                        (firstn idx b.(b_code))
                        (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks)))
      as [[[[def_i stale_i] guards_i] facts_i] locks_i].
    destruct Hstep as (arg_tys & _ & Hity & _ & _).
    unfold check_instr_effects_and_typing in Hity.
    apply bind_res_inr in Hity as ([] & _ & Hity1).
    apply bind_res_inr in Hity1 as ([] & Hwb & _).
    apply check_cond_inr in Hwb. rewrite Hmut in Hwb. exact Hwb.
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 4 (Stage v0.9a): FV-4 §2a Closure — Capabilities, Schemas,         *)
(*            `Ir_tags`, `LRune`, `CliMode`, Witness Coherence & `file_lock`  *)
(* -------------------------------------------------------------------------- *)

Lemma rune_bounds_Z :
  Z.of_nat rune_max_cp = 1114111%Z ∧
  Z.of_nat rune_surr_lo = 55296%Z ∧
  Z.of_nat rune_surr_hi = 57343%Z.
Proof.
  assert (Hp256 : Z.of_nat rune_p256 = 256%Z)
    by (unfold rune_p256; rewrite Nat2Z.inj_mul; reflexivity).
  assert (Hp4096 : Z.of_nat rune_p4096 = 4096%Z)
    by (unfold rune_p4096; rewrite Nat2Z.inj_mul, Hp256; reflexivity).
  assert (Hp65536 : Z.of_nat rune_p65536 = 65536%Z)
    by (unfold rune_p65536; rewrite Nat2Z.inj_mul, Hp4096; reflexivity).
  split.
  - unfold rune_max_cp. rewrite Nat2Z.inj_sub.
    + rewrite Nat2Z.inj_mul, Hp65536. reflexivity.
    + apply Nat2Z.inj_le. rewrite Nat2Z.inj_mul, Hp65536. lia.
  - split.
    + unfold rune_surr_lo. rewrite Nat2Z.inj_mul, Hp256. reflexivity.
    + unfold rune_surr_hi. rewrite Nat2Z.inj_sub.
      * rewrite Nat2Z.inj_mul, Hp256. reflexivity.
      * apply Nat2Z.inj_le. rewrite Nat2Z.inj_mul, Hp256. lia.
Qed.

Lemma is_valid_rune_cp_sound (cp : nat) :
  is_valid_rune_cp cp = true ->
  (Z.of_nat cp <= 1114111)%Z ∧ ((Z.of_nat cp < 55296)%Z ∨ (57343 < Z.of_nat cp)%Z).
Proof.
  unfold is_valid_rune_cp. intros H.
  destruct rune_bounds_Z as (H1 & H2 & H3).
  apply andb_true_iff in H as [Hmax Hsurr].
  apply Nat.leb_le in Hmax.
  apply orb_true_iff in Hsurr as [Hlo | Hhi].
  - apply Nat.ltb_lt in Hlo. split; [lia | left; lia].
  - apply Nat.ltb_lt in Hhi. split; [lia | right; lia].
Qed.

Theorem fv4_v09a_closure_sound (p : ir_program) :
  validate_program p = inr tt ->
  (* 1. Schema well-formedness, expanding generic recursion check & recursive caps *)
  check_schemas p.(p_schemas) p.(p_functions) = inr tt ∧
  (* 2. Entrypoint check (`EvalMode` & `CliMode` `main` signature/effects/ret) *)
  check_entry p = inr tt ∧
  (* 3. Cross-function evidence provenance & witness coherence *)
  check_witness_coherence p = inr tt ∧
  (* 4. Recursive capability well-formedness on every function return/param/def *)
  (forall f, In f p.(p_functions) ->
     wf_ty_caps p.(p_schemas) p.(p_functions) f.(fn_ret) = inr tt ∧
     (forall t, In t f.(fn_params) -> wf_ty_caps p.(p_schemas) p.(p_functions) t = inr tt) ∧
     (forall v t, In (v, t) (func_defs f) -> wf_ty_caps p.(p_schemas) p.(p_functions) t = inr tt)) ∧
  (* 5. `LRune` Unicode scalar range, `Ir_tags` refined `OpPayload`, `OpBinary ==/!=`
        capabilities, and unguarded raw `OpIo "file_lock"` suspension safety *)
  (forall f b idx i,
     In f p.(p_functions) -> In b f.(fn_blocks) -> nth_error b.(b_code) idx = Some i ->
     let '(def_i, stale_i, guards_i, facts_i, locks_i) := block_full_state_before p f b idx in
     (forall cp, i.(i_op) = OpLiteral (LRune cp) ->
        (Z.of_nat cp <= 1114111)%Z ∧ ((Z.of_nat cp < 55296)%Z ∨ (57343 < Z.of_nat cp)%Z)) ∧
     (forall k scrut sty,
        i.(i_op) = OpPayload k -> i.(i_args) = [scrut] ->
        assoc_nat scrut (func_defs f) = Some sty ->
        check_payload_refined p.(p_schemas) sty facts_i scrut k i.(i_ty) = inr tt) ∧
     (forall op a bt,
        i.(i_op) = OpBinary op -> (op = "==" ∨ op = "!=") ->
        check_operands (func_defs f) def_i stale_i i.(i_args) = inr [a; bt] ->
        require_cap p.(p_schemas) p.(p_functions) CapData a = inr tt ∧
        eq_keys_ok p.(p_schemas) p.(p_functions) a = inr tt) ∧
     (instr_may_suspend p.(p_functions) f.(fn_eff_params) (func_defs f) i = true ->
        locks_i = [])) ∧
  (* 6. Closed-ADT `TSwitchTag` case validity & unreachable-default exhaustiveness *)
  (forall f b s cs d,
     In f p.(p_functions) -> In b f.(fn_blocks) ->
     b.(b_term) = TSwitchTag s cs d ->
     exists sty all,
       assoc_nat s (func_defs f) = Some sty ∧
       tag_cases p.(p_schemas) sty = Some all ∧
       NoDup (map fst cs) ∧
       (forall t, In t (map fst cs) -> In t all) ∧
       (is_unreachable_stub f (fst d) = true ->
          switch_tags_exhaustive p.(p_schemas) sty (map fst cs) = true)).
Proof.
  intros Hval.
  pose proof (fv4_ssa_typing_sound p Hval) as (_ & _ & _ & Hfns_ok).
  unfold validate_program in Hval.
  apply bind_res_inr in Hval as ([] & _ & H1).
  apply bind_res_inr in H1 as ([] & _ & H2).
  apply bind_res_inr in H2 as ([] & _ & H3).
  apply bind_res_inr in H3 as ([] & Hsch & H4).
  apply bind_res_inr in H4 as ([] & _ & H5).
  apply bind_res_inr in H5 as ([] & Hent & H6).
  apply bind_res_inr in H6 as ([] & Hfns & H7).
  apply bind_res_inr in H7 as ([] & Hwit & _).
  split_conj; try exact Hsch; try exact Hent; try exact Hwit.
  - intros f Hf.
    pose proof (check_all_inr (validate_func p) p.(p_functions) Hfns f Hf) as Hvf.
    unfold validate_func in Hvf. cbv zeta in Hvf.
    apply bind_res_inr in Hvf as ([] & _ & Vf1).
    apply bind_res_inr in Vf1 as ([] & _ & Vf2).
    apply bind_res_inr in Vf2 as ([] & _ & Vf3).
    apply bind_res_inr in Vf3 as ([] & _ & Vf4).
    apply bind_res_inr in Vf4 as ([] & _ & Vf5).
    apply bind_res_inr in Vf5 as ([] & Hret_c & Vf6).
    apply bind_res_inr in Vf6 as ([] & Hpar_c & Vf7).
    apply bind_res_inr in Vf7 as ([] & Hdef_c & _).
    split_conj.
    + exact Hret_c.
    + intros t Ht. exact (check_all_inr _ _ Hpar_c t Ht).
    + intros v t Hvt. exact (check_all_inr _ _ Hdef_c (v, t) Hvt).
  - intros f b idx i Hf Hb Hnth.
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & Hblks).
    destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & _).
    unfold block_full_state_before. rewrite Hbi.
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full p.(p_functions) f.(fn_eff_params) (func_defs f)
                           (compute_scoped_origins f (func_defs f))
                           (compute_unlock_guards p.(p_functions) f))
                        (firstn idx b.(b_code))
                        (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks)))
      as [[[[def_i stale_i] guards_i] facts_i] locks_i].
    destruct Hstep as (arg_tys & Hops & Hity & _ & Hlock).
    unfold check_instr_effects_and_typing in Hity.
    apply bind_res_inr in Hity as ([] & _ & Hity1).
    apply bind_res_inr in Hity1 as ([] & _ & Hity2).
    split_conj.
    + intros cp Hop. rewrite Hop in Hity2.
      apply check_cond_inr in Hity2.
      apply andb_true_iff in Hity2 as [_ Hr].
      apply andb_true_iff in Hr as [Hcp _].
      exact (is_valid_rune_cp_sound cp Hcp).
    + intros k scrut sty Hop Hargs Hlk.
      rewrite Hop, Hargs in Hity2.
      rewrite Hargs in Hops. simpl in Hops.
      apply bind_res_inr in Hops as (t & Hsc & Hnil).
      injection Hnil as <-.
      apply check_operand_spec in Hsc as (_ & _ & Hlk').
      rewrite Hlk in Hlk'. injection Hlk' as <-.
      exact Hity2.
    + intros op a bt Hop Heq Hops'.
      assert (Harg_eq : arg_tys = [a; bt]) by congruence.
      subst arg_tys.
      rewrite Hop in Hity2.
      unfold check_binary_ty in Hity2.
      destruct Heq as [-> | ->]; simpl in Hity2;
        apply bind_res_inr in Hity2 as ([] & _ & H1');
        apply bind_res_inr in H1' as ([] & Hcap & Heqk);
        auto.
    + exact Hlock.
  - intros f b s cs d Hf Hb Hterm_eq.
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & Hblks).
    destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & _ & Hterm).
    rewrite Hterm_eq in Hterm. simpl in Hterm.
    apply bind_res_inr in Hterm as (sty & Hs & H1').
    apply check_operand_spec in Hs as (_ & _ & Hlk).
    destruct (tag_cases p.(p_schemas) sty) as [all|] eqn:Htc; [|discriminate].
    apply bind_res_inr in H1' as ([] & Hnd & H2').
    apply bind_res_inr in H2' as ([] & Hsub & H3').
    apply bind_res_inr in H3' as ([] & Hexh & _).
    apply check_cond_inr in Hnd. apply nodup_str_NoDup in Hnd.
    apply check_cond_inr in Hsub.
    apply check_cond_inr in Hexh.
    exists sty, all. split_conj; try assumption; try reflexivity.
    + intros t Ht. unfold str_subb in Hsub. rewrite forallb_forall in Hsub.
      apply str_mem_In, Hsub, Ht.
    + intros Hstub. rewrite Hstub in Hexh. exact Hexh.
Qed.
