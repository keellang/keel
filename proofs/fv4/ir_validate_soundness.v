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
  destruct (Nat.leb y (max_list ys)) eqn:Hle;
    [apply Nat.leb_le in Hle | apply Nat.leb_gt in Hle];
    destruct Hin as [<- | Hrest]; [lia | specialize (IH Hrest); lia | lia | specialize (IH Hrest); lia].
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

Lemma step_instr_full_with_proj susp_sites fn_nm fns eparams defs scoped_ids unlock_map code d st gs tgs lks :
  let '(d1, st1, gs1, _, _) :=
    fold_left (step_instr_full_with susp_sites fn_nm fns eparams defs scoped_ids unlock_map) code (d, st, gs, tgs, lks) in
  (d1, st1, gs1) =
    fold_left (step_instr_state_with susp_sites fn_nm fns eparams defs scoped_ids) code (d, st, gs).
Proof.
  revert d st gs tgs lks.
  induction code as [|hd tl IH]; intros d st gs tgs lks; [reflexivity|].
  change (let '(d1, st1, gs1, _, _) :=
            fold_left (step_instr_full_with susp_sites fn_nm fns eparams defs scoped_ids unlock_map) tl
                      (step_instr_full_with susp_sites fn_nm fns eparams defs scoped_ids unlock_map (d, st, gs, tgs, lks) hd) in
          (d1, st1, gs1) =
            fold_left (step_instr_state_with susp_sites fn_nm fns eparams defs scoped_ids) tl
                      (step_instr_state_with susp_sites fn_nm fns eparams defs scoped_ids (d, st, gs) hd)).
  unfold step_instr_full_with at 2.
  destruct (step_instr_state_with susp_sites fn_nm fns eparams defs scoped_ids (d, st, gs) hd) as [[d' st'] gs'].
  exact (IH d' st' gs' (step_tags tgs hd) (step_locks unlock_map lks hd)).
Qed.

Lemma check_block_code_full_nth p f defs scoped_ids ev_origins unlock_map susp_sites
    defined stale guards facts locks code res idx i :
  check_block_code_full p f defs scoped_ids ev_origins unlock_map susp_sites
                        defined stale guards facts locks code = inr res ->
  nth_error code idx = Some i ->
  let '(def_i, stale_i, guards_i, facts_i, locks_i) :=
    fold_left (step_instr_full_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map)
              (firstn idx code) (defined, stale, guards, facts, locks) in
  exists arg_tys,
    check_operands defs def_i stale_i i.(i_args) = inr arg_tys ∧
    check_instr_effects_and_typing p f ev_origins facts_i i arg_tys = inr tt ∧
    (instr_may_suspend_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs i = true ->
       existsb guard_is_scoped_cleanup (step_guards scoped_ids guards_i i) = false) ∧
    (instr_may_suspend_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs i = true ->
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
      destruct (step_instr_full_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map
                                     (defined, stale, guards, facts, locks) hd)
        as [[[[def1 stale1] guards1] facts1] locks1] eqn:Hst.
      eapply IH; eauto.
Qed.

Lemma check_block_code_full_end p f defs scoped_ids ev_origins unlock_map susp_sites
    defined stale guards facts locks code def_end stale_end guards_end facts_end locks_end :
  check_block_code_full p f defs scoped_ids ev_origins unlock_map susp_sites
                        defined stale guards facts locks code =
    inr (def_end, stale_end, guards_end, facts_end, locks_end) ->
  (def_end, stale_end, guards_end, facts_end, locks_end) =
    fold_left (step_instr_full_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map)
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
    destruct (step_instr_full_with susp_sites f.(fn_name) p.(p_functions) f.(fn_eff_params) defs scoped_ids unlock_map
                                   (defined, stale, guards, facts, locks) hd)
      as [[[[def1 stale1] guards1] facts1] locks1].
    exact (IH _ _ _ _ _ Htl).
Qed.

Lemma instr_may_suspend_implies_with susp_sites fn_nm fns eparams defs i :
  instr_may_suspend fns eparams defs i = true ->
  instr_may_suspend_with susp_sites fn_nm fns eparams defs i = true.
Proof.
  unfold instr_may_suspend_with. intros H. rewrite H. reflexivity.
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

Lemma ssa_bounds_Z :
  Z.of_nat max_ssa_slot_count = 1048576%Z ∧
  Z.of_nat max_block_label = 1000000000%Z.
Proof.
  assert (Hp256 : Z.of_nat ssa_p256 = 256%Z)
    by (unfold ssa_p256; rewrite Nat2Z.inj_mul; reflexivity).
  assert (Hp4096 : Z.of_nat ssa_p4096 = 4096%Z)
    by (unfold ssa_p4096; rewrite Nat2Z.inj_mul, Hp256; reflexivity).
  split.
  - unfold max_ssa_slot_count. rewrite Nat2Z.inj_mul, Hp256, Hp4096. reflexivity.
  - unfold max_block_label. rewrite !Nat2Z.inj_mul. reflexivity.
Qed.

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
     (forall v ty, In (v, ty) (func_defs f) -> wf_ty_in p.(p_schemas) true ty = true ∧ v < max_ssa_slot_count) ∧
     (forall b, In b f.(fn_blocks) -> b.(b_label) < max_block_label) ∧
     fn_slot_count f <= ssa_dense_limit (length (func_defs f)) ∧
     fn_slot_count f <= max_ssa_slot_count ∧
     (exists eb, lookup_block f.(fn_entry) f.(fn_blocks) = Some eb ∧
                 length eb.(b_params) = length f.(fn_params)) ∧
     (forall b, In b f.(fn_blocks) ->
        exists bi def_end stale_end guards_end facts_end locks_end,
          assoc_nat b.(b_label) (compute_incoming p f (func_defs f)
                                   (compute_scoped_origins f (func_defs f))) = Some bi ∧
          check_block_code_full p f (func_defs f) (compute_scoped_origins f (func_defs f))
                                (compute_evidence_origins f)
                                (compute_unlock_guards p.(p_functions) f)
                                (compute_witness_suspends p)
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
    apply bind_res_inr in Vf8 as ([] & _ & Vf9).
    apply bind_res_inr in Vf9 as ([] & Hlblrng & Vf10).
    apply bind_res_inr in Vf10 as ([] & Hidrng & Vf11).
    apply bind_res_inr in Vf11 as ([] & Hdense & Vf12).
    apply bind_res_inr in Vf12 as ([] & _ & Vf13).
    destruct (lookup_block f.(fn_entry) f.(fn_blocks)) as [eb|] eqn:Heb; [|discriminate].
    apply bind_res_inr in Vf13 as ([] & Hep & Hblks).
    apply check_cond_inr in Hbdup. apply nodup_nat_NoDup in Hbdup.
    apply check_cond_inr in Hddup. apply nodup_nat_NoDup in Hddup.
    apply check_cond_inr in Hret. apply andb_true_iff in Hret as [Hret_st Hret_wf].
    apply check_cond_inr in Hpars. rewrite forallb_forall in Hpars.
    apply check_cond_inr in Hdefwf. rewrite forallb_forall in Hdefwf.
    apply check_cond_inr in Hlblrng. rewrite forallb_forall in Hlblrng.
    apply check_cond_inr in Hidrng. rewrite forallb_forall in Hidrng.
    apply check_cond_inr in Hdense. apply Nat.leb_le in Hdense.
    apply check_cond_inr in Hep.
    split_conj; try assumption.
    + intros ty Hty. apply andb_true_iff. apply Hpars; exact Hty.
    + intros v ty Hvt. split.
      * exact (Hdefwf (v, ty) Hvt).
      * apply Nat.ltb_lt. exact (Hidrng (v, ty) Hvt).
    + intros b Hb. apply Nat.ltb_lt. exact (Hlblrng b Hb).
    + unfold ssa_dense_limit in Hdense.
      destruct (Nat.leb (length (func_defs f) * 16 + ssa_p4096) max_ssa_slot_count) eqn:Hle;
        [apply Nat.leb_le in Hle |]; lia.
    + exists eb. split; [reflexivity|].
      assert (Hlen_aux : forall xs ys, ty_list_eqb xs ys = true -> length xs = length ys).
      { induction xs as [|x r1 IHx]; destruct ys as [|y r2]; simpl; try discriminate; auto.
        intros Hgo. apply andb_true_iff in Hgo as [_ Hr]. f_equal; auto. }
      pose proof (Hlen_aux _ _ Hep) as Hlen. rewrite length_map in Hlen. exact Hlen.
    + intros b Hb.
      pose proof (check_all_inr _ _ Hblks b Hb) as Hcb.
      unfold check_block in Hcb.
      destruct (assoc_nat b.(b_label) (compute_incoming_full p.(p_schemas) p.(p_functions)
                                         (compute_witness_suspends p) f (func_defs f)
                                         (compute_scoped_origins f (func_defs f)))) as [bi|] eqn:Hbi;
        [|discriminate].
      apply bind_res_inr in Hcb as ([[[[def_end stale_end] guards_end] facts_end] locks_end] & Hcode & Hterm).
      exists bi, def_end, stale_end, guards_end, facts_end, locks_end.
      unfold compute_incoming.
      split_conj; try reflexivity; assumption.
Qed.

(* -------------------------------------------------------------------------- *)
(* Theorem 2: FV-4 INV-019 Effect Soundness, Non-Vacuous Law 3 Scoped         *)
(*            Suspension & Defer Safety, and INV-036 Witness Recursion        *)
(* -------------------------------------------------------------------------- *)

Theorem fv4_inv019_inv036_sound (p : ir_program) :
  validate_program p = inr tt ->
  (* 1. INV-019: Constant initializers are pure zero-arg functions returning concrete Data *)
  (forall cname init_fn, In (cname, init_fn) p.(p_consts) ->
     exists f, In f p.(p_functions) ∧ f.(fn_name) = init_fn ∧
               f.(fn_params) = [] ∧ f.(fn_eff_params) = [] ∧
               f.(fn_effects) = [] ∧ func_is_pure f = true ∧
               concrete_data_ty p.(p_schemas) f.(fn_ret) = true) ∧
  (* 2. INV-019: Every instruction's effective intrinsic & substituted direct-call effects
        lie inside fn_effects; pure / {} functions execute zero IO/Async/shared-Mut ops
        (the sole Mut exemption being Wave 6.5 local unaliased TMutList push) *)
  (forall f b idx i,
     In f p.(p_functions) -> In b f.(fn_blocks) -> nth_error b.(b_code) idx = Some i ->
     exists arg_tys,
       (forall e, In e (effective_intrinsic_effects f i arg_tys) -> In e f.(fn_effects)) ∧
       (f.(fn_effects) = [] ->
          intrinsic_op_effects i.(i_op) arg_tys = [] ∨ skip_local_mut_effect f i arg_tys = true) ∧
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
        and no suspending instruction (including suspending witness calls) runs
        while a scoped `defer` cleanup is active *)
  (forall f b idx i,
     In f p.(p_functions) -> In b f.(fn_blocks) -> nth_error b.(b_code) idx = Some i ->
     let '(def_i, stale_i, guards_i) := block_state_before p f b idx in
     (forall v, In v i.(i_args) -> In v def_i ∧ ~ In v stale_i) ∧
     (instr_may_suspend_with (compute_witness_suspends p) f.(fn_name) p.(p_functions)
                             f.(fn_eff_params) (func_defs f) i = true ->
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
    apply check_cond_inr in Hci.
    apply andb_true_iff in Hci as [Hp Hrest1].
    apply andb_true_iff in Hrest1 as [Hep Hrest2].
    apply andb_true_iff in Hrest2 as [Hpure Hdata].
    apply Nat.eqb_eq in Hp. apply length_zero_iff_nil in Hp.
    apply Nat.eqb_eq in Hep. apply length_zero_iff_nil in Hep.
    assert (He : f.(fn_effects) = []).
    { unfold func_is_pure in Hpure. apply andb_true_iff in Hpure as [Heff _].
      apply Nat.eqb_eq in Heff. apply length_zero_iff_nil in Heff. exact Heff. }
    exists f; split_conj; try assumption.
  - intros f b idx i Hf Hb Hnth.
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hblks).
    destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & _).
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full_with (compute_witness_suspends p) f.(fn_name)
                           p.(p_functions) f.(fn_eff_params) (func_defs f)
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
    + intros Hpure. unfold effective_intrinsic_effects in Heff_in.
      destruct (skip_local_mut_effect f i arg_tys) eqn:Hskip.
      * right. reflexivity.
      * left. destruct (intrinsic_op_effects i.(i_op) arg_tys) as [|e rest] eqn:Hie; [reflexivity|].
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
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hblks).
    destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & _).
    unfold block_state_before. unfold compute_incoming in Hbi. rewrite Hbi.
    pose proof (step_instr_full_with_proj (compute_witness_suspends p) f.(fn_name)
                                          p.(p_functions) f.(fn_eff_params) (func_defs f)
                                          (compute_scoped_origins f (func_defs f))
                                          (compute_unlock_guards p.(p_functions) f)
                                          (firstn idx b.(b_code))
                                          bi.(bi_def) bi.(bi_stale) bi.(bi_guards) bi.(bi_tags) bi.(bi_locks)) as Hproj.
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full_with (compute_witness_suspends p) f.(fn_name)
                           p.(p_functions) f.(fn_eff_params) (func_defs f)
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
  destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hblks).
  destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & Hterm).
  split_conj.
  - intros v ty Hp. apply slot_in_def_lt_slot_count. eapply block_param_in_def_slots; eauto.
  - intros i Hi. split.
    + apply slot_in_def_lt_slot_count. eapply instr_dst_in_def_slots; eauto.
    + intros v Hv.
      destruct (in_nth_error b.(b_code) i Hi) as [idx Hnth].
      pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
      destruct (fold_left (step_instr_full_with (compute_witness_suspends p) f.(fn_name)
                             p.(p_functions) f.(fn_eff_params) (func_defs f)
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
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full_with (compute_witness_suspends p) f.(fn_name)
                           p.(p_functions) f.(fn_eff_params) (func_defs f)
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
     (instr_may_suspend_with (compute_witness_suspends p) f.(fn_name) p.(p_functions)
                             f.(fn_eff_params) (func_defs f) i = true ->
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
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hblks).
    destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & _).
    unfold block_full_state_before. unfold compute_incoming in Hbi. rewrite Hbi.
    pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
    destruct (fold_left (step_instr_full_with (compute_witness_suspends p) f.(fn_name)
                           p.(p_functions) f.(fn_eff_params) (func_defs f)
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
    destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hblks).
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

(* -------------------------------------------------------------------------- *)
(* Theorem 5 (Wave 7.1 / Wave 6.5): Auto-Transient Pure `TMutList` Non-Escape *)
(*            & Safe Non-Aliasing Characterization                            *)
(* -------------------------------------------------------------------------- *)

Definition is_local_mutlist_allowed_use (ins : ir_instr) (ai : nat) : Prop :=
  ai = 0 ∧
  ((ins.(i_op) = OpCollectionOp "push" ∧ length ins.(i_args) = 2) ∨
   (ins.(i_op) = OpCollectionOp "len" ∧ length ins.(i_args) = 1) ∨
   (ins.(i_op) = OpFieldGet "len" ∧ length ins.(i_args) = 1) ∨
   (ins.(i_op) = OpIndex ∧ length ins.(i_args) = 2) ∨
   (ins.(i_op) = OpCollectionOp "get" ∧ length ins.(i_args) = 2)).

Definition is_escaping_op (op : ir_opcode) : Prop :=
  match op with
  | OpCallDirect _ | OpCallIndirect | OpCallWitness _
  | OpClosureMake _
  | OpFieldSet _ | OpCellNew | OpCellSet
  | OpConstruct _ | OpCopy _ | OpVariant _ _
  | OpTupleMake | OpListMake
  | OpBuilderNew | OpBuilderOp _ | OpBuilderFreeze
  | OpMutexOp _ | OpChannelOp _ | OpRefEq
  | OpParMap | OpParReduce | OpAsyncSpawn | OpAsyncScope | OpAsyncPool => True
  | OpCollectionOp name =>
      name <> "push" ∧ name <> "len" ∧ name <> "get"
  | _ => False
  end.

Lemma filter_length_0_none {A : Type} (P : A -> bool) (xs : list A) :
  length (filter P xs) = 0 -> forall x, In x xs -> P x = false.
Proof.
  induction xs as [|a rest IH]; simpl; intros H x Hin; [contradiction|].
  destruct (P a) eqn:Hpa; simpl in H; [discriminate|].
  destruct Hin as [<- | Hrest]; [exact Hpa | exact (IH H x Hrest)].
Qed.

Lemma filter_length_1_unique {A : Type} (P : A -> bool) (xs : list A) :
  length (filter P xs) = 1 ->
  exists x, In x xs ∧ P x = true ∧ (forall y, In y xs -> P y = true -> y = x).
Proof.
  induction xs as [|a rest IH]; simpl; intros H; [discriminate|].
  destruct (P a) eqn:Hpa; simpl in H.
  - injection H as Hrest0.
    exists a. split_conj; [left; reflexivity | exact Hpa |].
    intros y [<- | Hy] Hpy; [reflexivity|].
    pose proof (filter_length_0_none P rest Hrest0 y Hy). congruence.
  - destruct (IH H) as (x & Hxin & Hpx & Huniq).
    exists x. split_conj; [right; exact Hxin | exact Hpx |].
    intros y [<- | Hy] Hpy; [congruence | exact (Huniq y Hy Hpy)].
Qed.

Lemma count_instr_defs_0_none (id : value_id) (bs : list ir_block) :
  fold_right (fun b acc => acc + length (filter (fun ins => Nat.eqb ins.(i_dst) id) b.(b_code))) 0%nat bs = 0 ->
  forall b ins, In b bs -> In ins b.(b_code) -> ins.(i_dst) <> id.
Proof.
  induction bs as [|hd tl IH]; simpl; intros H b ins Hb Hins; [contradiction|].
  assert (Htl : fold_right (fun b0 acc => acc + length (filter (fun ins0 => Nat.eqb ins0.(i_dst) id) b0.(b_code))) 0%nat tl = 0) by lia.
  assert (Hhd : length (filter (fun ins0 => Nat.eqb ins0.(i_dst) id) hd.(b_code)) = 0) by lia.
  destruct Hb as [<- | Hbin].
  - intros Heq. pose proof (filter_length_0_none _ _ Hhd ins Hins) as Hf.
    simpl in Hf. rewrite Heq, Nat.eqb_refl in Hf. discriminate.
  - exact (IH Htl b ins Hbin Hins).
Qed.

Lemma count_instr_defs_1_unique (id : value_id) (bs : list ir_block) :
  fold_right (fun b acc => acc + length (filter (fun ins => Nat.eqb ins.(i_dst) id) b.(b_code))) 0%nat bs = 1 ->
  exists b_def ins_def,
    In b_def bs ∧ In ins_def b_def.(b_code) ∧ ins_def.(i_dst) = id ∧
    (forall b' ins', In b' bs -> In ins' b'.(b_code) -> ins'.(i_dst) = id ->
       ins' = ins_def ∧ b' = b_def).
Proof.
  induction bs as [|hd tl IH]; simpl; intros H; [discriminate|].
  set (ctl := fold_right (fun b acc => acc + length (filter (fun ins => Nat.eqb ins.(i_dst) id) b.(b_code))) 0%nat tl) in *.
  destruct (Nat.eq_dec ctl 0) as [Htl0 | Htl_nz].
  - assert (Hhd1 : length (filter (fun ins => Nat.eqb ins.(i_dst) id) hd.(b_code)) = 1) by lia.
    destruct (filter_length_1_unique _ _ Hhd1) as (ins_def & Hdef_in & Hdef_eq & Hdef_uniq).
    apply Nat.eqb_eq in Hdef_eq.
    exists hd, ins_def. split_conj; [left; reflexivity | exact Hdef_in | exact Hdef_eq |].
    intros b' ins' [<- | Hbin] Hins' Hdst'.
    + split; [|reflexivity]. apply Hdef_uniq; [exact Hins' | apply Nat.eqb_eq; exact Hdst'].
    + exfalso. exact (count_instr_defs_0_none id tl Htl0 b' ins' Hbin Hins' Hdst').
  - assert (Hhd0 : length (filter (fun ins => Nat.eqb ins.(i_dst) id) hd.(b_code)) = 0) by lia.
    assert (Htl1 : ctl = 1) by lia.
    destruct (IH Htl1) as (b_def & ins_def & Hb_in & Hi_in & Hdst & Huniq).
    exists b_def, ins_def. split_conj; [right; exact Hb_in | exact Hi_in | exact Hdst |].
    intros b' ins' [<- | Hbin] Hins' Hdst'.
    + exfalso. pose proof (filter_length_0_none _ _ Hhd0 ins' Hins') as Hf.
      simpl in Hf. rewrite Hdst', Nat.eqb_refl in Hf. discriminate.
    + exact (Huniq b' ins' Hbin Hins' Hdst').
Qed.

Lemma local_mutlist_args_ok_from_nth (id : value_id) (ins : ir_instr) (base : nat) (xs : list value_id) :
  local_mutlist_args_ok_from id ins base xs = true ->
  forall k a, nth_error xs k = Some a ->
  local_mutlist_arg_ok id ins (base + k) a = true.
Proof.
  revert base. induction xs as [|x rest IH]; intros base H k a Hnth; simpl in H.
  - destruct k; discriminate.
  - apply andb_true_iff in H as [Hx Hrest].
    destruct k as [|k']; simpl in Hnth.
    + injection Hnth as <-. rewrite Nat.add_0_r. exact Hx.
    + replace (base + S k') with (S base + k') by lia.
      exact (IH (S base) Hrest k' a Hnth).
Qed.

Lemma local_mutlist_use_ok_spec (id : value_id) (ins : ir_instr) :
  local_mutlist_use_ok id ins = true ->
  forall ai, nth_error ins.(i_args) ai = Some id ->
  is_local_mutlist_allowed_use ins ai.
Proof.
  unfold local_mutlist_use_ok. intros H ai Hnth.
  pose proof (local_mutlist_args_ok_from_nth id ins 0 ins.(i_args) H ai id Hnth) as Hok.
  simpl in Hok. unfold local_mutlist_arg_ok in Hok.
  rewrite Nat.eqb_refl in Hok.
  apply andb_true_iff in Hok as [Hai Hop].
  apply Nat.eqb_eq in Hai.
  unfold is_local_mutlist_allowed_use. split; [exact Hai|].
  destruct ins.(i_op) eqn:Heq; try discriminate.
  - apply andb_true_iff in Hop as [Hfl Hlen].
    apply str_eqb_eq in Hfl. apply Nat.eqb_eq in Hlen.
    right; right; left; split; [f_equal; exact Hfl | exact Hlen].
  - apply Nat.eqb_eq in Hop.
    right; right; right; left; split; [reflexivity | exact Hop].
  - destruct (str_eqb op "push") eqn:Hp.
    + apply str_eqb_eq in Hp. apply Nat.eqb_eq in Hop.
      left; split; [f_equal; exact Hp | exact Hop].
    + destruct (str_eqb op "len") eqn:Hl.
      * apply str_eqb_eq in Hl. apply Nat.eqb_eq in Hop.
        right; left; split; [f_equal; exact Hl | exact Hop].
      * destruct (str_eqb op "get") eqn:Hg; [|discriminate].
        apply str_eqb_eq in Hg. apply Nat.eqb_eq in Hop.
        right; right; right; right; split; [f_equal; exact Hg | exact Hop].
Qed.

Lemma in_combine_fst {A B : Type} (x : A) (y : B) (xs : list A) (ys : list B) :
  In (x, y) (combine xs ys) -> In x xs.
Proof.
  revert ys. induction xs as [|a r1 IH]; intros [|b r2] H; simpl in H; try contradiction.
  destruct H as [Heq | Hrest].
  - injection Heq as -> _. left; reflexivity.
  - right. eapply IH; exact Hrest.
Qed.

Theorem fv4_auto_transient_mutlist_non_escape_sound (p : ir_program) :
  validate_program p = inr tt ->
  forall f b idx i recv_id elem_id elem_ty,
    In f p.(p_functions) ->
    In b f.(fn_blocks) ->
    nth_error b.(b_code) idx = Some i ->
    ~ In "Mut" f.(fn_effects) ->
    i.(i_op) = OpCollectionOp "push" ->
    i.(i_args) = [recv_id; elem_id] ->
    assoc_nat recv_id (func_defs f) = Some (TMutList elem_ty) ->
    (* 0. Exempted strictly by `is_local_unaliased_mutlist` *)
    is_local_unaliased_mutlist f recv_id = true ∧
    (* 1. Never enters via any block parameter (function args or loop phis) *)
    (forall b' v ty, In b' f.(fn_blocks) -> In (v, ty) b'.(b_params) -> v <> recv_id) ∧
    (* 2. Unique local `OpCollectionNew` definition of `TMutList` type *)
    (exists b_def ins_def et,
       In b_def f.(fn_blocks) ∧
       In ins_def b_def.(b_code) ∧
       ins_def.(i_dst) = recv_id ∧
       ins_def.(i_op) = OpCollectionNew ∧
       ins_def.(i_ty) = TMutList et ∧
       count_instr_defs recv_id f = 1 ∧
       (forall b' ins',
          In b' f.(fn_blocks) -> In ins' b'.(b_code) ->
          ins'.(i_dst) = recv_id -> ins' = ins_def ∧ b' = b_def)) ∧
    (* 3. Every instruction use is strictly receiver-position (`ai = 0`) of a local-only op *)
    (forall b' ins' ai,
       In b' f.(fn_blocks) -> In ins' b'.(b_code) ->
       nth_error ins'.(i_args) ai = Some recv_id ->
       is_local_mutlist_allowed_use ins' ai) ∧
    (* 4. Zero escaping uses across calls, closures, stores, aggregates, builders, concurrency *)
    (forall b' ins',
       In b' f.(fn_blocks) -> In ins' b'.(b_code) ->
       In recv_id ins'.(i_args) ->
       ~ is_escaping_op ins'.(i_op)) ∧
    (* 5. Zero terminator / return / tail-call / CFG-edge escapes *)
    (forall b', In b' f.(fn_blocks) -> ~ In recv_id (term_slots b'.(b_term))) ∧
    (* 6. Non-aliasing characterization: zero CFG edge or closure-capture alias transfers *)
    (forall dst, ~ In (recv_id, dst) (func_edge_transfers f)) ∧
    (forall dst, ~ In (recv_id, dst) (func_closure_transfers f)).
Proof.
  intros Hval f b idx i recv_id elem_id elem_ty Hf Hb Hnth Hnomut Hop Hargs Hrecv.
  pose proof (fv4_ssa_typing_sound p Hval) as (_ & _ & _ & Hfns_ok).
  destruct (Hfns_ok f Hf) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hblks).
  destruct (Hblks b Hb) as (bi & def_end & stale_end & guards_end & facts_end & locks_end & Hbi & Hcode & _).
  pose proof (check_block_code_full_nth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcode Hnth) as Hstep.
  destruct (fold_left (step_instr_full_with (compute_witness_suspends p) f.(fn_name)
                         p.(p_functions) f.(fn_eff_params) (func_defs f)
                         (compute_scoped_origins f (func_defs f))
                         (compute_unlock_guards p.(p_functions) f))
                      (firstn idx b.(b_code))
                      (bi.(bi_def), bi.(bi_stale), bi.(bi_guards), bi.(bi_tags), bi.(bi_locks)))
    as [[[[def_i stale_i] guards_i] facts_i] locks_i].
  destruct Hstep as (arg_tys & Hops & Hity & _ & _).
  rewrite Hargs in Hops. simpl in Hops.
  apply bind_res_inr in Hops as (t0 & Hsc0 & Hops1).
  apply bind_res_inr in Hops1 as (ts1 & Hops2 & Hnil).
  injection Hnil as Harg_eq. subst arg_tys.
  simpl in Hops2.
  apply bind_res_inr in Hops2 as (t1 & Hsc1 & Hops3).
  injection Hops3 as Hts1. subst ts1.
  apply check_operand_spec in Hsc0 as (_ & _ & Hlk0).
  rewrite Hrecv in Hlk0. injection Hlk0 as Ht0. subst t0.
  unfold check_instr_effects_and_typing in Hity.
  apply bind_res_inr in Hity as ([] & Heff & _).
  apply check_cond_inr in Heff.
  pose proof (eff_subb_In _ _ Heff) as Heff_in.
  assert (Hlocal : is_local_unaliased_mutlist f recv_id = true).
  { unfold effective_intrinsic_effects, skip_local_mut_effect in Heff_in.
    rewrite Hop, Hargs in Heff_in.
    assert (Hmut_f : str_mem "Mut" f.(fn_effects) = false).
    { destruct (str_mem "Mut" f.(fn_effects)) eqn:Hm; [|reflexivity].
      apply str_mem_In in Hm. contradiction. }
    rewrite Hmut_f in Heff_in.
    assert (Hpush_eq : str_eqb "push" "push" = true) by (apply str_eqb_eq; reflexivity).
    rewrite Hpush_eq in Heff_in. simpl in Heff_in.
    destruct (is_local_unaliased_mutlist f recv_id) eqn:Hloc; [reflexivity|].
    exfalso. apply Hnomut. apply Heff_in.
    simpl. left; reflexivity. }
  pose proof Hlocal as Hloc_copy.
  unfold is_local_unaliased_mutlist in Hloc_copy.
  apply andb_true_iff in Hloc_copy as [Hnopar Hloc1].
  apply andb_true_iff in Hloc1 as [Hinstrs Hloc2].
  apply andb_true_iff in Hloc2 as [Hterms Hcnt].
  rewrite forallb_forall in Hnopar, Hinstrs, Hterms.
  apply Nat.eqb_eq in Hcnt.
  assert (Huse_all : forall b' ins' ai,
            In b' f.(fn_blocks) -> In ins' b'.(b_code) ->
            nth_error ins'.(i_args) ai = Some recv_id ->
            is_local_mutlist_allowed_use ins' ai).
  { intros b' ins' ai Hb' Hins' Hn'.
    pose proof (Hinstrs b' Hb') as Hbi'. rewrite forallb_forall in Hbi'.
    pose proof (Hbi' ins' Hins') as Hio.
    apply andb_true_iff in Hio as [_ Huok].
    exact (local_mutlist_use_ok_spec recv_id ins' Huok ai Hn'). }
  assert (Hterm_all : forall b', In b' f.(fn_blocks) -> ~ In recv_id (term_slots b'.(b_term))).
  { intros b' Hb' Hin.
    pose proof (Hterms b' Hb') as Htb. apply nat_mem_In in Hin.
    rewrite Hin in Htb. discriminate. }
  split_conj.
  - exact Hlocal.
  - intros b' v ty Hb' Hp Heq. subst v.
    pose proof (Hnopar b' Hb') as Hnp.
    assert (Hex : existsb (fun p0 => Nat.eqb (fst p0) recv_id) b'.(b_params) = true).
    { apply existsb_exists. exists (recv_id, ty). split; [exact Hp | apply Nat.eqb_refl]. }
    rewrite Hex in Hnp. discriminate.
  - destruct (count_instr_defs_1_unique recv_id f.(fn_blocks) Hcnt)
      as (b_def & ins_def & Hb_def & Hi_def & Hdst_def & Huniq).
    pose proof (Hinstrs b_def Hb_def) as Hbd. rewrite forallb_forall in Hbd.
    pose proof (Hbd ins_def Hi_def) as Hio.
    apply andb_true_iff in Hio as [Hdok _].
    unfold local_mutlist_def_ok in Hdok.
    rewrite Hdst_def, Nat.eqb_refl in Hdok.
    destruct ins_def.(i_op) eqn:Hdef_op; try discriminate.
    destruct ins_def.(i_ty) eqn:Hdef_ty; try discriminate.
    match type of Hdef_ty with
    | _ = TMutList ?et => exists b_def, ins_def, et
    end.
    split_conj; auto.
  - exact Huse_all.
  - intros b' ins' Hb' Hins' Hin Hesc.
    destruct (in_nth_error ins'.(i_args) recv_id Hin) as [ai Hai].
    destruct (Huse_all b' ins' ai Hb' Hins' Hai) as [_ Hops_cases].
    destruct Hops_cases as [[Ho _] | [[Ho _] | [[Ho _] | [[Ho _] | [Ho _]]]]];
      rewrite Ho in Hesc; simpl in Hesc; try exact Hesc.
    + destruct Hesc as [Hnp _]; exact (Hnp eq_refl).
    + destruct Hesc as (_ & Hnl & _); exact (Hnl eq_refl).
    + destruct Hesc as (_ & _ & Hng); exact (Hng eq_refl).
  - exact Hterm_all.
  - intros dst Hin.
    unfold func_edge_transfers in Hin.
    apply in_concat in Hin as (es & Hes_in & Hin_es).
    apply in_map_iff in Hes_in as (b' & <- & Hb').
    assert (Hadd : forall e, In (recv_id, dst)
                     (match lookup_block (fst e) f.(fn_blocks) with
                      | Some tb => combine (snd e) (map fst tb.(b_params))
                      | None => []
                      end) -> In recv_id (edge_slots e)).
    { intros e He. destruct (lookup_block (fst e) f.(fn_blocks)); [|contradiction].
      eapply in_combine_fst; exact He. }
    apply (Hterm_all b' Hb').
    destruct b'.(b_term) as [e | c e1 e2 | s cs d | r | vs | ] eqn:Ht; simpl in *; try contradiction.
    + exact (Hadd e Hin_es).
    + apply in_app_or in Hin_es as [H1 | H2]; right; apply in_or_app;
        [left; exact (Hadd e1 H1) | right; exact (Hadd e2 H2)].
    + apply in_app_or in Hin_es as [H1 | H2]; right; apply in_or_app.
      * left. apply in_concat in H1 as (es2 & Hes2 & Hrec2).
        apply in_map_iff in Hes2 as (c & <- & Hcin).
        apply in_concat. exists (edge_slots (snd c)).
        split; [apply in_map_iff; exists c; split; [reflexivity | exact Hcin] | exact (Hadd (snd c) Hrec2)].
      * right; exact (Hadd d H2).
    + exact (Hadd (f.(fn_entry), vs) Hin_es).
  - intros dst Hin.
    unfold func_closure_transfers in Hin.
    apply in_concat in Hin as (es & Hes & Hin1).
    apply in_map_iff in Hes as (b' & <- & Hb').
    apply in_concat in Hin1 as (es2 & Hes2 & Hin2).
    apply in_map_iff in Hes2 as (ins' & <- & Hins').
    destruct ins'.(i_op) eqn:Hop'; try contradiction.
    apply in_map_iff in Hin2 as (src & Hpair & Hsrc_in).
    injection Hpair as Hsrc_eq _. subst src.
    destruct (in_nth_error ins'.(i_args) recv_id Hsrc_in) as [ai Hai].
    destruct (Huse_all b' ins' ai Hb' Hins' Hai) as [_ Hcases].
    destruct Hcases as [[Ho _] | [[Ho _] | [[Ho _] | [[Ho _] | [Ho _]]]]]; congruence.
Qed.
