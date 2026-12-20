(** Strict-C11 VST 3.2beta verification of `keel_cabi_check_module`
    in `runtime/native/keel_cabi_check.c`. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.cabi_check.keel_cabi_check_clight.
Require Import KeelProofs.cabi_check.cabi_check_specs.

(* ========================================================================= *)
(* Default Instances & Pure Helper Lemmas                                    *)
(* ========================================================================= *)

Lemma Forall_Znth_ok {A : Type} `{Inhabitant A} (P : A -> Prop) (xs : list A) (i : Z) :
  Forall P xs -> 0 <= i < Zlength xs -> P (Znth i xs).
Proof.
  intros Hfa Hi. rewrite Forall_forall in Hfa. apply Hfa, Znth_In. exact Hi.
Qed.

#[export] Instance Inhabitant_schema_view : Inhabitant schema_view :=
  mkSchemaView nullval 0 0 nullval [].

#[export] Instance Inhabitant_fn_view : Inhabitant fn_view :=
  mkFnView nullval nullval 0 nullval [] 0 0.

#[export] Instance Inhabitant_const_view : Inhabitant const_view :=
  mkConstView nullval 0.

Lemma opt_out_i32_to_any out_p code :
  opt_out_i32 out_p code ⊢ opt_out_i32_any out_p.
Proof.
  unfold opt_out_i32, opt_out_i32_any.
  destruct (eq_dec out_p nullval); [entailer! | apply data_at_data_at_].
Qed.

Lemma sep_all_focus_l {A : Type} `{Inhabitant A} (P : A -> mpred) (xs : list A) (i : Z) :
  0 <= i < Zlength xs ->
  sep_all P xs ⊢ P (Znth i xs) * (sep_all P (sublist 0 i xs) * sep_all P (sublist (i + 1) (Zlength xs) xs)).
Proof.
  intros Hi. rewrite (sep_all_focus P xs i Hi). entailer!.
Qed.

Lemma sep_all_focus_r {A : Type} `{Inhabitant A} (P : A -> mpred) (xs : list A) (i : Z) :
  0 <= i < Zlength xs ->
  P (Znth i xs) * (sep_all P (sublist 0 i xs) * sep_all P (sublist (i + 1) (Zlength xs) xs)) ⊢ sep_all P xs.
Proof.
  intros Hi. rewrite (sep_all_focus P xs i Hi). entailer!.
Qed.

Definition schema_fields_tail (sh : share) (s : schema_view) : mpred :=
  if andb (Z.ltb 0 s.(sv_field_count))
          (andb (Z.leb s.(sv_field_count) CABI_MAX_FIELDS_Z) (negb (is_null_b s.(sv_fields_ptr))))
  then
    (!! (Zlength s.(sv_fields) = s.(sv_field_count) /\
         Forall is_pointer_or_null s.(sv_fields)) &&
     data_at sh (tarray (tptr tschar) s.(sv_field_count)) s.(sv_fields) s.(sv_fields_ptr)) *
    sep_all opt_weak_valid_ptr s.(sv_fields)
  else !! (s.(sv_fields) = []) && emp.

Lemma schema_fields_own_split sh s :
  schema_fields_own sh s ⊢ opt_weak_valid_ptr s.(sv_name) * schema_fields_tail sh s.
Proof. unfold schema_fields_own, schema_fields_tail. reflexivity. Qed.

Lemma schema_fields_own_join sh s :
  opt_weak_valid_ptr s.(sv_name) * schema_fields_tail sh s ⊢ schema_fields_own sh s.
Proof. unfold schema_fields_own, schema_fields_tail. reflexivity. Qed.

Definition fn_params_tail (sh : share) (f : fn_view) : mpred :=
  if andb (Z.ltb 0 f.(fv_param_count))
          (andb (Z.leb f.(fv_param_count) f.(fv_slot_count))
          (andb (Z.leb f.(fv_slot_count) CABI_MAX_SLOTS_Z)
                (negb (is_null_b f.(fv_param_slots_ptr)))))
  then
    !! (Zlength f.(fv_param_slots) = f.(fv_param_count) /\
        Forall (fun x => Int.min_signed <= x <= Int.max_signed) f.(fv_param_slots)) &&
    data_at sh (tarray tint f.(fv_param_count))
            (map (fun x => Vint (Int.repr x)) f.(fv_param_slots))
            f.(fv_param_slots_ptr)
  else !! (f.(fv_param_slots) = []) && emp.

Lemma fn_params_own_split sh f :
  fn_params_own sh f ⊢ opt_weak_valid_ptr f.(fv_name) * opt_weak_valid_ptr f.(fv_step) * fn_params_tail sh f.
Proof. unfold fn_params_own, fn_params_tail. reflexivity. Qed.

Lemma fn_params_own_join sh f :
  opt_weak_valid_ptr f.(fv_name) * opt_weak_valid_ptr f.(fv_step) * fn_params_tail sh f ⊢ fn_params_own sh f.
Proof. unfold fn_params_own, fn_params_tail. reflexivity. Qed.

Lemma sublist_cons_Znth {A : Type} `{Inhabitant A} (xs : list A) (i n : Z) :
  0 <= i < n ->
  n = Zlength xs ->
  sublist i n xs = Znth i xs :: sublist (i + 1) n xs.
Proof.
  intros Hi Hlen.
  rewrite (sublist_split i (i + 1) n xs) by lia.
  rewrite (sublist_one i (i + 1) xs) by lia.
  reflexivity.
Qed.

Lemma is_null_b_true v : is_null_b v = true -> v = nullval.
Proof.
  unfold is_null_b. destruct (eq_dec v nullval); [auto | discriminate].
Qed.

Lemma is_null_b_false v : is_null_b v = false -> v <> nullval.
Proof.
  unfold is_null_b. destruct (eq_dec v nullval); [discriminate | auto].
Qed.

Lemma is_null_b_eq_true v : v = nullval -> is_null_b v = true.
Proof.
  intros ->. unfold is_null_b. rewrite if_true by reflexivity. reflexivity.
Qed.

Lemma bool_ne_zero (b : bool) :
  Int.repr (if b then 1 else 0) <> Int.zero -> b = true.
Proof.
  destruct b; [reflexivity | intro H; exfalso; apply H; reflexivity].
Qed.

Lemma bool_eq_zero (b : bool) :
  Int.repr (if b then 1 else 0) = Int.zero -> b = false.
Proof.
  destruct b; [intro H; exfalso; exact (Int.one_not_zero H) | reflexivity].
Qed.

Ltac flag_true :=
  match goal with
  | H : Int.repr (if ?b then 1 else 0) <> Int.zero |- _ =>
      let Hf := fresh "Hf" in
      pose proof (bool_ne_zero b H) as Hf;
      unfold CABI_MAX_SPANS_Z, CABI_MAX_SCHEMAS_Z, CABI_MAX_CONSTS_Z,
             CABI_MAX_FNS_Z, CABI_MAX_SLOTS_Z, CABI_MAX_FIELDS_Z in Hf;
      rewrite Hf
  end.

Ltac fail_flag_true :=
  match goal with
  | H : (if ?b then 1 else 0) <> 0 |- _ =>
      let E := fresh "E" in destruct b eqn:E;
      [| exfalso; apply H; reflexivity]
  | H : Int.repr (if ?b then 1 else 0) <> Int.zero |- _ =>
      let E := fresh "E" in destruct b eqn:E;
      [| exfalso; apply H; reflexivity]
  end.

Ltac rw_flag_true :=
  match goal with
  | H : (if ?b then 1 else 0) <> 0 |- _ =>
      let Ht := fresh "Ht" in
      assert (Ht : b = true) by (destruct b; [reflexivity | exfalso; apply H; reflexivity]);
      rewrite Ht; clear Ht
  end.

Ltac flag_false_eq :=
  match goal with
  | H : (if ?b then 1 else 0) = 0 |- _ =>
      destruct b; [exfalso; apply (proj1 (Z.eqb_neq 1 0)); [discriminate | exact H] | reflexivity]
  | H : Int.repr (if ?b then 1 else 0) = Int.zero |- _ =>
      exact (bool_eq_zero b H)
  end.

Lemma is_null_b_eq_false v : v <> nullval -> is_null_b v = false.
Proof.
  intros Hne. unfold is_null_b. rewrite if_false by exact Hne. reflexivity.
Qed.

Lemma isptr_of_ne_null v : is_pointer_or_null v -> v <> nullval -> isptr v.
Proof.
  intros Hp Hne. destruct v; simpl in *; try contradiction; try exact I.
  subst; exfalso; apply Hne; reflexivity.
Qed.

Lemma wvp_to_tc_test_eq_null p :
  isptr p ->
  weak_valid_pointer p ⊢ denote_tc_test_eq p (Vlong (Int64.repr 0)).
Proof.
  intros Hptr.
  assert (Hp : is_pointer_or_null p) by (destruct p; simpl in *; contradiction || exact I).
  assert (Hne : p <> nullval) by (destruct p; simpl in *; contradiction || discriminate).
  pose proof (opt_weak_valid_ptr_tc_null p emp Hp) as H.
  unfold opt_weak_valid_ptr in H. rewrite (is_null_b_eq_false p Hne) in H.
  etransitivity; [apply (bi.equiv_entails_1_2 _ _ (bi.sep_emp (weak_valid_pointer p))) | exact H].
Qed.

Ltac tc_null_wvp p Hp :=
  let Heq := fresh "Heq" in
  destruct (eq_dec p nullval) as [Heq | Heq];
  [ entailer!;
    unfold Inhabitant_val in Heq;
    cbn [default_val reptype Inhabitant_val];
    rewrite Heq; entailer!
  | let Hptr := fresh "Hptr" in
    pose proof (isptr_of_ne_null p Hp Heq) as Hptr;
    entailer!;
    unfold opt_weak_valid_ptr; rewrite (is_null_b_eq_false p Heq);
    etransitivity; [| apply (wvp_to_tc_test_eq_null p Hptr)];
    let rec go :=
      first
        [ reflexivity
        | apply sepcon_weak_valid_pointer1; go
        | apply sepcon_weak_valid_pointer2; go ] in
    go ].

Ltac norm_elem_ptr ptr_var t_elem n arr i :=
  let Hp := fresh "Hp" in
  let Ha := fresh "Ha" in
  assert_PROP (isptr (field_address (tarray t_elem n) [ArraySubsc i] arr)) as Hp
    by (entailer!; auto with field_compatible);
  match goal with
  | |- context [temp ptr_var ?v] =>
      assert_PROP (v = field_address (tarray t_elem n) [ArraySubsc i] arr) as Ha
        by (entailer!;
            rewrite field_address_offset by auto with field_compatible;
            unfold sem_add_ptr_int; simpl;
            rewrite ?Ptrofs.add_zero, ?Int.signed_repr by rep_lia;
            try f_equal;
            try (apply f_equal; rep_lia));
      rewrite Ha; clear Ha
  end.

Definition elem_eq {A : Type} (x y : A) : Prop := x = y.
Lemma elem_eq_elim {A : Type} (x y : A) : elem_eq x y -> x = y.
Proof. exact (fun H => H). Qed.

Ltac fold_local :=
  repeat match goal with
  | H : elem_eq ?x ?t |- _ =>
      first [
        rewrite <- (elem_eq_elim _ _ H)
      | match goal with
        | H' : context [t] |- _ =>
            (tryif constr_eq H' H then fail else idtac);
            rewrite <- (elem_eq_elim _ _ H) in H'
        end ]
  end.

Ltac forward_rep rep :=
  forward;
  try (match goal with
       | |- (_ ⊢ _) =>
           entailer!; rewrite ?Znth_map by lia; cbn [rep fst snd]; fold_local; simpl; auto
       end);
  try (match goal with
       | |- semax _ _ _ _ _ =>
           rewrite ?Znth_map by lia; cbn [rep fst snd]; fold_local
       end).

Ltac forward_arr :=
  forward;
  try (match goal with
       | |- (_ ⊢ _) =>
           entailer!; cbn [default_val reptype Inhabitant_val];
           rewrite ?Znth_map by lia; simpl; auto
       end);
  try (match goal with
       | |- semax _ _ _ _ _ =>
           cbn [default_val reptype Inhabitant_val];
           rewrite ?Znth_map by lia
       end).

Lemma sem_cast_int_tulong_pos x :
  0 <= x <= Int.max_signed ->
  Int64.unsigned (Int64.repr x) = x.
Proof.
  intros Hx. apply Int64.unsigned_repr. rep_lia.
Qed.

Lemma sizeof_fn_le_ok x :
  0 <= x <= CABI_MAX_FNS_Z ->
  x <= Int64.max_unsigned / sizeof t_fn.
Proof.
  intros Hx. unfold CABI_MAX_FNS_Z, t_fn in *.
  change (sizeof (Tstruct _KeelFnDesc noattr)) with 40.
  change (Int64.max_unsigned / 40) with 461168601842738790.
  lia.
Qed.

Lemma sizeof_val_le_ok x :
  0 <= x <= CABI_MAX_SLOTS_Z ->
  x <= Int64.max_unsigned / sizeof (Tstruct _KeelVal noattr).
Proof.
  intros Hx. unfold CABI_MAX_SLOTS_Z in *.
  change (sizeof (Tstruct _KeelVal noattr)) with 16.
  change (Int64.max_unsigned / 16) with 1152921504606846975.
  lia.
Qed.

Lemma Z_max_consts_le_val x :
  0 <= x <= CABI_MAX_CONSTS_Z ->
  x <= Int64.max_unsigned / sizeof (Tstruct _KeelVal noattr).
Proof.
  exact (sizeof_val_le_ok x).
Qed.

(* Helper lemma to prove `cabi_check_fail` when `opt_out_i32 out_p MOD_OK` is in SEP. *)
Lemma opt_out_i32_to_any_sep out_p c R :
  opt_out_i32 out_p c * R ⊢ opt_out_i32_any out_p * R.
Proof.
  apply bi.sep_mono_l, opt_out_i32_to_any.
Qed.

Lemma check_schemas_err_neq_ok ss :
  check_schemas_err ss <> MOD_OK ->
  negb (Z.eqb (check_schemas_err ss) MOD_OK) = true.
Proof.
  intro H. apply negb_true_iff, Z.eqb_neq. exact H.
Qed.

Lemma check_fns_err_neq_ok fs :
  check_fns_err fs <> MOD_OK ->
  negb (Z.eqb (check_fns_err fs) MOD_OK) = true.
Proof.
  intro H. apply negb_true_iff, Z.eqb_neq. exact H.
Qed.

Lemma check_schema_err_nonzero_or_zero s :
  check_schema_err s = MOD_OK \/ check_schema_err s <> MOD_OK.
Proof. lia. Qed.

Lemma ptr_eq_null_bool v :
  is_pointer_or_null v ->
  (if eq_dec v nullval then true else false) = is_null_b v.
Proof. reflexivity. Qed.

(* Short-circuit helper for C boolean `x == NULL` checks *)
Ltac classify_null v H :=
  first [
    assert (v = nullval) by (destruct v; simpl in *; try contradiction; try congruence);
    try (rewrite (is_null_b_eq_true v) by assumption)
  | assert (v <> nullval) by (intro; subst v; simpl in *; congruence);
    try (rewrite (is_null_b_eq_false v) by assumption)
  ].

Ltac do_fail_return out_p code :=
  sep_apply (opt_out_i32_to_any out_p);
  forward_call (out_p, code);
  [ entailer! | forward; entailer! ].

(* ========================================================================= *)
(* Main Verification: `keel_cabi_check_module`                               *)
(* ========================================================================= *)

Lemma body_cabi_check_module :
  semax_body Vprog Gprog_cabi_check f_keel_cabi_check_module cabi_check_module_spec.
Proof.
  start_function.
  (* 0. Initialize *out_err_code = 0 if non-NULL *)
  forward_if (PROP ()
              LOCAL (temp _mod mod_p; temp _out_err_code out_p)
              SEP (opt_out_i32 out_p MOD_OK;
                   if eq_dec mod_p nullval then emp else mod_own sh mod_p m)).
  - unfold opt_out_i32_any. destruct (eq_dec out_p nullval) as [-> | Hout_ne].
    + destruct (eq_dec nullval nullval); [entailer! | exfalso; apply n; reflexivity].
    + destruct (eq_dec out_p nullval); [contradiction | entailer!].
  - unfold opt_out_i32_any, opt_out_i32.
    destruct (eq_dec out_p nullval) as [-> | Hout_ne].
    + exfalso; congruence.
    + forward. unfold opt_out_i32. destruct (eq_dec out_p nullval); [contradiction | entailer!].
  - unfold opt_out_i32_any, opt_out_i32.
    destruct (eq_dec out_p nullval) as [-> | Hout_ne].
    + forward. unfold opt_out_i32. destruct (eq_dec nullval nullval); [entailer! | exfalso; apply n; reflexivity].
    + exfalso; destruct out_p; simpl in *; try contradiction; try congruence.
  (* 1. mod == NULL *)
  - destruct (eq_dec mod_p nullval) as [-> | Hmod_ne].
    + forward_if.
      * sep_apply (opt_out_i32_to_any out_p MOD_OK).
        forward_call (out_p, MOD_ERR_NULL_MODULE).
        forward.
      * exfalso; congruence.
    + pose proof (isptr_of_ne_null mod_p H Hmod_ne).
      unfold mod_own. Intros.
      forward_if.
      * exfalso; destruct mod_p; simpl in *; try contradiction; try congruence.
      *
        (* Name pure bounds from mod_own *)
        rename H2 into Habi_r; rename H3 into Hspan_r; rename H4 into Hsc_r;
        rename H5 into Hconst_r; rename H6 into Hfn_r;
        rename H7 into Hspans_ptr; rename H8 into Hschemas_ptr;
        rename H9 into Hconsts_ptr; rename H10 into Hfns_ptr.
        (* Convenience predicate for the postcondition's unmodified mod_own *)
        assert (Hmod_pack :
          data_at sh t_mod (mod_rep m) mod_p * mod_payload_own sh m ⊢ mod_own sh mod_p m).
        { unfold mod_own. entailer!. }
        (* 2. abi_version != 1 *)
        forward.
        forward_if.
        { sep_apply (opt_out_i32_to_any out_p MOD_OK).
          forward_call (out_p, MOD_ERR_ABI_MISMATCH).
          forward. unfold check_module_err.
          replace (m.(mv_abi_version) =? CABI_ABI_VERSION_Z) with false
            by (symmetry; apply Z.eqb_neq; unfold CABI_ABI_VERSION_Z; rep_lia).
          simpl. unfold mod_own. entailer!. }
        assert (Habi_eq : m.(mv_abi_version) = CABI_ABI_VERSION_Z) by (unfold CABI_ABI_VERSION_Z; rep_lia).
        (* 3. span_count < 0 || span_count > MAX_SPANS *)
        forward.
        forward_if (temp _t'4 (Vint (Int.repr
          (if orb (Z.ltb m.(mv_span_count) 0) (Z.ltb CABI_MAX_SPANS_Z m.(mv_span_count)) then 1 else 0)))).
        { forward. entailer!.
          replace (m.(mv_span_count) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia).
          reflexivity. }
        { forward. forward. entailer!.
          replace (m.(mv_span_count) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia).
          simpl. unfold CABI_MAX_SPANS_Z.
          destruct (16777216 <? m.(mv_span_count)) eqn:Hgt.
          - apply Z.ltb_lt in Hgt. destruct (zlt 16777216 m.(mv_span_count)); [reflexivity | lia].
          - apply Z.ltb_ge in Hgt. destruct (zlt 16777216 m.(mv_span_count)); [lia | reflexivity]. }
        forward_if.
        { sep_apply (opt_out_i32_to_any out_p MOD_OK).
          forward_call (out_p, MOD_ERR_SPAN_COUNT).
          forward. unfold check_module_err.
          rewrite Habi_eq.
          replace (CABI_ABI_VERSION_Z =? CABI_ABI_VERSION_Z) with true by reflexivity. simpl.
          all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
          all: unfold mod_own; entailer!. }
        assert (Hspan_ok : orb (Z.ltb m.(mv_span_count) 0) (Z.ltb CABI_MAX_SPANS_Z m.(mv_span_count)) = false)
          by flag_false_eq.
        assert (Hspan_b : 0 <= m.(mv_span_count) <= CABI_MAX_SPANS_Z).
        { apply orb_false_iff in Hspan_ok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
        (* 4. span_count > 0 && spans == NULL *)
        forward.
        forward_if (temp _t'6 (Vint (Int.repr
          (if andb (Z.ltb 0 m.(mv_span_count)) (is_null_b m.(mv_spans_ptr)) then 1 else 0)))).
        { unfold mod_payload_own. Intros.
          forward. forward.
          - tc_null_wvp m.(mv_spans_ptr) Hspans_ptr.
          - entailer!.
            + replace (0 <? m.(mv_span_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia). simpl.
              unfold is_null_b. destruct (eq_dec m.(mv_spans_ptr) nullval) as [-> | Hne].
              * reflexivity.
              * pose proof (isptr_of_ne_null m.(mv_spans_ptr) Hspans_ptr Hne) as Hptr.
                destruct m.(mv_spans_ptr); simpl in Hptr; try contradiction.
                destruct (Ptrofs.eq i Ptrofs.zero); reflexivity.
            + unfold mod_payload_own. entailer!. }
        { forward. entailer!.
          replace (0 <? m.(mv_span_count)) with false by (symmetry; apply Z.ltb_ge; rep_lia).
          reflexivity. }
        forward_if.
        { sep_apply (opt_out_i32_to_any out_p MOD_OK).
          forward_call (out_p, MOD_ERR_NULL_SPANS).
          forward. unfold check_module_err.
          rewrite Habi_eq, Z.eqb_refl, Hspan_ok. simpl.
          all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
          all: unfold mod_own; entailer!. }
        assert (Hspans_ok : andb (Z.ltb 0 m.(mv_span_count)) (is_null_b m.(mv_spans_ptr)) = false)
          by flag_false_eq.
        (* 5. schema_count < 0 || schema_count > MAX_SCHEMAS *)
        forward.
        forward_if (temp _t'8 (Vint (Int.repr
          (if orb (Z.ltb m.(mv_schema_count) 0) (Z.ltb CABI_MAX_SCHEMAS_Z m.(mv_schema_count)) then 1 else 0)))).
        { forward. entailer!.
          replace (m.(mv_schema_count) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia).
          reflexivity. }
        { forward. forward. entailer!.
          replace (m.(mv_schema_count) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia).
          simpl. unfold CABI_MAX_SCHEMAS_Z.
          destruct (1048576 <? m.(mv_schema_count)) eqn:Hgt.
          - apply Z.ltb_lt in Hgt. destruct (zlt 1048576 m.(mv_schema_count)); [reflexivity | lia].
          - apply Z.ltb_ge in Hgt. destruct (zlt 1048576 m.(mv_schema_count)); [lia | reflexivity]. }
        forward_if.
        { sep_apply (opt_out_i32_to_any out_p MOD_OK).
          forward_call (out_p, MOD_ERR_SCHEMA_COUNT).
          forward. unfold check_module_err.
          rewrite Habi_eq, Z.eqb_refl, Hspan_ok, Hspans_ok. simpl.
          all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
          all: unfold mod_own; entailer!. }
        assert (Hsc_ok : orb (Z.ltb m.(mv_schema_count) 0) (Z.ltb CABI_MAX_SCHEMAS_Z m.(mv_schema_count)) = false)
          by flag_false_eq.
        assert (Hsc_b : 0 <= m.(mv_schema_count) <= CABI_MAX_SCHEMAS_Z).
        { apply orb_false_iff in Hsc_ok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
        (* 6. schema_count > 0 && schemas == NULL *)
        forward.
        forward_if (temp _t'10 (Vint (Int.repr
          (if andb (Z.ltb 0 m.(mv_schema_count)) (is_null_b m.(mv_schemas_ptr)) then 1 else 0)))).
        { unfold mod_payload_own, schemas_own.
          destruct (eq_dec m.(mv_schemas_ptr) nullval) as [Hsn | Hsn].
          - rewrite (is_null_b_eq_true _ Hsn). simpl. rewrite !andb_false_r. Intros.
            forward. forward.
            + entailer!. rewrite Hsn. entailer!.
            + entailer!.
              * replace (0 <? m.(mv_schema_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                rewrite (is_null_b_eq_true _ Hsn), Hsn. reflexivity.
              * unfold mod_payload_own, schemas_own.
                rewrite (is_null_b_eq_true _ Hsn). simpl. rewrite !andb_false_r. entailer!.
          - assert (Hs_cond :
              andb (Z.ltb 0 m.(mv_schema_count))
                   (andb (Z.leb m.(mv_schema_count) CABI_MAX_SCHEMAS_Z) (negb (is_null_b m.(mv_schemas_ptr)))) = true).
            { rewrite (is_null_b_eq_false _ Hsn). simpl. rewrite ?andb_true_r.
              apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
            rewrite Hs_cond. Intros.
            forward. forward.
            entailer!.
            + replace (0 <? m.(mv_schema_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
              rewrite (is_null_b_eq_false _ Hsn). simpl. rewrite ?andb_true_r.
              pose proof (isptr_of_ne_null m.(mv_schemas_ptr) Hschemas_ptr Hsn) as Hptr.
              destruct m.(mv_schemas_ptr); simpl in Hptr; try contradiction.
              destruct (Ptrofs.eq i Ptrofs.zero); reflexivity.
            + unfold mod_payload_own, schemas_own. rewrite Hs_cond. entailer!. }
        { forward. entailer!.
          replace (0 <? m.(mv_schema_count)) with false by (symmetry; apply Z.ltb_ge; rep_lia).
          reflexivity. }
        forward_if.
        { sep_apply (opt_out_i32_to_any out_p MOD_OK).
          forward_call (out_p, MOD_ERR_NULL_SCHEMAS).
          forward. unfold check_module_err.
          rewrite Habi_eq, Z.eqb_refl, Hspan_ok, Hspans_ok, Hsc_ok. simpl.
          all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
          all: unfold mod_own; entailer!. }
        assert (Hschemas_ok : andb (Z.ltb 0 m.(mv_schema_count)) (is_null_b m.(mv_schemas_ptr)) = false)
          by flag_false_eq.
        (* Common prefix simplification for check_module_err after step 6 *)
        assert (Hmod_prefix1 :
          check_module_err m =
            let e_sc := check_schemas_err m.(mv_schemas) in
            if negb (Z.eqb e_sc MOD_OK) then e_sc
            else if orb (Z.ltb m.(mv_fn_count) 0) (Z.ltb CABI_MAX_FNS_Z m.(mv_fn_count))
                 then MOD_ERR_FN_COUNT
            else if andb (Z.ltb 0 m.(mv_fn_count)) (is_null_b m.(mv_fns_ptr))
                 then MOD_ERR_NULL_FNS
            else
              let e_fn := check_fns_err m.(mv_fns) in
              if negb (Z.eqb e_fn MOD_OK) then e_fn
              else if orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count))
                   then MOD_ERR_CONST_COUNT
              else if andb (Z.ltb 0 m.(mv_const_count)) (is_null_b m.(mv_consts_ptr))
                   then MOD_ERR_NULL_CONSTS
              else check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts)).
        { unfold check_module_err. rewrite Habi_eq, Z.eqb_refl, Hspan_ok, Hspans_ok, Hsc_ok, Hschemas_ok. reflexivity. }
        (* 7. Schemas loop *)
        forward.
        assert_PROP (Zlength m.(mv_schemas) = m.(mv_schema_count)) as Hsc_len_all.
        { unfold mod_payload_own, schemas_own.
          destruct (andb (0 <? m.(mv_schema_count))
                         (andb (m.(mv_schema_count) <=? CABI_MAX_SCHEMAS_Z) (negb (is_null_b m.(mv_schemas_ptr))))) eqn:E;
            entailer!.
          destruct (Z.eq_dec m.(mv_schema_count) 0) as [Hz | Hnz]; [rewrite Hz, H9; reflexivity |].
          exfalso. apply andb_false_iff in Hschemas_ok as [Hlt | Hnn]; [apply Z.ltb_ge in Hlt; lia |].
          rewrite Hnn in E. simpl in E. rewrite ?andb_true_r in E.
          apply andb_false_iff in E as [Ha | Hb]; [apply Z.ltb_ge in Ha | apply Z.leb_gt in Hb]; lia. }
        forward_loop
          (EX i : Z,
            PROP (0 <= i <= m.(mv_schema_count);
                  check_schemas_err m.(mv_schemas) =
                    check_schemas_err (sublist i (Zlength m.(mv_schemas)) m.(mv_schemas)))
            LOCAL (temp _i (Vint (Int.repr i));
                   temp _mod mod_p;
                   temp _out_err_code out_p)
            SEP (opt_out_i32 out_p MOD_OK;
                 data_at sh t_mod (mod_rep m) mod_p;
                 mod_payload_own sh m))
          break:
          (PROP (check_schemas_err m.(mv_schemas) = MOD_OK)
           LOCAL (temp _mod mod_p;
                  temp _out_err_code out_p)
           SEP (opt_out_i32 out_p MOD_OK;
                data_at sh t_mod (mod_rep m) mod_p;
                mod_payload_own sh m)).
        -- Exists 0. entailer!. rewrite sublist_same by lia. reflexivity.
        -- Intros i. forward.
           forward_if.
           { (* Schemas loop body: 0 <= i < m.(mv_schema_count) *)
             assert (Hi_sc : 0 <= i < m.(mv_schema_count)) by rep_lia.
             assert (Hsc_nonnull : is_null_b m.(mv_schemas_ptr) = false).
             { apply andb_false_iff in Hschemas_ok as [Hlt | Hnn]; [exfalso; apply Z.ltb_ge in Hlt; lia | exact Hnn]. }
             assert (Hsc_cond :
               andb (Z.ltb 0 m.(mv_schema_count))
                    (andb (Z.leb m.(mv_schema_count) CABI_MAX_SCHEMAS_Z) (negb (is_null_b m.(mv_schemas_ptr)))) = true).
             { rewrite Hsc_nonnull. simpl. rewrite ?andb_true_r. apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
             unfold mod_payload_own. unfold schemas_own. rewrite Hsc_cond.
             Intros.
             match goal with Hfa : Forall _ m.(mv_schemas) |- _ =>
               remember (Znth i m.(mv_schemas)) as s eqn:Hs_eq;
               change (s = Znth i m.(mv_schemas)) with (elem_eq s (Znth i m.(mv_schemas))) in Hs_eq;
               pose proof (Forall_Znth_ok _ m.(mv_schemas) i Hfa ltac:(lia))
                 as [Hs_name [Hs_fptr [Hs_kind_r Hs_fc_r]]];
               fold_local
             end.
             assert (Hsub_sc : sublist i (Zlength m.(mv_schemas)) m.(mv_schemas) =
                               s :: sublist (i + 1) (Zlength m.(mv_schemas)) m.(mv_schemas)).
             { rewrite (elem_eq_elim _ _ Hs_eq). apply sublist_cons_Znth; lia. }
             forward. forward.
             (* Read s->name *)
             norm_elem_ptr _sc t_schema m.(mv_schema_count) m.(mv_schemas_ptr) i.
             forward_rep schema_rep.
             sep_apply (sep_all_focus_l (schema_fields_own sh) m.(mv_schemas) i ltac:(lia)).
             rewrite <- (elem_eq_elim _ _ Hs_eq). sep_apply (schema_fields_own_split sh s). Intros.
             assert (Hsc_rest :
               opt_weak_valid_ptr s.(sv_name) * schema_fields_tail sh s *
               (sep_all (schema_fields_own sh) (sublist 0 i m.(mv_schemas)) *
                sep_all (schema_fields_own sh) (sublist (i + 1) (Zlength m.(mv_schemas)) m.(mv_schemas)))
               ⊢ sep_all (schema_fields_own sh) m.(mv_schemas)).
             { etransitivity; [| apply (sep_all_focus_r (schema_fields_own sh) m.(mv_schemas) i ltac:(lia))].
               rewrite <- (elem_eq_elim _ _ Hs_eq). apply bi.sep_mono_l, schema_fields_own_join. }
             forward_if.
             - tc_null_wvp s.(sv_name) Hs_name.
             - sep_apply (opt_out_i32_to_any out_p MOD_OK).
               forward_call (out_p, MOD_ERR_SCHEMA_NAME).
               forward. rewrite Hmod_prefix1.
               match goal with He : check_schemas_err m.(mv_schemas) = _ |- _ => rewrite He end.
               rewrite Hsub_sc. simpl. unfold check_schema_err.
               assert (Hs_nnull : is_null_b s.(sv_name) = true).
               { apply is_null_b_eq_true. destruct s.(sv_name); simpl in *; try contradiction; try congruence. }
               rewrite Hs_nnull. simpl.
               unfold mod_own, mod_payload_own, schemas_own. rewrite Hsc_cond.
               sep_apply Hsc_rest. entailer!.
             - assert (Hs_nok : is_null_b s.(sv_name) = false).
               { apply is_null_b_eq_false. intro Heq; subst; rewrite Heq in *; simpl in *; congruence. }
               (* Restore schema_fields_own sh s cleanly after s->name check *)
               sep_apply Hsc_rest.
               (* Read s->kind *)
               forward_rep schema_rep.
               forward_if (temp _t'13 (Vint (Int.repr
                 (if orb (Z.ltb s.(sv_kind) 0) (Z.ltb 2 s.(sv_kind)) then 1 else 0)))).
               + forward. entailer!.
                 replace (s.(sv_kind) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity.
               + forward_rep schema_rep.
                 forward. entailer!.
                 replace (s.(sv_kind) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
                 destruct (2 <? s.(sv_kind)) eqn:Hgt.
                 * apply Z.ltb_lt in Hgt. destruct (zlt 2 s.(sv_kind)); [reflexivity | lia].
                 * apply Z.ltb_ge in Hgt. destruct (zlt 2 s.(sv_kind)); [lia | reflexivity].
               + forward_if.
                 * sep_apply (opt_out_i32_to_any out_p MOD_OK).
                   forward_call (out_p, MOD_ERR_SCHEMA_KIND).
                   forward. rewrite Hmod_prefix1.
                   match goal with He : check_schemas_err m.(mv_schemas) = _ |- _ => rewrite He end.
                   rewrite Hsub_sc. simpl. unfold check_schema_err. rewrite Hs_nok. simpl.
                   all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                   all: unfold mod_own, mod_payload_own, schemas_own; rewrite Hsc_cond; entailer!.
                 * assert (Hs_kok : orb (Z.ltb s.(sv_kind) 0) (Z.ltb 2 s.(sv_kind)) = false) by flag_false_eq.
                   (* Read s->field_count *)
                   forward_rep schema_rep.
                   forward_if (temp _t'15 (Vint (Int.repr
                     (if orb (Z.ltb s.(sv_field_count) 0) (Z.ltb CABI_MAX_FIELDS_Z s.(sv_field_count)) then 1 else 0)))).
                   -- forward. entailer!.
                      replace (s.(sv_field_count) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity.
                   -- forward_rep schema_rep.
                      forward. entailer!.
                      replace (s.(sv_field_count) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
                      unfold CABI_MAX_FIELDS_Z.
                      destruct (65536 <? s.(sv_field_count)) eqn:Hgt.
                      ++ apply Z.ltb_lt in Hgt. destruct (zlt 65536 s.(sv_field_count)); [reflexivity | lia].
                      ++ apply Z.ltb_ge in Hgt. destruct (zlt 65536 s.(sv_field_count)); [lia | reflexivity].
                   -- forward_if.
                      ++ sep_apply (opt_out_i32_to_any out_p MOD_OK).
                         forward_call (out_p, MOD_ERR_FIELD_COUNT).
                         forward. rewrite Hmod_prefix1.
                         match goal with He : check_schemas_err m.(mv_schemas) = _ |- _ => rewrite He end.
                         rewrite Hsub_sc. simpl. unfold check_schema_err. rewrite Hs_nok, Hs_kok. simpl.
                         all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                         all: unfold mod_own, mod_payload_own, schemas_own; rewrite Hsc_cond; entailer!.
                      ++ assert (Hs_fcok : orb (Z.ltb s.(sv_field_count) 0) (Z.ltb CABI_MAX_FIELDS_Z s.(sv_field_count)) = false)
                           by flag_false_eq.
                         assert (Hs_fc_b : 0 <= s.(sv_field_count) <= CABI_MAX_FIELDS_Z).
                         { apply orb_false_iff in Hs_fcok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
                         (* Check field_count > 0 *)
                         forward_rep schema_rep.
                         forward_if (PROP (check_schema_err s = MOD_OK)
                                     LOCAL (temp _i (Vint (Int.repr i));
                                            temp _mod mod_p;
                                            temp _out_err_code out_p)
                                     SEP (opt_out_i32 out_p MOD_OK;
                                          data_at sh t_mod (mod_rep m) mod_p;
                                          opt_weak_valid_ptr m.(mv_spans_ptr);
                                          data_at sh (tarray t_schema m.(mv_schema_count)) (map schema_rep m.(mv_schemas)) m.(mv_schemas_ptr);
                                          sep_all (schema_fields_own sh) m.(mv_schemas);
                                          fns_own sh m;
                                          consts_own sh m)).
                         ** (* field_count > 0 *)
                            forward_rep schema_rep.
                            sep_apply (sep_all_focus_l (schema_fields_own sh) m.(mv_schemas) i ltac:(lia)).
                            rewrite <- (elem_eq_elim _ _ Hs_eq). unfold schema_fields_own at 1.
                            destruct (eq_dec s.(sv_fields_ptr) nullval) as [Hfpn | Hfpn].
                            --- rewrite (is_null_b_eq_true _ Hfpn), Hfpn. simpl. rewrite !andb_false_r. Intros.
                                forward_if.
                                +++ sep_apply (opt_out_i32_to_any out_p MOD_OK).
                                    forward_call (out_p, MOD_ERR_NULL_FIELDS).
                                    forward. rewrite Hmod_prefix1.
                                    match goal with He : check_schemas_err m.(mv_schemas) = _ |- _ => rewrite He end.
                                    rewrite Hsub_sc. simpl. unfold check_schema_err. rewrite Hs_nok, Hs_kok, Hs_fcok. simpl.
                                    replace (0 <? s.(sv_field_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                                    rewrite (is_null_b_eq_true _ Hfpn). simpl.
                                    assert (Hback :
                                      opt_weak_valid_ptr s.(sv_name) *
                                      (sep_all (schema_fields_own sh) (sublist 0 i m.(mv_schemas)) *
                                       sep_all (schema_fields_own sh) (sublist (i + 1) (Zlength m.(mv_schemas)) m.(mv_schemas)))
                                      ⊢ sep_all (schema_fields_own sh) m.(mv_schemas)).
                                    { etransitivity; [| apply (sep_all_focus_r (schema_fields_own sh) m.(mv_schemas) i ltac:(lia))].
                                      rewrite <- (elem_eq_elim _ _ Hs_eq). apply bi.sep_mono_l. unfold schema_fields_own.
                                      rewrite (is_null_b_eq_true _ Hfpn); simpl; rewrite !andb_false_r; entailer!. }
                                    unfold mod_own, mod_payload_own, schemas_own. rewrite Hsc_cond.
                                    sep_apply Hback. entailer!.
                                +++ exfalso; congruence.
                            --- assert (Hs_fpok : is_null_b s.(sv_fields_ptr) = false) by (apply is_null_b_eq_false; exact Hfpn).
                                assert (Hs_fields_cond :
                                  andb (Z.ltb 0 s.(sv_field_count))
                                       (andb (Z.leb s.(sv_field_count) CABI_MAX_FIELDS_Z) (negb (is_null_b s.(sv_fields_ptr)))) = true).
                                { rewrite Hs_fpok. simpl. rewrite ?andb_true_r.
                                  apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
                                rewrite Hs_fields_cond. Intros.
                                match goal with H1 : Zlength s.(sv_fields) = s.(sv_field_count), H2 : Forall _ s.(sv_fields) |- _ =>
                                  rename H1 into Hfzl; rename H2 into Hffa
                                end.
                                forward_if;
                                [ exfalso; pose proof (isptr_of_ne_null s.(sv_fields_ptr) Hs_fptr Hfpn);
                                  destruct s.(sv_fields_ptr); simpl in *; try contradiction; try congruence
                                | forward;
                                  forward_loop
                                    (EX j : Z,
                                      PROP (0 <= j <= s.(sv_field_count);
                                            check_ptr_list s.(sv_fields) MOD_ERR_FIELD_NAME =
                                              check_ptr_list (sublist j (Zlength s.(sv_fields)) s.(sv_fields)) MOD_ERR_FIELD_NAME)
                                      LOCAL (temp _j (Vint (Int.repr j));
                                             temp _sc (field_address (tarray t_schema m.(mv_schema_count)) [ArraySubsc i] m.(mv_schemas_ptr));
                                             temp _i (Vint (Int.repr i));
                                             temp _mod mod_p;
                                             temp _out_err_code out_p)
                                      SEP (opt_out_i32 out_p MOD_OK;
                                           data_at sh t_mod (mod_rep m) mod_p;
                                           opt_weak_valid_ptr m.(mv_spans_ptr);
                                           data_at sh (tarray t_schema m.(mv_schema_count)) (map schema_rep m.(mv_schemas)) m.(mv_schemas_ptr);
                                           opt_weak_valid_ptr s.(sv_name);
                                           data_at sh (tarray (tptr tschar) s.(sv_field_count)) s.(sv_fields) s.(sv_fields_ptr);
                                           sep_all opt_weak_valid_ptr s.(sv_fields);
                                           sep_all (schema_fields_own sh) (sublist 0 i m.(mv_schemas));
                                           sep_all (schema_fields_own sh) (sublist (i + 1) (Zlength m.(mv_schemas)) m.(mv_schemas));
                                           fns_own sh m;
                                           consts_own sh m))
                                    break:
                                    (PROP (check_ptr_list s.(sv_fields) MOD_ERR_FIELD_NAME = MOD_OK)
                                     LOCAL (temp _sc (field_address (tarray t_schema m.(mv_schema_count)) [ArraySubsc i] m.(mv_schemas_ptr));
                                            temp _i (Vint (Int.repr i));
                                            temp _mod mod_p;
                                            temp _out_err_code out_p)
                                     SEP (opt_out_i32 out_p MOD_OK;
                                          data_at sh t_mod (mod_rep m) mod_p;
                                          opt_weak_valid_ptr m.(mv_spans_ptr);
                                          data_at sh (tarray t_schema m.(mv_schema_count)) (map schema_rep m.(mv_schemas)) m.(mv_schemas_ptr);
                                          opt_weak_valid_ptr s.(sv_name);
                                          data_at sh (tarray (tptr tschar) s.(sv_field_count)) s.(sv_fields) s.(sv_fields_ptr);
                                          sep_all opt_weak_valid_ptr s.(sv_fields);
                                          sep_all (schema_fields_own sh) (sublist 0 i m.(mv_schemas));
                                          sep_all (schema_fields_own sh) (sublist (i + 1) (Zlength m.(mv_schemas)) m.(mv_schemas));
                                          fns_own sh m;
                                          consts_own sh m)) ].
                                +++ Exists 0. entailer!. rewrite sublist_same by lia. reflexivity.
                                +++ Intros j. forward_rep schema_rep.
                                    forward_if.
                                    *** assert (Hj_r : 0 <= j < s.(sv_field_count)) by rep_lia.
                                        pose proof (Forall_Znth_ok _ s.(sv_fields) j Hffa ltac:(lia)) as Hfj_p.
                                        assert (Hsub_f : sublist j (Zlength s.(sv_fields)) s.(sv_fields) =
                                                         Znth j s.(sv_fields) :: sublist (j + 1) (Zlength s.(sv_fields)) s.(sv_fields)).
                                        { apply sublist_cons_Znth; lia. }
                                        forward_rep schema_rep.
                                        forward_arr.
                                        sep_apply (sep_all_focus_l opt_weak_valid_ptr s.(sv_fields) j ltac:(lia)). Intros.
                                        assert (Hfv_rest :
                                          opt_weak_valid_ptr (Znth j s.(sv_fields)) *
                                          (sep_all opt_weak_valid_ptr (sublist 0 j s.(sv_fields)) *
                                           sep_all opt_weak_valid_ptr (sublist (j + 1) (Zlength s.(sv_fields)) s.(sv_fields)))
                                          ⊢ sep_all opt_weak_valid_ptr s.(sv_fields)).
                                        { apply sep_all_focus_r; lia. }
                                        forward_if.
                                        ---- tc_null_wvp (Znth j s.(sv_fields)) Hfj_p.
                                        ---- sep_apply (opt_out_i32_to_any out_p MOD_OK).
                                             forward_call (out_p, MOD_ERR_FIELD_NAME).
                                             forward. rewrite Hmod_prefix1.
                                             match goal with He : check_schemas_err m.(mv_schemas) = _ |- _ => rewrite He end.
                                             rewrite Hsub_sc. simpl. unfold check_schema_err.
                                             rewrite Hs_nok, Hs_kok, Hs_fcok. simpl.
                                             replace (0 <? s.(sv_field_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                                             rewrite Hs_fpok.
                                             match goal with Hcp : check_ptr_list s.(sv_fields) _ = _ |- _ => rewrite Hcp end.
                                             rewrite Hsub_f. simpl.
                                             assert (Hfj_n : is_null_b (Znth j s.(sv_fields)) = true).
                                             { apply is_null_b_eq_true. destruct (Znth j s.(sv_fields)); simpl in *; try contradiction; try congruence. }
                                             rewrite Hfj_n. simpl.
                                             sep_apply Hfv_rest.
                                             assert (Hback :
                                               (opt_weak_valid_ptr s.(sv_name) *
                                                data_at sh (tarray (tptr tschar) s.(sv_field_count)) s.(sv_fields) s.(sv_fields_ptr) *
                                                sep_all opt_weak_valid_ptr s.(sv_fields)) *
                                               (sep_all (schema_fields_own sh) (sublist 0 i m.(mv_schemas)) *
                                                sep_all (schema_fields_own sh) (sublist (i + 1) (Zlength m.(mv_schemas)) m.(mv_schemas)))
                                               ⊢ sep_all (schema_fields_own sh) m.(mv_schemas)).
                                             { etransitivity; [| apply (sep_all_focus_r (schema_fields_own sh) m.(mv_schemas) i ltac:(lia))].
                                               rewrite <- (elem_eq_elim _ _ Hs_eq). apply bi.sep_mono_l. unfold schema_fields_own.
                                               rewrite Hs_fields_cond; entailer!. }
                                             unfold mod_own, mod_payload_own, schemas_own. rewrite Hsc_cond.
                                             sep_apply Hback. entailer!.
                                        ---- assert (Hfj_ok : is_null_b (Znth j s.(sv_fields)) = false).
                                             { apply is_null_b_eq_false. intro Heq; unfold Inhabitant_val in *; rewrite Heq in *; simpl in *; congruence. }
                                             sep_apply Hfv_rest.
                                             forward. Exists (j + 1). entailer!.
                                             match goal with Hcp : check_ptr_list s.(sv_fields) _ = _ |- _ => rewrite Hcp end.
                                             rewrite Hsub_f. simpl. rewrite Hfj_ok. reflexivity.
                                    *** forward. entailer!.
                                        assert (Hj_end : j = s.(sv_field_count)) by rep_lia.
                                        match goal with Hcp : check_ptr_list s.(sv_fields) _ = _ |- _ =>
                                          rewrite Hcp, Hj_end, <- Hfzl, sublist_nil; reflexivity end.
                                +++ assert (Hback :
                                      (opt_weak_valid_ptr s.(sv_name) *
                                       data_at sh (tarray (tptr tschar) s.(sv_field_count)) s.(sv_fields) s.(sv_fields_ptr) *
                                       sep_all opt_weak_valid_ptr s.(sv_fields)) *
                                      (sep_all (schema_fields_own sh) (sublist 0 i m.(mv_schemas)) *
                                       sep_all (schema_fields_own sh) (sublist (i + 1) (Zlength m.(mv_schemas)) m.(mv_schemas)))
                                      ⊢ sep_all (schema_fields_own sh) m.(mv_schemas)).
                                    { etransitivity; [| apply (sep_all_focus_r (schema_fields_own sh) m.(mv_schemas) i ltac:(lia))].
                                      rewrite <- (elem_eq_elim _ _ Hs_eq). apply bi.sep_mono_l. unfold schema_fields_own.
                                      rewrite Hs_fields_cond; entailer!. }
                                    sep_apply Hback. entailer!.
                                    unfold check_schema_err. rewrite Hs_nok, Hs_kok, Hs_fcok. simpl.
                                    replace (0 <? s.(sv_field_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                                    rewrite Hs_fpok. assumption.
                         ** (* field_count == 0 *)
                            forward. entailer!.
                            unfold check_schema_err. rewrite Hs_nok, Hs_kok, Hs_fcok. simpl.
                            replace (0 <? s.(sv_field_count)) with false by (symmetry; apply Z.ltb_ge; rep_lia).
                            reflexivity.
                         ** (* End of schema loop iteration *)
                            forward. Exists (i + 1). entailer!.
                            --- match goal with He : check_schemas_err m.(mv_schemas) = _ |- _ => rewrite He end.
                                rewrite Hsub_sc. simpl.
                                match goal with Hok : check_schema_err s = MOD_OK |- _ => rewrite Hok; reflexivity end.
                            --- unfold mod_payload_own, schemas_own. rewrite Hsc_cond. entailer!. }
           { (* Break: i = schema_count *)
             forward. entailer!.
             assert (Hi_sc_end : i = m.(mv_schema_count)) by rep_lia.
             match goal with He : check_schemas_err m.(mv_schemas) = _ |- _ =>
               rewrite He, Hi_sc_end, <- Hsc_len_all, sublist_nil; reflexivity end. }
        -- (* After schemas loop: check_schemas_err == MOD_OK *)
           Intros.
           match goal with Hsc_all_ok : check_schemas_err m.(mv_schemas) = MOD_OK |- _ =>
           assert (Hmod_prefix2 :
             check_module_err m =
               if orb (Z.ltb m.(mv_fn_count) 0) (Z.ltb CABI_MAX_FNS_Z m.(mv_fn_count))
               then MOD_ERR_FN_COUNT
               else if andb (Z.ltb 0 m.(mv_fn_count)) (is_null_b m.(mv_fns_ptr))
                    then MOD_ERR_NULL_FNS
               else
                 let e_fn := check_fns_err m.(mv_fns) in
                 if negb (Z.eqb e_fn MOD_OK) then e_fn
                 else if orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count))
                      then MOD_ERR_CONST_COUNT
                 else if andb (Z.ltb 0 m.(mv_const_count)) (is_null_b m.(mv_consts_ptr))
                      then MOD_ERR_NULL_CONSTS
                 else check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts))
           by (rewrite Hmod_prefix1, Hsc_all_ok; reflexivity) end.
           clear Hsc_len_all.
           (* 8. fn_count < 0 || fn_count > MAX_FNS *)
           forward.
           forward_if (temp _t'19 (Vint (Int.repr
             (if orb (Z.ltb m.(mv_fn_count) 0) (Z.ltb CABI_MAX_FNS_Z m.(mv_fn_count)) then 1 else 0)))).
           { forward. entailer!.
             replace (m.(mv_fn_count) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity. }
           { forward. forward. entailer!.
             replace (m.(mv_fn_count) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
             unfold CABI_MAX_FNS_Z.
             destruct (1048576 <? m.(mv_fn_count)) eqn:Hgt.
             - apply Z.ltb_lt in Hgt. destruct (zlt 1048576 m.(mv_fn_count)); [reflexivity | lia].
             - apply Z.ltb_ge in Hgt. destruct (zlt 1048576 m.(mv_fn_count)); [lia | reflexivity]. }
           forward_if.
           { sep_apply (opt_out_i32_to_any out_p MOD_OK).
             forward_call (out_p, MOD_ERR_FN_COUNT).
             forward. rewrite Hmod_prefix2.
             all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
             all: unfold mod_own; entailer!. }
           assert (Hfn_ok : orb (Z.ltb m.(mv_fn_count) 0) (Z.ltb CABI_MAX_FNS_Z m.(mv_fn_count)) = false)
             by flag_false_eq.
           assert (Hfn_b : 0 <= m.(mv_fn_count) <= CABI_MAX_FNS_Z).
           { apply orb_false_iff in Hfn_ok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
           (* 9. fn_count > 0 && fns == NULL *)
           forward.
           forward_if (temp _t'21 (Vint (Int.repr
             (if andb (Z.ltb 0 m.(mv_fn_count)) (is_null_b m.(mv_fns_ptr)) then 1 else 0)))).
           { unfold mod_payload_own, fns_own.
             destruct (eq_dec m.(mv_fns_ptr) nullval) as [Hfn | Hfn].
             - rewrite (is_null_b_eq_true _ Hfn). simpl. rewrite !andb_false_r. Intros.
               forward. forward.
               + entailer!. rewrite Hfn. entailer!.
               + entailer!.
                 * replace (0 <? m.(mv_fn_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                   rewrite (is_null_b_eq_true _ Hfn), Hfn. reflexivity.
                 * unfold mod_payload_own, fns_own.
                   rewrite (is_null_b_eq_true _ Hfn). simpl. rewrite !andb_false_r. entailer!.
             - assert (Hf_cond :
                 andb (Z.ltb 0 m.(mv_fn_count))
                      (andb (Z.leb m.(mv_fn_count) CABI_MAX_FNS_Z) (negb (is_null_b m.(mv_fns_ptr)))) = true).
               { rewrite (is_null_b_eq_false _ Hfn). simpl. rewrite ?andb_true_r.
                 apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
               rewrite Hf_cond. Intros.
               forward. forward.
               entailer!.
               + replace (0 <? m.(mv_fn_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                 rewrite (is_null_b_eq_false _ Hfn). simpl. rewrite ?andb_true_r.
                 pose proof (isptr_of_ne_null m.(mv_fns_ptr) Hfns_ptr Hfn) as Hptr.
                 destruct m.(mv_fns_ptr); simpl in Hptr; try contradiction.
                 destruct (Ptrofs.eq i Ptrofs.zero); reflexivity.
               + unfold mod_payload_own, fns_own. rewrite Hf_cond. entailer!. }
           { forward. entailer!.
             replace (0 <? m.(mv_fn_count)) with false by (symmetry; apply Z.ltb_ge; rep_lia). reflexivity. }
           forward_if.
           { sep_apply (opt_out_i32_to_any out_p MOD_OK).
             forward_call (out_p, MOD_ERR_NULL_FNS).
             forward. rewrite Hmod_prefix2, Hfn_ok.
             all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
             all: unfold mod_own; entailer!. }
           assert (Hfns_ok : andb (Z.ltb 0 m.(mv_fn_count)) (is_null_b m.(mv_fns_ptr)) = false)
             by flag_false_eq.
           (* 10. Dead overflow guard: (size_t)fn_count > SIZE_MAX / sizeof(KeelFnDesc) *)
           forward.
           forward_if.
           { exfalso.
             unfold Int64.ltu, Int64.divu in *.
             replace (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned in * by reflexivity.
             replace (Int64.unsigned (Int64.repr 40)) with 40 in * by reflexivity.
             replace (Int64.max_unsigned / 40) with 461168601842738790 in * by reflexivity.
             rewrite ?Int.signed_repr in * by (unfold CABI_MAX_FNS_Z in *; rep_lia).
             rewrite !Int64.unsigned_repr in * by (unfold CABI_MAX_FNS_Z in *; rep_lia).
             unfold CABI_MAX_FNS_Z in *; rep_lia. }
           assert (Hmod_prefix2b :
             check_module_err m =
               let e_fn := check_fns_err m.(mv_fns) in
               if negb (Z.eqb e_fn MOD_OK) then e_fn
               else if orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count))
                    then MOD_ERR_CONST_COUNT
               else if andb (Z.ltb 0 m.(mv_const_count)) (is_null_b m.(mv_consts_ptr))
                    then MOD_ERR_NULL_CONSTS
               else check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts)).
           { rewrite Hmod_prefix2, Hfn_ok, Hfns_ok. reflexivity. }
           (* 11. Functions loop *)
           forward.
           assert_PROP (Zlength m.(mv_fns) = m.(mv_fn_count)) as Hfn_len_all.
           { unfold mod_payload_own, fns_own.
             destruct (andb (0 <? m.(mv_fn_count))
                            (andb (m.(mv_fn_count) <=? CABI_MAX_FNS_Z) (negb (is_null_b m.(mv_fns_ptr))))) eqn:E;
               entailer!.
             destruct (Z.eq_dec m.(mv_fn_count) 0) as [Hz | Hnz];
               [match goal with Hn : m.(mv_fns) = [] |- _ => rewrite Hz, Hn; reflexivity end |].
             exfalso. apply andb_false_iff in Hfns_ok as [Hlt | Hnn]; [apply Z.ltb_ge in Hlt; lia |].
             rewrite Hnn in E. simpl in E. rewrite ?andb_true_r in E.
             apply andb_false_iff in E as [Ha | Hb]; [apply Z.ltb_ge in Ha | apply Z.leb_gt in Hb]; lia. }
           forward_loop
             (EX i : Z,
               PROP (0 <= i <= m.(mv_fn_count);
                     check_fns_err m.(mv_fns) =
                       check_fns_err (sublist i (Zlength m.(mv_fns)) m.(mv_fns)))
               LOCAL (temp _i (Vint (Int.repr i));
                      temp _mod mod_p;
                      temp _out_err_code out_p)
               SEP (opt_out_i32 out_p MOD_OK;
                    data_at sh t_mod (mod_rep m) mod_p;
                    mod_payload_own sh m))
             break:
             (PROP (check_fns_err m.(mv_fns) = MOD_OK)
              LOCAL (temp _mod mod_p;
                     temp _out_err_code out_p)
              SEP (opt_out_i32 out_p MOD_OK;
                   data_at sh t_mod (mod_rep m) mod_p;
                   mod_payload_own sh m)).
           ++ Exists 0. entailer!. rewrite sublist_same by lia. reflexivity.
           ++ Intros i. forward.
              forward_if.
              { (* Functions loop body: 0 <= i < m.(mv_fn_count) *)
                assert (Hi_fn : 0 <= i < m.(mv_fn_count)) by rep_lia.
                assert (Hfn_nonnull : is_null_b m.(mv_fns_ptr) = false).
                { apply andb_false_iff in Hfns_ok as [Hlt | Hnn]; [exfalso; apply Z.ltb_ge in Hlt; lia | exact Hnn]. }
                assert (Hfn_cond :
                  andb (Z.ltb 0 m.(mv_fn_count))
                       (andb (Z.leb m.(mv_fn_count) CABI_MAX_FNS_Z) (negb (is_null_b m.(mv_fns_ptr)))) = true).
                { rewrite Hfn_nonnull. simpl. rewrite ?andb_true_r. apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
                unfold mod_payload_own. unfold fns_own. rewrite Hfn_cond.
                Intros.
                match goal with Hfa : Forall _ m.(mv_fns) |- _ =>
                  remember (Znth i m.(mv_fns)) as f eqn:Hf_eq;
                  change (f = Znth i m.(mv_fns)) with (elem_eq f (Znth i m.(mv_fns))) in Hf_eq;
                  pose proof (Forall_Znth_ok _ m.(mv_fns) i Hfa ltac:(lia))
                    as [Hf_name [Hf_step [Hf_pptr [Hf_pc_r [Hf_sc_r Hf_epc_r]]]]];
                  fold_local
                end.
                assert (Hsub_fn : sublist i (Zlength m.(mv_fns)) m.(mv_fns) =
                                  f :: sublist (i + 1) (Zlength m.(mv_fns)) m.(mv_fns)).
                { rewrite (elem_eq_elim _ _ Hf_eq). apply sublist_cons_Znth; lia. }
                forward. forward.
                norm_elem_ptr _fd t_fn m.(mv_fn_count) m.(mv_fns_ptr) i.
                (* fd->name == NULL || fd->step == NULL *)
                sep_apply (sep_all_focus_l (fn_params_own sh) m.(mv_fns) i ltac:(lia)).
                rewrite <- (elem_eq_elim _ _ Hf_eq). sep_apply (fn_params_own_split sh f). Intros.
                assert (Hfn_p_rest :
                  opt_weak_valid_ptr f.(fv_name) * opt_weak_valid_ptr f.(fv_step) * fn_params_tail sh f *
                  (sep_all (fn_params_own sh) (sublist 0 i m.(mv_fns)) *
                   sep_all (fn_params_own sh) (sublist (i + 1) (Zlength m.(mv_fns)) m.(mv_fns)))
                  ⊢ sep_all (fn_params_own sh) m.(mv_fns)).
                { etransitivity; [| apply (sep_all_focus_r (fn_params_own sh) m.(mv_fns) i ltac:(lia))].
                  rewrite <- (elem_eq_elim _ _ Hf_eq). apply bi.sep_mono_l, fn_params_own_join. }
                forward_rep fn_rep.
                forward_if (temp _t'24 (Vint (Int.repr
                  (if orb (is_null_b f.(fv_name)) (is_null_b f.(fv_step)) then 1 else 0)))).
                - tc_null_wvp f.(fv_name) Hf_name.
                - forward. entailer!.
                  assert (Hf_nn : is_null_b f.(fv_name) = true).
                  { apply is_null_b_eq_true. destruct f.(fv_name); simpl in *; try contradiction; try congruence. }
                  rewrite Hf_nn. reflexivity.
                - forward_rep fn_rep.
                  forward.
                  + tc_null_wvp f.(fv_step) Hf_step.
                  + entailer!.
                    assert (Hf_nok : is_null_b f.(fv_name) = false).
                    { apply is_null_b_eq_false. intro Heq; rewrite Heq in *; simpl in *; congruence. }
                    rewrite Hf_nok. simpl.
                    unfold is_null_b. destruct (eq_dec f.(fv_step) nullval) as [Hsn | Hne].
                    * rewrite Hsn. reflexivity.
                    * pose proof (isptr_of_ne_null f.(fv_step) Hf_step Hne) as Hptr.
                      destruct f.(fv_step) as [| | | | | b ofs]; simpl in Hptr; try contradiction.
                      destruct (Ptrofs.eq ofs Ptrofs.zero); reflexivity.
                - sep_apply Hfn_p_rest.
                  forward_if.
                { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                    forward_call (out_p, MOD_ERR_FN_DESC).
                    forward. rewrite Hmod_prefix2b.
                    match goal with He : check_fns_err m.(mv_fns) = _ |- _ => rewrite He end.
                    rewrite Hsub_fn. simpl. unfold check_fn_err.
                    all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                    all: unfold mod_own, mod_payload_own, fns_own; rewrite Hfn_cond; entailer!. }
                  assert (Hf_ns_ok : orb (is_null_b f.(fv_name)) (is_null_b f.(fv_step)) = false)
                    by flag_false_eq.
                  (* fd->slot_count < 0 || fd->slot_count > MAX_SLOTS || overflow *)
                  forward_rep fn_rep.
                  forward_if (temp _t'26 (Vint (Int.repr
                    (if orb (Z.ltb f.(fv_slot_count) 0) (Z.ltb CABI_MAX_SLOTS_Z f.(fv_slot_count)) then 1 else 0)))).
                  { forward. entailer!.
                    replace (f.(fv_slot_count) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity. }
                  { forward_rep fn_rep.
                    forward. entailer!.
                    replace (f.(fv_slot_count) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
                    unfold CABI_MAX_SLOTS_Z.
                    destruct (1048576 <? f.(fv_slot_count)) eqn:Hgt.
                    - apply Z.ltb_lt in Hgt. destruct (zlt 1048576 f.(fv_slot_count)); [reflexivity | lia].
                    - apply Z.ltb_ge in Hgt. destruct (zlt 1048576 f.(fv_slot_count)); [lia | reflexivity]. }
                  forward_if (temp _t'27 (Vint (Int.repr
                    (if orb (Z.ltb f.(fv_slot_count) 0) (Z.ltb CABI_MAX_SLOTS_Z f.(fv_slot_count)) then 1 else 0)))).
                  { forward. entailer!.
                    all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                    reflexivity. }
                  { assert (Hf_sc_in_b : orb (Z.ltb f.(fv_slot_count) 0) (Z.ltb CABI_MAX_SLOTS_Z f.(fv_slot_count)) = false)
                      by flag_false_eq.
                    assert (Hfs_in : 0 <= f.(fv_slot_count) <= CABI_MAX_SLOTS_Z).
                    { apply orb_false_iff in Hf_sc_in_b as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
                    forward_rep fn_rep.
                    forward. entailer!.
                    rewrite Hf_sc_in_b.
                    unfold Int64.cmpu.
                    change (sizeof (Tstruct _KeelVal noattr)) with 16.
                    rewrite ?Int.signed_repr by (unfold CABI_MAX_SLOTS_Z in *; rep_lia).
                    destruct (Int64.ltu (Int64.divu (Int64.repr (-1)) (Int64.repr 16)) (Int64.repr f.(fv_slot_count))) eqn:Hov.
                    - exfalso. unfold Int64.ltu, Int64.divu in Hov.
                      change (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned in Hov.
                      change (Int64.unsigned (Int64.repr 16)) with 16 in Hov.
                      change (Int64.max_unsigned / 16) with 1152921504606846975 in Hov.
                      rewrite !Int64.unsigned_repr in Hov by (unfold CABI_MAX_SLOTS_Z in *; rep_lia).
                      destruct (zlt 1152921504606846975 f.(fv_slot_count)); [unfold CABI_MAX_SLOTS_Z in *; lia | discriminate].
                    - reflexivity. }
                  forward_if.
                  { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                    forward_call (out_p, MOD_ERR_SLOT_COUNT).
                    forward. rewrite Hmod_prefix2b.
                    match goal with He : check_fns_err m.(mv_fns) = _ |- _ => rewrite He end.
                    rewrite Hsub_fn. simpl. unfold check_fn_err. rewrite Hf_ns_ok. simpl.
                    all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                    all: unfold mod_own, mod_payload_own, fns_own; rewrite Hfn_cond; entailer!. }
                  assert (Hf_scok : orb (Z.ltb f.(fv_slot_count) 0) (Z.ltb CABI_MAX_SLOTS_Z f.(fv_slot_count)) = false)
                    by flag_false_eq.
                  assert (Hf_sc_b : 0 <= f.(fv_slot_count) <= CABI_MAX_SLOTS_Z).
                  { apply orb_false_iff in Hf_scok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
                  (* fd->param_count < 0 || fd->param_count > fd->slot_count *)
                  forward_rep fn_rep.
                  forward_if (temp _t'29 (Vint (Int.repr
                    (if orb (Z.ltb f.(fv_param_count) 0) (Z.ltb f.(fv_slot_count) f.(fv_param_count)) then 1 else 0)))).
                  { forward. entailer!.
                    replace (f.(fv_param_count) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity. }
                  { forward_rep fn_rep.
                    forward_rep fn_rep.
                    forward. entailer!.
                    replace (f.(fv_param_count) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
                    destruct (f.(fv_slot_count) <? f.(fv_param_count)) eqn:Hgt.
                    - apply Z.ltb_lt in Hgt. destruct (zlt f.(fv_slot_count) f.(fv_param_count)); [reflexivity | lia].
                    - apply Z.ltb_ge in Hgt. destruct (zlt f.(fv_slot_count) f.(fv_param_count)); [lia | reflexivity]. }
                  forward_if.
                  { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                    forward_call (out_p, MOD_ERR_PARAM_COUNT).
                    forward. rewrite Hmod_prefix2b.
                    match goal with He : check_fns_err m.(mv_fns) = _ |- _ => rewrite He end.
                    rewrite Hsub_fn. simpl. unfold check_fn_err. rewrite Hf_ns_ok, Hf_scok. simpl.
                    all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                    all: unfold mod_own, mod_payload_own, fns_own; rewrite Hfn_cond; entailer!. }
                  assert (Hf_pcok : orb (Z.ltb f.(fv_param_count) 0) (Z.ltb f.(fv_slot_count) f.(fv_param_count)) = false)
                    by flag_false_eq.
                  assert (Hf_pc_b : 0 <= f.(fv_param_count) <= f.(fv_slot_count)).
                  { apply orb_false_iff in Hf_pcok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
                  (* fd->entry_pc < 0 *)
                  forward_rep fn_rep.
                  forward_if.
                  { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                    forward_call (out_p, MOD_ERR_ENTRY_PC).
                    forward. rewrite Hmod_prefix2b.
                    match goal with He : check_fns_err m.(mv_fns) = _ |- _ => rewrite He end.
                    rewrite Hsub_fn. simpl. unfold check_fn_err. rewrite Hf_ns_ok, Hf_scok, Hf_pcok. simpl.
                    replace (f.(fv_entry_pc) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). simpl.
                    unfold mod_own, mod_payload_own, fns_own. rewrite Hfn_cond. entailer!. }
                  assert (Hf_epcok : Z.ltb f.(fv_entry_pc) 0 = false) by (apply Z.ltb_ge; rep_lia).
                  (* fd->param_count > 0 *)
                  forward_rep fn_rep.
                  forward_if (PROP (check_fn_err f = MOD_OK)
                              LOCAL (temp _i (Vint (Int.repr i));
                                     temp _mod mod_p;
                                     temp _out_err_code out_p)
                              SEP (opt_out_i32 out_p MOD_OK;
                                   data_at sh t_mod (mod_rep m) mod_p;
                                   opt_weak_valid_ptr m.(mv_spans_ptr);
                                   schemas_own sh m;
                                   data_at sh (tarray t_fn m.(mv_fn_count)) (map fn_rep m.(mv_fns)) m.(mv_fns_ptr);
                                   sep_all (fn_params_own sh) m.(mv_fns);
                                   consts_own sh m)).
                  { (* param_count > 0 *)
                    forward_rep fn_rep.
                    sep_apply (sep_all_focus_l (fn_params_own sh) m.(mv_fns) i ltac:(lia)).
                    rewrite <- (elem_eq_elim _ _ Hf_eq). unfold fn_params_own at 1.
                    destruct (eq_dec f.(fv_param_slots_ptr) nullval) as [Hppn | Hppn].
                    - rewrite (is_null_b_eq_true _ Hppn), Hppn. simpl. rewrite !andb_false_r. Intros.
                      forward_if.
                      + sep_apply (opt_out_i32_to_any out_p MOD_OK).
                        forward_call (out_p, MOD_ERR_NULL_PARAM_SLOTS).
                        forward. rewrite Hmod_prefix2b.
                        match goal with He : check_fns_err m.(mv_fns) = _ |- _ => rewrite He end.
                        rewrite Hsub_fn. simpl. unfold check_fn_err. rewrite Hf_ns_ok, Hf_scok, Hf_pcok, Hf_epcok. simpl.
                        replace (0 <? f.(fv_param_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                        rewrite (is_null_b_eq_true _ Hppn). simpl.
                        assert (Hback :
                          opt_weak_valid_ptr f.(fv_name) * opt_weak_valid_ptr f.(fv_step) *
                          (sep_all (fn_params_own sh) (sublist 0 i m.(mv_fns)) *
                           sep_all (fn_params_own sh) (sublist (i + 1) (Zlength m.(mv_fns)) m.(mv_fns)))
                          ⊢ sep_all (fn_params_own sh) m.(mv_fns)).
                        { etransitivity; [| apply (sep_all_focus_r (fn_params_own sh) m.(mv_fns) i ltac:(lia))].
                          rewrite <- (elem_eq_elim _ _ Hf_eq). apply bi.sep_mono_l. unfold fn_params_own.
                          rewrite (is_null_b_eq_true _ Hppn); simpl; rewrite !andb_false_r; entailer!. }
                        unfold mod_own, mod_payload_own, fns_own. rewrite Hfn_cond.
                        sep_apply Hback. entailer!.
                      + exfalso; congruence.
                    - assert (Hf_ppok : is_null_b f.(fv_param_slots_ptr) = false)
                        by (apply is_null_b_eq_false; exact Hppn).
                      assert (Hf_params_cond :
                        andb (Z.ltb 0 f.(fv_param_count))
                             (andb (Z.leb f.(fv_param_count) f.(fv_slot_count))
                             (andb (Z.leb f.(fv_slot_count) CABI_MAX_SLOTS_Z)
                                   (negb (is_null_b f.(fv_param_slots_ptr))))) = true).
                      { rewrite Hf_ppok. simpl. rewrite ?andb_true_r.
                        repeat (apply andb_true_iff; split); first [apply Z.ltb_lt | apply Z.leb_le]; lia. }
                      rewrite Hf_params_cond. Intros.
                      match goal with H1 : Zlength f.(fv_param_slots) = f.(fv_param_count), H2 : Forall _ f.(fv_param_slots) |- _ =>
                        rename H1 into Hfpzl; rename H2 into Hfpfa
                      end.
                      forward_if;
                      [ exfalso; pose proof (isptr_of_ne_null f.(fv_param_slots_ptr) Hf_pptr Hppn);
                        destruct f.(fv_param_slots_ptr); simpl in *; try contradiction; try congruence
                      | forward;
                        forward_loop
                          (EX j : Z,
                            PROP (0 <= j <= f.(fv_param_count);
                                  check_param_slots_err f.(fv_slot_count) f.(fv_param_slots) =
                                    check_param_slots_err f.(fv_slot_count)
                                      (sublist j (Zlength f.(fv_param_slots)) f.(fv_param_slots)))
                            LOCAL (temp _j__1 (Vint (Int.repr j));
                                   temp _fd (field_address (tarray t_fn m.(mv_fn_count)) [ArraySubsc i] m.(mv_fns_ptr));
                                   temp _i (Vint (Int.repr i));
                                   temp _mod mod_p;
                                   temp _out_err_code out_p)
                            SEP (opt_out_i32 out_p MOD_OK;
                                 data_at sh t_mod (mod_rep m) mod_p;
                                 opt_weak_valid_ptr m.(mv_spans_ptr);
                                 schemas_own sh m;
                                 data_at sh (tarray t_fn m.(mv_fn_count)) (map fn_rep m.(mv_fns)) m.(mv_fns_ptr);
                                 opt_weak_valid_ptr f.(fv_name);
                                 opt_weak_valid_ptr f.(fv_step);
                                 data_at sh (tarray tint f.(fv_param_count))
                                         (map (fun x => Vint (Int.repr x)) f.(fv_param_slots)) f.(fv_param_slots_ptr);
                                 sep_all (fn_params_own sh) (sublist 0 i m.(mv_fns));
                                 sep_all (fn_params_own sh) (sublist (i + 1) (Zlength m.(mv_fns)) m.(mv_fns));
                                 consts_own sh m))
                          break:
                          (PROP (check_param_slots_err f.(fv_slot_count) f.(fv_param_slots) = MOD_OK)
                           LOCAL (temp _fd (field_address (tarray t_fn m.(mv_fn_count)) [ArraySubsc i] m.(mv_fns_ptr));
                                  temp _i (Vint (Int.repr i));
                                  temp _mod mod_p;
                                  temp _out_err_code out_p)
                           SEP (opt_out_i32 out_p MOD_OK;
                                data_at sh t_mod (mod_rep m) mod_p;
                                opt_weak_valid_ptr m.(mv_spans_ptr);
                                schemas_own sh m;
                                data_at sh (tarray t_fn m.(mv_fn_count)) (map fn_rep m.(mv_fns)) m.(mv_fns_ptr);
                                opt_weak_valid_ptr f.(fv_name);
                                opt_weak_valid_ptr f.(fv_step);
                                data_at sh (tarray tint f.(fv_param_count))
                                        (map (fun x => Vint (Int.repr x)) f.(fv_param_slots)) f.(fv_param_slots_ptr);
                                sep_all (fn_params_own sh) (sublist 0 i m.(mv_fns));
                                sep_all (fn_params_own sh) (sublist (i + 1) (Zlength m.(mv_fns)) m.(mv_fns));
                                consts_own sh m)) ].
                      + Exists 0. entailer!. rewrite sublist_same by lia. reflexivity.
                      + Intros j. forward_rep fn_rep.
                        forward_if.
                        * assert (Hj_r : 0 <= j < f.(fv_param_count)) by rep_lia.
                          pose proof (Forall_Znth_ok _ f.(fv_param_slots) j Hfpfa ltac:(lia)) as Hpj_r.
                          assert (Hsub_p : sublist j (Zlength f.(fv_param_slots)) f.(fv_param_slots) =
                                           Znth j f.(fv_param_slots) :: sublist (j + 1) (Zlength f.(fv_param_slots)) f.(fv_param_slots)).
                          { apply sublist_cons_Znth; lia. }
                          forward_rep fn_rep.
                          forward_arr.
                          forward_if (temp _t'33 (Vint (Int.repr
                            (if orb (Z.ltb (Znth j f.(fv_param_slots)) 0)
                                    (Z.leb f.(fv_slot_count) (Znth j f.(fv_param_slots))) then 1 else 0)))).
                          -- forward. entailer!.
                             replace (Znth j f.(fv_param_slots) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity.
                          -- forward_rep fn_rep.
                             forward_arr.
                             forward_rep fn_rep.
                             forward. entailer!.
                             replace (Znth j f.(fv_param_slots) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
                             destruct (f.(fv_slot_count) <=? Znth j f.(fv_param_slots)) eqn:Hle.
                             ++ apply Z.leb_le in Hle. destruct (zlt (Znth j f.(fv_param_slots)) f.(fv_slot_count)); [lia | reflexivity].
                             ++ apply Z.leb_gt in Hle. destruct (zlt (Znth j f.(fv_param_slots)) f.(fv_slot_count)); [reflexivity | lia].
                          -- forward_if.
                             ++ sep_apply (opt_out_i32_to_any out_p MOD_OK).
                                forward_call (out_p, MOD_ERR_PARAM_SLOT_RANGE).
                                forward. rewrite Hmod_prefix2b.
                                match goal with He : check_fns_err m.(mv_fns) = _ |- _ => rewrite He end.
                                rewrite Hsub_fn. simpl. unfold check_fn_err. rewrite Hf_ns_ok, Hf_scok, Hf_pcok, Hf_epcok. simpl.
                                replace (0 <? f.(fv_param_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                                rewrite Hf_ppok.
                                match goal with Hcp : check_param_slots_err _ f.(fv_param_slots) = _ |- _ => rewrite Hcp end.
                                rewrite Hsub_p. simpl.
                                all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                                assert (Hrestore :
                                  (opt_weak_valid_ptr f.(fv_name) * opt_weak_valid_ptr f.(fv_step) *
                                   data_at sh (tarray tint f.(fv_param_count))
                                           (map (fun x => Vint (Int.repr x)) f.(fv_param_slots)) f.(fv_param_slots_ptr)) *
                                  (sep_all (fn_params_own sh) (sublist 0 i m.(mv_fns)) *
                                   sep_all (fn_params_own sh) (sublist (i + 1) (Zlength m.(mv_fns)) m.(mv_fns)))
                                  ⊢ sep_all (fn_params_own sh) m.(mv_fns)).
                                { etransitivity; [| apply (sep_all_focus_r (fn_params_own sh) m.(mv_fns) i ltac:(lia))].
                                  rewrite <- (elem_eq_elim _ _ Hf_eq). apply bi.sep_mono_l. unfold fn_params_own.
                                  rewrite Hf_params_cond; entailer!. }
                                unfold mod_own, mod_payload_own, fns_own. rewrite Hfn_cond.
                                sep_apply Hrestore. entailer!.
                             ++ assert (Hpj_ok : orb (Z.ltb (Znth j f.(fv_param_slots)) 0)
                                                    (Z.leb f.(fv_slot_count) (Znth j f.(fv_param_slots))) = false)
                                  by flag_false_eq.
                                forward. Exists (j + 1). entailer!.
                                match goal with Hcp : check_param_slots_err _ f.(fv_param_slots) = _ |- _ => rewrite Hcp end.
                                rewrite Hsub_p. simpl. rewrite Hpj_ok. reflexivity.
                        * forward. entailer!.
                          assert (Hj_end : j = f.(fv_param_count)) by rep_lia.
                          match goal with Hcp : check_param_slots_err _ f.(fv_param_slots) = _ |- _ =>
                            rewrite Hcp, Hj_end, <- Hfpzl, sublist_nil; reflexivity end.
                      + assert (Hrestore :
                          (opt_weak_valid_ptr f.(fv_name) * opt_weak_valid_ptr f.(fv_step) *
                           data_at sh (tarray tint f.(fv_param_count))
                                   (map (fun x => Vint (Int.repr x)) f.(fv_param_slots)) f.(fv_param_slots_ptr)) *
                          (sep_all (fn_params_own sh) (sublist 0 i m.(mv_fns)) *
                           sep_all (fn_params_own sh) (sublist (i + 1) (Zlength m.(mv_fns)) m.(mv_fns)))
                          ⊢ sep_all (fn_params_own sh) m.(mv_fns)).
                        { etransitivity; [| apply (sep_all_focus_r (fn_params_own sh) m.(mv_fns) i ltac:(lia))].
                          rewrite <- (elem_eq_elim _ _ Hf_eq). apply bi.sep_mono_l. unfold fn_params_own.
                          rewrite Hf_params_cond; entailer!. }
                        sep_apply Hrestore. entailer!.
                        unfold check_fn_err. rewrite Hf_ns_ok, Hf_scok, Hf_pcok, Hf_epcok. simpl.
                        replace (0 <? f.(fv_param_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                        rewrite Hf_ppok. assumption. }
                  { (* param_count == 0 *)
                    forward. entailer!.
                    unfold check_fn_err. rewrite Hf_ns_ok, Hf_scok, Hf_pcok, Hf_epcok. simpl.
                    replace (0 <? f.(fv_param_count)) with false by (symmetry; apply Z.ltb_ge; rep_lia).
                    reflexivity. }
                  forward. Exists (i + 1). entailer!.
                  ** match goal with He : check_fns_err m.(mv_fns) = _ |- _ => rewrite He end.
                     rewrite Hsub_fn. simpl.
                     match goal with Hok : check_fn_err f = MOD_OK |- _ => rewrite Hok; reflexivity end.
                  ** unfold mod_payload_own, fns_own. rewrite Hfn_cond. entailer!. }
              { (* Break: i = fn_count *)
                forward. entailer!.
                assert (Hi_fn_end : i = m.(mv_fn_count)) by rep_lia.
                match goal with He : check_fns_err m.(mv_fns) = _ |- _ =>
                  rewrite He, Hi_fn_end, <- Hfn_len_all, sublist_nil; reflexivity end. }
           ++ (* After functions loop: check_fns_err == MOD_OK *)
              Intros.
              match goal with Hfn_all_ok : check_fns_err m.(mv_fns) = MOD_OK |- _ =>
              assert (Hmod_prefix3 :
                check_module_err m =
                  if orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count))
                  then MOD_ERR_CONST_COUNT
                  else if andb (Z.ltb 0 m.(mv_const_count)) (is_null_b m.(mv_consts_ptr))
                       then MOD_ERR_NULL_CONSTS
                  else check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts))
              by (rewrite Hmod_prefix2b, Hfn_all_ok; reflexivity) end.
              clear Hfn_len_all.
              (* 12. const_count < 0 || const_count > MAX_CONSTS || overflow *)
              forward.
              forward_if (temp _t'35 (Vint (Int.repr
                (if orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count)) then 1 else 0)))).
              { forward. entailer!.
                replace (m.(mv_const_count) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity. }
              { forward. forward. entailer!.
                replace (m.(mv_const_count) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
                unfold CABI_MAX_CONSTS_Z.
                destruct (1048576 <? m.(mv_const_count)) eqn:Hgt.
                - apply Z.ltb_lt in Hgt. destruct (zlt 1048576 m.(mv_const_count)); [reflexivity | lia].
                - apply Z.ltb_ge in Hgt. destruct (zlt 1048576 m.(mv_const_count)); [lia | reflexivity]. }
              forward_if (temp _t'36 (Vint (Int.repr
                (if orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count)) then 1 else 0)))).
              { forward. entailer!.
                all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                reflexivity. }
              { assert (Hcc_in_b : orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count)) = false)
                  by flag_false_eq.
                assert (Hcc_in : 0 <= m.(mv_const_count) <= CABI_MAX_CONSTS_Z).
                { apply orb_false_iff in Hcc_in_b as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
                forward. forward. entailer!.
                rewrite Hcc_in_b.
                unfold Int64.cmpu.
                change (sizeof (Tstruct _KeelVal noattr)) with 16.
                rewrite ?Int.signed_repr by (unfold CABI_MAX_CONSTS_Z in *; rep_lia).
                destruct (Int64.ltu (Int64.divu (Int64.repr (-1)) (Int64.repr 16)) (Int64.repr m.(mv_const_count))) eqn:Hov.
                - exfalso. unfold Int64.ltu, Int64.divu in Hov.
                  change (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned in Hov.
                  change (Int64.unsigned (Int64.repr 16)) with 16 in Hov.
                  change (Int64.max_unsigned / 16) with 1152921504606846975 in Hov.
                  rewrite !Int64.unsigned_repr in Hov by (unfold CABI_MAX_CONSTS_Z in *; rep_lia).
                  destruct (zlt 1152921504606846975 m.(mv_const_count)); [unfold CABI_MAX_CONSTS_Z in *; lia | discriminate].
                - reflexivity. }
              forward_if.
              { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                forward_call (out_p, MOD_ERR_CONST_COUNT).
                forward. rewrite Hmod_prefix3.
                all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                all: unfold mod_own; entailer!. }
              assert (Hcc_ok : orb (Z.ltb m.(mv_const_count) 0) (Z.ltb CABI_MAX_CONSTS_Z m.(mv_const_count)) = false)
                by flag_false_eq.
              assert (Hcc_b : 0 <= m.(mv_const_count) <= CABI_MAX_CONSTS_Z).
              { apply orb_false_iff in Hcc_ok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.ltb_ge in Hb; lia. }
              (* 13. const_count > 0 && consts == NULL *)
              forward.
              forward_if (temp _t'38 (Vint (Int.repr
                (if andb (Z.ltb 0 m.(mv_const_count)) (is_null_b m.(mv_consts_ptr)) then 1 else 0)))).
              { unfold mod_payload_own, consts_own.
                destruct (eq_dec m.(mv_consts_ptr) nullval) as [Hcn | Hcn].
                - rewrite (is_null_b_eq_true _ Hcn). simpl. rewrite !andb_false_r. Intros.
                  forward. forward.
                  + entailer!. rewrite Hcn. entailer!.
                  + entailer!.
                    * replace (0 <? m.(mv_const_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                      rewrite (is_null_b_eq_true _ Hcn), Hcn. reflexivity.
                    * unfold mod_payload_own, consts_own.
                      rewrite (is_null_b_eq_true _ Hcn). simpl. rewrite !andb_false_r. entailer!.
                - assert (Hc_cond :
                    andb (Z.ltb 0 m.(mv_const_count))
                         (andb (Z.leb m.(mv_const_count) CABI_MAX_CONSTS_Z) (negb (is_null_b m.(mv_consts_ptr)))) = true).
                  { rewrite (is_null_b_eq_false _ Hcn). simpl. rewrite ?andb_true_r.
                    apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
                  rewrite Hc_cond. Intros.
                  forward. forward.
                  entailer!.
                  + replace (0 <? m.(mv_const_count)) with true by (symmetry; apply Z.ltb_lt; rep_lia).
                    rewrite (is_null_b_eq_false _ Hcn). simpl. rewrite ?andb_true_r.
                    pose proof (isptr_of_ne_null m.(mv_consts_ptr) Hconsts_ptr Hcn) as Hptr.
                    destruct m.(mv_consts_ptr); simpl in Hptr; try contradiction.
                    destruct (Ptrofs.eq i Ptrofs.zero); reflexivity.
                  + unfold mod_payload_own, consts_own. rewrite Hc_cond. entailer!. }
              { forward. entailer!.
                replace (0 <? m.(mv_const_count)) with false by (symmetry; apply Z.ltb_ge; rep_lia). reflexivity. }
              forward_if.
              { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                forward_call (out_p, MOD_ERR_NULL_CONSTS).
                forward. rewrite Hmod_prefix3, Hcc_ok.
                all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                all: unfold mod_own; entailer!. }
              assert (Hconsts_ok : andb (Z.ltb 0 m.(mv_const_count)) (is_null_b m.(mv_consts_ptr)) = false)
                by flag_false_eq.
              assert (Hmod_prefix4 :
                check_module_err m = check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts)).
              { rewrite Hmod_prefix3, Hcc_ok, Hconsts_ok. reflexivity. }
              (* 14. Consts loop *)
              forward.
              assert_PROP (Zlength m.(mv_consts) = m.(mv_const_count)) as Hc_len_all.
              { unfold mod_payload_own, consts_own.
                destruct (andb (0 <? m.(mv_const_count))
                               (andb (m.(mv_const_count) <=? CABI_MAX_CONSTS_Z) (negb (is_null_b m.(mv_consts_ptr))))) eqn:E;
                  entailer!.
                destruct (Z.eq_dec m.(mv_const_count) 0) as [Hz | Hnz];
                  [match goal with Hn : m.(mv_consts) = [] |- _ => rewrite Hz, Hn; reflexivity end |].
                exfalso. apply andb_false_iff in Hconsts_ok as [Hlt | Hnn]; [apply Z.ltb_ge in Hlt; lia |].
                rewrite Hnn in E. simpl in E. rewrite ?andb_true_r in E.
                apply andb_false_iff in E as [Ha | Hb]; [apply Z.ltb_ge in Ha | apply Z.leb_gt in Hb]; lia. }
              forward_loop
                (EX i : Z,
                  PROP (0 <= i <= m.(mv_const_count);
                        check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts) =
                          check_consts_err m.(mv_fn_count) m.(mv_fns)
                            (sublist i (Zlength m.(mv_consts)) m.(mv_consts)))
                  LOCAL (temp _i (Vint (Int.repr i));
                         temp _mod mod_p;
                         temp _out_err_code out_p)
                  SEP (opt_out_i32 out_p MOD_OK;
                       data_at sh t_mod (mod_rep m) mod_p;
                       mod_payload_own sh m))
                break:
                (PROP (check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts) = MOD_OK)
                 LOCAL (temp _mod mod_p;
                        temp _out_err_code out_p)
                 SEP (opt_out_i32 out_p MOD_OK;
                      data_at sh t_mod (mod_rep m) mod_p;
                      mod_payload_own sh m)).
              ** Exists 0. entailer!. rewrite sublist_same by lia. reflexivity.
              ** Intros i. forward.
                 forward_if.
                 { (* Consts loop body: 0 <= i < m.(mv_const_count) *)
                   assert (Hi_c : 0 <= i < m.(mv_const_count)) by rep_lia.
                   assert (Hc_nonnull : is_null_b m.(mv_consts_ptr) = false).
                   { apply andb_false_iff in Hconsts_ok as [Hlt | Hnn]; [exfalso; apply Z.ltb_ge in Hlt; lia | exact Hnn]. }
                   assert (Hc_cond :
                     andb (Z.ltb 0 m.(mv_const_count))
                          (andb (Z.leb m.(mv_const_count) CABI_MAX_CONSTS_Z) (negb (is_null_b m.(mv_consts_ptr)))) = true).
                   { rewrite Hc_nonnull. simpl. rewrite ?andb_true_r. apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
                   unfold mod_payload_own. unfold consts_own. rewrite Hc_cond.
                   Intros.
                   match goal with Hfa : Forall _ m.(mv_consts) |- _ =>
                     remember (Znth i m.(mv_consts)) as c eqn:Hc_eq;
                     change (c = Znth i m.(mv_consts)) with (elem_eq c (Znth i m.(mv_consts))) in Hc_eq;
                     pose proof (Forall_Znth_ok _ m.(mv_consts) i Hfa ltac:(lia)) as [Hc_name Hc_fid_r];
                     fold_local
                   end.
                   assert (Hsub_c : sublist i (Zlength m.(mv_consts)) m.(mv_consts) =
                                    c :: sublist (i + 1) (Zlength m.(mv_consts)) m.(mv_consts)).
                   { rewrite (elem_eq_elim _ _ Hc_eq). apply sublist_cons_Znth; lia. }
                   forward. forward.
                   norm_elem_ptr _ci t_const m.(mv_const_count) m.(mv_consts_ptr) i.
                   (* ci->name == NULL *)
                   forward_rep const_rep.
                   sep_apply (sep_all_focus_l (fun cv => opt_weak_valid_ptr cv.(cv_name)) m.(mv_consts) i ltac:(lia)).
                   rewrite <- (elem_eq_elim _ _ Hc_eq). Intros.
                   assert (Hc_rest :
                     opt_weak_valid_ptr c.(cv_name) *
                     (sep_all (fun cv => opt_weak_valid_ptr cv.(cv_name)) (sublist 0 i m.(mv_consts)) *
                      sep_all (fun cv => opt_weak_valid_ptr cv.(cv_name)) (sublist (i + 1) (Zlength m.(mv_consts)) m.(mv_consts)))
                     ⊢ sep_all (fun cv => opt_weak_valid_ptr cv.(cv_name)) m.(mv_consts)).
                   { rewrite (elem_eq_elim _ _ Hc_eq). apply (sep_all_focus_r (fun cv => opt_weak_valid_ptr cv.(cv_name)) m.(mv_consts) i ltac:(lia)). }
                   forward_if.
                   - tc_null_wvp c.(cv_name) Hc_name.
                   - sep_apply (opt_out_i32_to_any out_p MOD_OK).
                     forward_call (out_p, MOD_ERR_CONST_NAME).
                     forward. rewrite Hmod_prefix4.
                     match goal with He : check_consts_err _ _ m.(mv_consts) = _ |- _ => rewrite He end.
                     rewrite Hsub_c. simpl. unfold check_const_err.
                     assert (Hc_nn : is_null_b c.(cv_name) = true).
                     { apply is_null_b_eq_true. destruct c.(cv_name); simpl in *; try contradiction; try congruence. }
                     rewrite Hc_nn. simpl.
                     unfold mod_own, mod_payload_own, consts_own. rewrite Hc_cond.
                     sep_apply Hc_rest. entailer!.
                   - assert (Hc_nok : is_null_b c.(cv_name) = false).
                     { apply is_null_b_eq_false. intro Heq; rewrite Heq in *; simpl in *; congruence. }
                     sep_apply Hc_rest.
                     (* ci->fn_id < 0 || ci->fn_id >= mod->fn_count *)
                     forward_rep const_rep.
                     forward_if (temp _t'41 (Vint (Int.repr
                       (if orb (Z.ltb c.(cv_fn_id) 0) (Z.leb m.(mv_fn_count) c.(cv_fn_id)) then 1 else 0)))).
                     { forward. entailer!.
                       replace (c.(cv_fn_id) <? 0) with true by (symmetry; apply Z.ltb_lt; rep_lia). reflexivity. }
                     { forward_rep const_rep.
                       forward. forward. entailer!.
                       replace (c.(cv_fn_id) <? 0) with false by (symmetry; apply Z.ltb_ge; rep_lia). simpl.
                       destruct (m.(mv_fn_count) <=? c.(cv_fn_id)) eqn:Hle.
                       - apply Z.leb_le in Hle. destruct (zlt c.(cv_fn_id) m.(mv_fn_count)); [lia | reflexivity].
                       - apply Z.leb_gt in Hle. destruct (zlt c.(cv_fn_id) m.(mv_fn_count)); [reflexivity | lia]. }
                     forward_if.
                     { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                       forward_call (out_p, MOD_ERR_CONST_FN_ID).
                       forward. rewrite Hmod_prefix4.
                       match goal with He : check_consts_err _ _ m.(mv_consts) = _ |- _ => rewrite He end.
                       rewrite Hsub_c. simpl. unfold check_const_err. rewrite Hc_nok. simpl.
                       all: match goal with H : Int.repr (if _ then 1 else 0) <> Int.zero |- _ => rewrite (bool_ne_zero _ H); simpl end.
                       all: unfold mod_own, mod_payload_own, consts_own; rewrite Hc_cond; entailer!. }
                     assert (Hc_fid_ok : orb (Z.ltb c.(cv_fn_id) 0) (Z.leb m.(mv_fn_count) c.(cv_fn_id)) = false)
                       by flag_false_eq.
                     assert (Hc_fid_b : 0 <= c.(cv_fn_id) < m.(mv_fn_count)).
                     { apply orb_false_iff in Hc_fid_ok as [Ha Hb]; apply Z.ltb_ge in Ha; apply Z.leb_gt in Hb; lia. }
                     (* mod->fns[ci->fn_id].param_count != 0 *)
                     assert (Hfn_nonnull : is_null_b m.(mv_fns_ptr) = false).
                     { apply andb_false_iff in Hfns_ok as [Hlt | Hnn]; [exfalso; apply Z.ltb_ge in Hlt; lia | exact Hnn]. }
                     assert (Hfn_cond :
                       andb (Z.ltb 0 m.(mv_fn_count))
                            (andb (Z.leb m.(mv_fn_count) CABI_MAX_FNS_Z) (negb (is_null_b m.(mv_fns_ptr)))) = true).
                     { rewrite Hfn_nonnull. simpl. rewrite ?andb_true_r. apply andb_true_iff; split; [apply Z.ltb_lt | apply Z.leb_le]; lia. }
                     unfold fns_own. rewrite Hfn_cond. Intros.
                     match goal with Hfa2 : Forall _ m.(mv_fns) |- _ =>
                       pose proof (Forall_Znth_ok _ m.(mv_fns) c.(cv_fn_id) Hfa2 ltac:(lia))
                         as [_ [_ [_ [Hcf_pc_r _]]]]
                     end.
                     forward. forward_rep const_rep.
                     forward_rep fn_rep.
                     forward_if.
                     { sep_apply (opt_out_i32_to_any out_p MOD_OK).
                       forward_call (out_p, MOD_ERR_CONST_PARAM).
                       forward. rewrite Hmod_prefix4.
                       match goal with He : check_consts_err _ _ m.(mv_consts) = _ |- _ => rewrite He end.
                       rewrite Hsub_c. simpl. unfold check_const_err. rewrite Hc_nok, Hc_fid_ok. simpl.
                       rewrite Znth_map by lia.
                       replace (Z.eqb (Znth c.(cv_fn_id) m.(mv_fns)).(fv_param_count) 0) with false
                         by (symmetry; apply Z.eqb_neq; rep_lia).
                       simpl.
                       unfold mod_own, mod_payload_own, consts_own, fns_own. rewrite Hc_cond, Hfn_cond. entailer!. }
                     assert (Hcf_pc0 : (Znth c.(cv_fn_id) m.(mv_fns)).(fv_param_count) = 0) by rep_lia.
                     forward. Exists (i + 1). entailer!.
                     --- match goal with He : check_consts_err _ _ m.(mv_consts) = _ |- _ => rewrite He end.
                         rewrite Hsub_c. simpl. unfold check_const_err.
                         rewrite Hc_nok, Hc_fid_ok. simpl.
                         rewrite Znth_map by lia. rewrite Hcf_pc0. reflexivity.
                     --- unfold mod_payload_own, consts_own, fns_own. rewrite Hc_cond, Hfn_cond. entailer!. }
                 { (* Break: i = const_count *)
                   forward. entailer!.
                   assert (Hi_c_end : i = m.(mv_const_count)) by rep_lia.
                   match goal with He : check_consts_err _ _ m.(mv_consts) = _ |- _ =>
                     rewrite He, Hi_c_end, <- Hc_len_all, sublist_nil; reflexivity end. }
              ** (* Loop exit: return 1! *)
                 Intros.
                 forward. rewrite Hmod_prefix4.
                 match goal with Hc_all_ok : check_consts_err _ _ m.(mv_consts) = MOD_OK |- _ =>
                   rewrite Hc_all_ok end.
                 simpl. unfold mod_own. entailer!.
Qed.
