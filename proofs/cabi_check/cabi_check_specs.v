(** Strict-C11 VST 3.2beta specifications for `runtime/native/keel_cabi_check.c`
    (all 4 frozen-perimeter untrusted ingress validators + static helper
    `cabi_check_fail`, zero external calls). *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.cabi_check.keel_cabi_check_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(* ========================================================================= *)
(* Constants & Struct Types                                                  *)
(* ========================================================================= *)

Definition t_schema : type := Tstruct _KeelSchema noattr.
Definition t_fn : type := Tstruct _KeelFnDesc noattr.
Definition t_const : type := Tstruct _KeelConstInit noattr.
Definition t_mod : type := Tstruct _KeelModule noattr.

Definition CABI_MAX_SPANS_Z : Z := 16777216.
Definition CABI_MAX_SCHEMAS_Z : Z := 1048576.
Definition CABI_MAX_CONSTS_Z : Z := 1048576.
Definition CABI_MAX_FNS_Z : Z := 1048576.
Definition CABI_MAX_SLOTS_Z : Z := 1048576.
Definition CABI_MAX_FIELDS_Z : Z := 65536.
Definition CABI_ABI_VERSION_Z : Z := 1.

Definition MOD_OK : Z := 0.
Definition MOD_ERR_NULL_MODULE : Z := 1.
Definition MOD_ERR_ABI_MISMATCH : Z := 2.
Definition MOD_ERR_SPAN_COUNT : Z := 3.
Definition MOD_ERR_NULL_SPANS : Z := 4.
Definition MOD_ERR_SCHEMA_COUNT : Z := 5.
Definition MOD_ERR_NULL_SCHEMAS : Z := 6.
Definition MOD_ERR_SCHEMA_NAME : Z := 7.
Definition MOD_ERR_SCHEMA_KIND : Z := 8.
Definition MOD_ERR_FIELD_COUNT : Z := 9.
Definition MOD_ERR_NULL_FIELDS : Z := 10.
Definition MOD_ERR_FIELD_NAME : Z := 11.
Definition MOD_ERR_FN_COUNT : Z := 12.
Definition MOD_ERR_NULL_FNS : Z := 13.
Definition MOD_ERR_FN_OVERFLOW : Z := 14.
Definition MOD_ERR_FN_DESC : Z := 15.
Definition MOD_ERR_SLOT_COUNT : Z := 16.
Definition MOD_ERR_PARAM_COUNT : Z := 17.
Definition MOD_ERR_ENTRY_PC : Z := 18.
Definition MOD_ERR_NULL_PARAM_SLOTS : Z := 19.
Definition MOD_ERR_PARAM_SLOT_RANGE : Z := 20.
Definition MOD_ERR_CONST_COUNT : Z := 21.
Definition MOD_ERR_NULL_CONSTS : Z := 22.
Definition MOD_ERR_CONST_NAME : Z := 23.
Definition MOD_ERR_CONST_FN_ID : Z := 24.
Definition MOD_ERR_CONST_PARAM : Z := 25.

(* ========================================================================= *)
(* 1. Pure Unicode Scalar (Rune) Specification                               *)
(* ========================================================================= *)

Definition is_valid_rune_z (r : Z) : bool :=
  andb (Z.leb r 1114111) (orb (Z.ltb r 55296) (Z.ltb 57343 r)).

(* ========================================================================= *)
(* 2. Pure Overflow-Safe Flex-Size + Align8 Specification                    *)
(* ========================================================================= *)

Definition flex_align8_z (min_sz off cnt esz extra : Z) : option Z :=
  if andb (negb (Z.eqb esz 0)) (Z.ltb ((Int64.max_unsigned - off) / esz)%Z cnt) then None
  else
    let body := (cnt * esz)%Z in
    let sz0 := (off + body)%Z in
    if Z.ltb (Int64.max_unsigned - sz0)%Z extra then None
    else
      let sz1 := (sz0 + extra)%Z in
      let sz2 := if Z.ltb sz1 min_sz then min_sz else sz1 in
      if Z.ltb (Int64.max_unsigned - 7)%Z sz2 then None
      else Some (Z.land (sz2 + 7)%Z (Z.lnot 7)).

(* ========================================================================= *)
(* 3. Pure Strict RFC 3629 UTF-8 Specification                               *)
(* ========================================================================= *)

Definition is_utf8_cont (b : Z) : bool :=
  Z.eqb (Z.land b 192) 128.

Fixpoint utf8_valid_aux (fuel : nat) (bs : list Z) : bool :=
  match fuel with
  | 0%nat => match bs with [] => true | _ => false end
  | S fuel' =>
      match bs with
      | [] => true
      | b0 :: r0 =>
          if Z.ltb b0 128 then utf8_valid_aux fuel' r0
          else if andb (Z.leb 194 b0) (Z.leb b0 223) then
            match r0 with
            | b1 :: r1 => andb (is_utf8_cont b1) (utf8_valid_aux fuel' r1)
            | _ => false
            end
          else if Z.eqb b0 224 then
            match r0 with
            | b1 :: b2 :: r2 =>
                andb (Z.leb 160 b1) (andb (Z.leb b1 191)
                (andb (is_utf8_cont b2) (utf8_valid_aux fuel' r2)))
            | _ => false
            end
          else if orb (andb (Z.leb 225 b0) (Z.leb b0 236))
                      (andb (Z.leb 238 b0) (Z.leb b0 239)) then
            match r0 with
            | b1 :: b2 :: r2 =>
                andb (is_utf8_cont b1)
                (andb (is_utf8_cont b2) (utf8_valid_aux fuel' r2))
            | _ => false
            end
          else if Z.eqb b0 237 then
            match r0 with
            | b1 :: b2 :: r2 =>
                andb (Z.leb 128 b1) (andb (Z.leb b1 159)
                (andb (is_utf8_cont b2) (utf8_valid_aux fuel' r2)))
            | _ => false
            end
          else if Z.eqb b0 240 then
            match r0 with
            | b1 :: b2 :: b3 :: r3 =>
                andb (Z.leb 144 b1) (andb (Z.leb b1 191)
                (andb (is_utf8_cont b2)
                (andb (is_utf8_cont b3) (utf8_valid_aux fuel' r3))))
            | _ => false
            end
          else if andb (Z.leb 241 b0) (Z.leb b0 243) then
            match r0 with
            | b1 :: b2 :: b3 :: r3 =>
                andb (is_utf8_cont b1)
                (andb (is_utf8_cont b2)
                (andb (is_utf8_cont b3) (utf8_valid_aux fuel' r3)))
            | _ => false
            end
          else if Z.eqb b0 244 then
            match r0 with
            | b1 :: b2 :: b3 :: r3 =>
                andb (Z.leb 128 b1) (andb (Z.leb b1 143)
                (andb (is_utf8_cont b2)
                (andb (is_utf8_cont b3) (utf8_valid_aux fuel' r3))))
            | _ => false
            end
          else false
      end
  end.

Definition utf8_valid_bytes (bs : list Z) : bool :=
  utf8_valid_aux (length bs) bs.

Lemma utf8_valid_aux_extra fuel1 fuel2 bs :
  (length bs <= fuel1)%nat ->
  (length bs <= fuel2)%nat ->
  utf8_valid_aux fuel1 bs = utf8_valid_aux fuel2 bs.
Proof.
  revert bs fuel2.
  induction fuel1 as [|f1' IH]; intros bs f2 Hf1 Hf2.
  - destruct bs; [destruct f2; reflexivity | simpl in Hf1; lia].
  - destruct f2 as [|f2'].
    + destruct bs; [reflexivity | simpl in Hf2; lia].
    + destruct bs as [|b0 r0]; [reflexivity |].
      simpl in Hf1, Hf2. simpl.
      destruct (b0 <? 128); [apply IH; lia |].
      destruct (andb (Z.leb 194 b0) (Z.leb b0 223)).
      * destruct r0 as [|b1 r1]; [reflexivity |].
        f_equal; apply IH; simpl in Hf1, Hf2; lia.
      * destruct (b0 =? 224).
        { destruct r0 as [|b1 [|b2 r2]]; [reflexivity | reflexivity |].
          f_equal; f_equal; f_equal; apply IH; simpl in Hf1, Hf2; lia. }
        destruct (orb (andb (Z.leb 225 b0) (Z.leb b0 236))
                      (andb (Z.leb 238 b0) (Z.leb b0 239))).
        { destruct r0 as [|b1 [|b2 r2]]; [reflexivity | reflexivity |].
          f_equal; f_equal; apply IH; simpl in Hf1, Hf2; lia. }
        destruct (b0 =? 237).
        { destruct r0 as [|b1 [|b2 r2]]; [reflexivity | reflexivity |].
          f_equal; f_equal; f_equal; apply IH; simpl in Hf1, Hf2; lia. }
        destruct (b0 =? 240).
        { destruct r0 as [|b1 [|b2 [|b3 r3]]]; try reflexivity.
          f_equal; f_equal; f_equal; f_equal; apply IH; simpl in Hf1, Hf2; lia. }
        destruct (andb (Z.leb 241 b0) (Z.leb b0 243)).
        { destruct r0 as [|b1 [|b2 [|b3 r3]]]; try reflexivity.
          f_equal; f_equal; f_equal; apply IH; simpl in Hf1, Hf2; lia. }
        destruct (b0 =? 244).
        { destruct r0 as [|b1 [|b2 [|b3 r3]]]; try reflexivity.
          f_equal; f_equal; f_equal; f_equal; apply IH; simpl in Hf1, Hf2; lia. }
        reflexivity.
Qed.

Lemma utf8_valid_bytes_unfold bs :
  utf8_valid_bytes bs = utf8_valid_aux (S (length bs)) bs.
Proof.
  unfold utf8_valid_bytes.
  apply utf8_valid_aux_extra; lia.
Qed.

(* ========================================================================= *)
(* 4. Pure KeelModule Descriptor Validation Specification                    *)
(* ========================================================================= *)

Record schema_view : Type := mkSchemaView {
  sv_name        : val;
  sv_kind        : Z;
  sv_field_count : Z;
  sv_fields_ptr  : val;
  sv_fields      : list val;
}.

Record fn_view : Type := mkFnView {
  fv_name            : val;
  fv_step            : val;
  fv_param_count     : Z;
  fv_param_slots_ptr : val;
  fv_param_slots     : list Z;
  fv_slot_count      : Z;
  fv_entry_pc        : Z;
}.

Record const_view : Type := mkConstView {
  cv_name  : val;
  cv_fn_id : Z;
}.

Record mod_view : Type := mkModView {
  mv_abi_version  : Z;
  mv_span_count   : Z;
  mv_spans_ptr    : val;
  mv_schema_count : Z;
  mv_schemas_ptr  : val;
  mv_schemas      : list schema_view;
  mv_const_count  : Z;
  mv_consts_ptr   : val;
  mv_consts       : list const_view;
  mv_fn_count     : Z;
  mv_fns_ptr      : val;
  mv_fns          : list fn_view;
}.

Definition is_null_b (v : val) : bool :=
  if eq_dec v nullval then true else false.

(* C11/CompCert `p == NULL` comparison requires non-null pointers to be
   weak-valid (live or one-past-end). This predicate is Persistent in VST. *)
Definition opt_weak_valid_ptr (p : val) : mpred :=
  if is_null_b p then emp else weak_valid_pointer p.

Lemma opt_weak_valid_ptr_tc_null p R :
  is_pointer_or_null p ->
  opt_weak_valid_ptr p * R ⊢ denote_tc_test_eq p (Vlong (Int64.repr 0)).
Proof.
  intros Hp. unfold opt_weak_valid_ptr, is_null_b.
  destruct (eq_dec p nullval) as [-> | Hne].
  - simpl. entailer!.
  - destruct p; simpl in *; try contradiction.
    + subst; exfalso; apply Hne; reflexivity.
    + change (denote_tc_test_eq (Vptr b i) (Vlong (Int64.repr 0)))
        with (⌜Int64.zero = Int64.zero⌝ ∧ weak_valid_pointer (Vptr b i))%I.
      iIntros "H". iSplit; [iPureIntro; reflexivity | iApply extend_weak_valid_pointer; iExact "H"].
Qed.

Fixpoint check_ptr_list (xs : list val) (err : Z) : Z :=
  match xs with
  | [] => MOD_OK
  | p :: rest => if is_null_b p then err else check_ptr_list rest err
  end.

Definition check_schema_err (s : schema_view) : Z :=
  if is_null_b s.(sv_name) then MOD_ERR_SCHEMA_NAME
  else if orb (Z.ltb s.(sv_kind) 0) (Z.ltb 2 s.(sv_kind)) then MOD_ERR_SCHEMA_KIND
  else if orb (Z.ltb s.(sv_field_count) 0) (Z.ltb CABI_MAX_FIELDS_Z s.(sv_field_count))
       then MOD_ERR_FIELD_COUNT
  else if Z.ltb 0 s.(sv_field_count) then
    if is_null_b s.(sv_fields_ptr) then MOD_ERR_NULL_FIELDS
    else check_ptr_list s.(sv_fields) MOD_ERR_FIELD_NAME
  else MOD_OK.

Fixpoint check_schemas_err (ss : list schema_view) : Z :=
  match ss with
  | [] => MOD_OK
  | s :: rest =>
      let e := check_schema_err s in
      if Z.eqb e MOD_OK then check_schemas_err rest else e
  end.

Fixpoint check_param_slots_err (slot_count : Z) (ps : list Z) : Z :=
  match ps with
  | [] => MOD_OK
  | x :: rest =>
      if orb (Z.ltb x 0) (Z.leb slot_count x) then MOD_ERR_PARAM_SLOT_RANGE
      else check_param_slots_err slot_count rest
  end.

Definition check_fn_err (f : fn_view) : Z :=
  if orb (is_null_b f.(fv_name)) (is_null_b f.(fv_step)) then MOD_ERR_FN_DESC
  else if orb (Z.ltb f.(fv_slot_count) 0) (Z.ltb CABI_MAX_SLOTS_Z f.(fv_slot_count))
       then MOD_ERR_SLOT_COUNT
  else if orb (Z.ltb f.(fv_param_count) 0) (Z.ltb f.(fv_slot_count) f.(fv_param_count))
       then MOD_ERR_PARAM_COUNT
  else if Z.ltb f.(fv_entry_pc) 0 then MOD_ERR_ENTRY_PC
  else if Z.ltb 0 f.(fv_param_count) then
    if is_null_b f.(fv_param_slots_ptr) then MOD_ERR_NULL_PARAM_SLOTS
    else check_param_slots_err f.(fv_slot_count) f.(fv_param_slots)
  else MOD_OK.

Fixpoint check_fns_err (fs : list fn_view) : Z :=
  match fs with
  | [] => MOD_OK
  | f :: rest =>
      let e := check_fn_err f in
      if Z.eqb e MOD_OK then check_fns_err rest else e
  end.

Definition check_const_err (fn_count : Z) (fns : list fn_view) (c : const_view) : Z :=
  if is_null_b c.(cv_name) then MOD_ERR_CONST_NAME
  else if orb (Z.ltb c.(cv_fn_id) 0) (Z.leb fn_count c.(cv_fn_id))
       then MOD_ERR_CONST_FN_ID
  else if negb (Z.eqb (Znth c.(cv_fn_id) (map fv_param_count fns)) 0)
       then MOD_ERR_CONST_PARAM
  else MOD_OK.

Fixpoint check_consts_err (fn_count : Z) (fns : list fn_view) (cs : list const_view) : Z :=
  match cs with
  | [] => MOD_OK
  | c :: rest =>
      let e := check_const_err fn_count fns c in
      if Z.eqb e MOD_OK then check_consts_err fn_count fns rest else e
  end.

Definition check_module_err (m : mod_view) : Z :=
  if negb (Z.eqb m.(mv_abi_version) CABI_ABI_VERSION_Z) then MOD_ERR_ABI_MISMATCH
  else if orb (Z.ltb m.(mv_span_count) 0) (Z.ltb CABI_MAX_SPANS_Z m.(mv_span_count))
       then MOD_ERR_SPAN_COUNT
  else if andb (Z.ltb 0 m.(mv_span_count)) (is_null_b m.(mv_spans_ptr))
       then MOD_ERR_NULL_SPANS
  else if orb (Z.ltb m.(mv_schema_count) 0) (Z.ltb CABI_MAX_SCHEMAS_Z m.(mv_schema_count))
       then MOD_ERR_SCHEMA_COUNT
  else if andb (Z.ltb 0 m.(mv_schema_count)) (is_null_b m.(mv_schemas_ptr))
       then MOD_ERR_NULL_SCHEMAS
  else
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
      else check_consts_err m.(mv_fn_count) m.(mv_fns) m.(mv_consts).

Definition schema_rep (s : schema_view) : reptype t_schema :=
  (s.(sv_name), (Vint (Int.repr s.(sv_kind)),
   (Vint (Int.repr s.(sv_field_count)), s.(sv_fields_ptr)))).

Definition fn_rep (f : fn_view) : reptype t_fn :=
  (f.(fv_name), (f.(fv_step),
   (Vint (Int.repr f.(fv_param_count)), (f.(fv_param_slots_ptr),
   (Vint (Int.repr f.(fv_slot_count)), Vint (Int.repr f.(fv_entry_pc))))))).

Definition const_rep (c : const_view) : reptype t_const :=
  (c.(cv_name), Vint (Int.repr c.(cv_fn_id))).

Definition mod_rep (m : mod_view) : reptype t_mod :=
  (Vint (Int.repr m.(mv_abi_version)),
  (Vint (Int.repr m.(mv_span_count)), (m.(mv_spans_ptr),
  (Vint (Int.repr m.(mv_schema_count)), (m.(mv_schemas_ptr),
  (Vint (Int.repr m.(mv_const_count)), (m.(mv_consts_ptr),
  (Vint (Int.repr m.(mv_fn_count)), m.(mv_fns_ptr))))))))).

Definition opt_out_i32 (out_p : val) (code : Z) : mpred :=
  if eq_dec out_p nullval then emp
  else data_at Tsh tint (Vint (Int.repr code)) out_p.

Definition opt_out_i32_any (out_p : val) : mpred :=
  if eq_dec out_p nullval then emp
  else data_at_ Tsh tint out_p.

Fixpoint sep_all {A : Type} (P : A -> mpred) (xs : list A) : mpred :=
  match xs with
  | [] => emp
  | x :: rest => P x * sep_all P rest
  end.

Definition schema_fields_own (sh : share) (s : schema_view) : mpred :=
  opt_weak_valid_ptr s.(sv_name) *
  if andb (Z.ltb 0 s.(sv_field_count))
          (andb (Z.leb s.(sv_field_count) CABI_MAX_FIELDS_Z) (negb (is_null_b s.(sv_fields_ptr))))
  then
    (!! (Zlength s.(sv_fields) = s.(sv_field_count) /\
         Forall is_pointer_or_null s.(sv_fields)) &&
     data_at sh (tarray (tptr tschar) s.(sv_field_count)) s.(sv_fields) s.(sv_fields_ptr)) *
    sep_all opt_weak_valid_ptr s.(sv_fields)
  else !! (s.(sv_fields) = []) && emp.

Definition fn_params_own (sh : share) (f : fn_view) : mpred :=
  opt_weak_valid_ptr f.(fv_name) *
  opt_weak_valid_ptr f.(fv_step) *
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

Lemma sep_all_app {A : Type} (P : A -> mpred) (xs ys : list A) :
  sep_all P (xs ++ ys) ⊣⊢ sep_all P xs * sep_all P ys.
Proof.
  induction xs as [|x rest IH]; simpl.
  - iSplit; iIntros "H".
    + iFrame.
    + iDestruct "H" as "[_ H]". iExact "H".
  - rewrite IH. iSplit; iIntros "H".
    + iDestruct "H" as "[Hx [Hr Hy]]". iFrame.
    + iDestruct "H" as "[[Hx Hr] Hy]". iFrame.
Qed.

Lemma sep_all_focus {A : Type} `{Inhabitant A} (P : A -> mpred) (xs : list A) (i : Z) :
  0 <= i < Zlength xs ->
  sep_all P xs ⊣⊢ P (Znth i xs) * (sep_all P (sublist 0 i xs) * sep_all P (sublist (i + 1) (Zlength xs) xs)).
Proof.
  intros Hi.
  rewrite <- (sublist_same 0 (Zlength xs) xs) at 1 by reflexivity.
  rewrite (sublist_split 0 i (Zlength xs) xs) by lia.
  rewrite (sublist_split i (i + 1) (Zlength xs) xs) by lia.
  rewrite (sublist_one i (i + 1) xs) by lia.
  rewrite !sep_all_app. simpl.
  iSplit; iIntros "H".
  - iDestruct "H" as "[H1 [[Hx _] H2]]". iFrame.
  - iDestruct "H" as "[Hx [H1 H2]]". iFrame.
Qed.

Definition schemas_own (sh : share) (m : mod_view) : mpred :=
  if andb (Z.ltb 0 m.(mv_schema_count))
          (andb (Z.leb m.(mv_schema_count) CABI_MAX_SCHEMAS_Z) (negb (is_null_b m.(mv_schemas_ptr))))
  then
    !! (Zlength m.(mv_schemas) = m.(mv_schema_count) /\
        Forall (fun s => is_pointer_or_null s.(sv_name) /\
                         is_pointer_or_null s.(sv_fields_ptr) /\
                         Int.min_signed <= s.(sv_kind) <= Int.max_signed /\
                         Int.min_signed <= s.(sv_field_count) <= Int.max_signed) m.(mv_schemas)) &&
    data_at sh (tarray t_schema m.(mv_schema_count)) (map schema_rep m.(mv_schemas)) m.(mv_schemas_ptr) *
    sep_all (schema_fields_own sh) m.(mv_schemas)
  else !! (m.(mv_schemas) = []) && emp.

Definition fns_own (sh : share) (m : mod_view) : mpred :=
  if andb (Z.ltb 0 m.(mv_fn_count))
          (andb (Z.leb m.(mv_fn_count) CABI_MAX_FNS_Z) (negb (is_null_b m.(mv_fns_ptr))))
  then
    !! (Zlength m.(mv_fns) = m.(mv_fn_count) /\
        Forall (fun f => is_pointer_or_null f.(fv_name) /\
                         is_pointer_or_null f.(fv_step) /\
                         is_pointer_or_null f.(fv_param_slots_ptr) /\
                         Int.min_signed <= f.(fv_param_count) <= Int.max_signed /\
                         Int.min_signed <= f.(fv_slot_count) <= Int.max_signed /\
                         Int.min_signed <= f.(fv_entry_pc) <= Int.max_signed) m.(mv_fns)) &&
    data_at sh (tarray t_fn m.(mv_fn_count)) (map fn_rep m.(mv_fns)) m.(mv_fns_ptr) *
    sep_all (fn_params_own sh) m.(mv_fns)
  else !! (m.(mv_fns) = []) && emp.

Definition consts_own (sh : share) (m : mod_view) : mpred :=
  if andb (Z.ltb 0 m.(mv_const_count))
          (andb (Z.leb m.(mv_const_count) CABI_MAX_CONSTS_Z) (negb (is_null_b m.(mv_consts_ptr))))
  then
    (!! (Zlength m.(mv_consts) = m.(mv_const_count) /\
         Forall (fun c => is_pointer_or_null c.(cv_name) /\
                          Int.min_signed <= c.(cv_fn_id) <= Int.max_signed) m.(mv_consts)) &&
     data_at sh (tarray t_const m.(mv_const_count)) (map const_rep m.(mv_consts)) m.(mv_consts_ptr)) *
    sep_all (fun c => opt_weak_valid_ptr c.(cv_name)) m.(mv_consts)
  else !! (m.(mv_consts) = []) && emp.

Definition mod_payload_own (sh : share) (m : mod_view) : mpred :=
  opt_weak_valid_ptr m.(mv_spans_ptr) * schemas_own sh m * fns_own sh m * consts_own sh m.

Definition mod_own (sh : share) (mod_p : val) (m : mod_view) : mpred :=
  !! (Int.min_signed <= m.(mv_abi_version) <= Int.max_signed /\
      Int.min_signed <= m.(mv_span_count) <= Int.max_signed /\
      Int.min_signed <= m.(mv_schema_count) <= Int.max_signed /\
      Int.min_signed <= m.(mv_const_count) <= Int.max_signed /\
      Int.min_signed <= m.(mv_fn_count) <= Int.max_signed /\
      is_pointer_or_null m.(mv_spans_ptr) /\
      is_pointer_or_null m.(mv_schemas_ptr) /\
      is_pointer_or_null m.(mv_consts_ptr) /\
      is_pointer_or_null m.(mv_fns_ptr)) &&
  data_at sh t_mod (mod_rep m) mod_p * mod_payload_own sh m.

(* ========================================================================= *)
(* Function Specifications (`Gprog_cabi_check`)                              *)
(* ========================================================================= *)

Definition cabi_check_rune_spec : ident * funspec :=
  DECLARE _keel_cabi_check_rune
  WITH r : Z
  PRE [ tuint ]
    PROP (0 <= r <= Int.max_unsigned)
    PARAMS (Vint (Int.repr r))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if is_valid_rune_z r then 1 else 0)))
    SEP ().

Definition cabi_check_flex_align8_spec : ident * funspec :=
  DECLARE _keel_cabi_check_flex_align8
  WITH min_sz : Z, off : Z, cnt : Z, esz : Z, extra : Z, out_p : val
  PRE [ tulong, tulong, tulong, tulong, tulong, tptr tulong ]
    PROP (0 <= min_sz <= Int64.max_unsigned;
          0 <= off <= Int64.max_unsigned;
          0 <= cnt <= Int64.max_unsigned;
          0 <= esz <= Int64.max_unsigned;
          0 <= extra <= Int64.max_unsigned;
          is_pointer_or_null out_p)
    PARAMS (Vlong (Int64.repr min_sz); Vlong (Int64.repr off);
            Vlong (Int64.repr cnt); Vlong (Int64.repr esz);
            Vlong (Int64.repr extra); out_p)
    SEP (if eq_dec out_p nullval then emp else data_at_ Tsh tulong out_p)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if eq_dec out_p nullval then 0
                            else match flex_align8_z min_sz off cnt esz extra with
                                 | Some _ => 1 | None => 0 end)))
    SEP (if eq_dec out_p nullval then emp
         else match flex_align8_z min_sz off cnt esz extra with
              | Some a => data_at Tsh tulong (Vlong (Int64.repr a)) out_p
              | None => data_at_ Tsh tulong out_p
              end).

Definition cabi_check_utf8_spec : ident * funspec :=
  DECLARE _keel_cabi_check_utf8
  WITH sh : share, data : val, bs : list Z, len : Z
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh;
          0 <= len <= Int64.max_unsigned;
          is_pointer_or_null data;
          (len = 0 \/ data = nullval \/
           (Zlength bs = len /\ Forall (fun b => 0 <= b <= 255) bs)))
    PARAMS (data; Vlong (Int64.repr len))
    SEP (if orb (Z.eqb len 0) (is_null_b data) then emp
         else data_at sh (tarray tuchar len) (map Vubyte (map Byte.repr bs)) data)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr
      (if Z.eqb len 0 then 1
       else if is_null_b data then 0
       else if utf8_valid_bytes bs then 1 else 0)))
    SEP (if orb (Z.eqb len 0) (is_null_b data) then emp
         else data_at sh (tarray tuchar len) (map Vubyte (map Byte.repr bs)) data).

Definition cabi_check_fail_spec : ident * funspec :=
  DECLARE _cabi_check_fail
  WITH out_p : val, code : Z
  PRE [ tptr tint, tint ]
    PROP (is_pointer_or_null out_p; Int.min_signed <= code <= Int.max_signed)
    PARAMS (out_p; Vint (Int.repr code))
    SEP (opt_out_i32_any out_p)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (opt_out_i32 out_p code).

Definition cabi_check_module_spec : ident * funspec :=
  DECLARE _keel_cabi_check_module
  WITH sh : share, mod_p : val, m : mod_view, out_p : val
  PRE [ tptr t_mod, tptr tint ]
    PROP (readable_share sh; is_pointer_or_null mod_p; is_pointer_or_null out_p)
    PARAMS (mod_p; out_p)
    SEP (opt_out_i32_any out_p;
         if eq_dec mod_p nullval then emp else mod_own sh mod_p m)
  POST [ tint ]
    let err := if eq_dec mod_p nullval then MOD_ERR_NULL_MODULE else check_module_err m in
    PROP ()
    RETURN (Vint (Int.repr (if Z.eqb err MOD_OK then 1 else 0)))
    SEP (opt_out_i32 out_p err;
         if eq_dec mod_p nullval then emp else mod_own sh mod_p m).

Definition Gprog_cabi_check : funspecs :=
  ltac:(with_library prog
    [ cabi_check_rune_spec;
      cabi_check_flex_align8_spec;
      cabi_check_utf8_spec;
      cabi_check_fail_spec;
      cabi_check_module_spec ]).
