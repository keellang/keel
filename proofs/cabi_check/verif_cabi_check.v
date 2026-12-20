(** Strict-C11 VST 3.2beta proofs for `runtime/native/keel_cabi_check.c` Part 1:
    - `keel_cabi_check_rune`
    - `keel_cabi_check_flex_align8`
    - `cabi_check_fail`
    - `keel_cabi_check_utf8` *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.cabi_check.keel_cabi_check_clight.
Require Import KeelProofs.cabi_check.cabi_check_specs.

(* ========================================================================= *)
(* Arithmetic Helpers                                                        *)
(* ========================================================================= *)

Lemma Int_and_repr_Z (x y : Z) :
  Int.and (Int.repr x) (Int.repr y) = Int.repr (Z.land x y).
Proof.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and, !Int.testbit_repr by lia.
  symmetry; apply Z.land_spec.
Qed.

Lemma Int64_and_repr_Z (x y : Z) :
  Int64.and (Int64.repr x) (Int64.repr y) = Int64.repr (Z.land x y).
Proof.
  apply Int64.same_bits_eq; intros i Hi.
  rewrite Int64.bits_and, !Int64.testbit_repr by lia.
  symmetry; apply Z.land_spec.
Qed.

Lemma is_utf8_cont_eq (b : Z) :
  0 <= b <= 255 ->
  (Int.and (Int.repr b) (Int.repr 192) = Int.repr 128) <-> is_utf8_cont b = true.
Proof.
  intros Hb.
  rewrite Int_and_repr_Z.
  unfold is_utf8_cont.
  assert (Hland : 0 <= Z.land b 192 < 256).
  { replace (Z.land b 192) with (Z.land (Z.land b 192) (Z.ones 8)).
    - rewrite Z.land_ones by lia. apply Z.mod_pos_bound; lia.
    - apply Z.bits_inj'; intros n Hn. rewrite !Z.land_spec.
      destruct (Z_lt_dec n 8) as [Hlt | Hge].
      + rewrite Z.ones_spec_low, andb_true_r by lia. reflexivity.
      + rewrite Z.ones_spec_high, andb_false_r by lia.
        rewrite (Z.bits_above_log2 192 n) by (simpl; lia).
        rewrite andb_false_r. reflexivity. }
  rewrite Z.eqb_eq.
  split; intro H.
  - assert (H' : Int.unsigned (Int.repr (Z.land b 192)) = Int.unsigned (Int.repr 128)) by congruence.
    rewrite !Int.unsigned_repr in H' by rep_lia. exact H'.
  - f_equal; exact H.
Qed.

Lemma Int_repr_eq_iff (a b : Z) :
  0 <= a <= Int.max_unsigned ->
  0 <= b <= Int.max_unsigned ->
  Int.repr a = Int.repr b <-> a = b.
Proof.
  intros Ha Hb; split; intro H.
  - assert (H' : Int.unsigned (Int.repr a) = Int.unsigned (Int.repr b)) by congruence.
    rewrite !Int.unsigned_repr in H' by rep_lia; exact H'.
  - congruence.
Qed.

Lemma Int_unsigned_byte_repr (b : Z) :
  0 <= b <= 255 ->
  Int.unsigned (Int.repr (Byte.unsigned (Byte.repr b))) = b.
Proof.
  intros Hb.
  rewrite Byte.unsigned_repr by rep_lia.
  rewrite Int.unsigned_repr by rep_lia.
  reflexivity.
Qed.

Lemma byte_repr_range (b : Z) :
  0 <= b <= 255 ->
  Byte.unsigned (Byte.repr b) = b.
Proof.
  intros Hb. apply Byte.unsigned_repr. rep_lia.
Qed.

Lemma sublist_cons_nth (bs : list Z) (i len : Z) :
  Zlength bs = len ->
  0 <= i < len ->
  sublist i len bs = Znth i bs :: sublist (i + 1) len bs.
Proof.
  intros Hlen Hi.
  rewrite (sublist_split i (i + 1) len bs) by lia.
  rewrite (sublist_one i (i + 1) bs) by lia.
  reflexivity.
Qed.

Lemma utf8_valid_sublist_nil (bs : list Z) (len : Z) :
  utf8_valid_bytes (sublist len len bs) = true.
Proof.
  rewrite sublist_nil. reflexivity.
Qed.

Lemma utf8_step_ascii (bs : list Z) (i len : Z) :
  Zlength bs = len ->
  0 <= i < len ->
  Znth i bs < 128 ->
  utf8_valid_bytes (sublist i len bs) = utf8_valid_bytes (sublist (i + 1) len bs).
Proof.
  intros Hlen Hi Hb0.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  replace (Znth i bs <? 128) with true by (symmetry; apply Z.ltb_lt; lia).
  unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

Lemma utf8_step_2_short (bs : list Z) (i len : Z) :
  Zlength bs = len ->
  0 <= i < len ->
  194 <= Znth i bs <= 223 ->
  len - i < 2 ->
  utf8_valid_bytes (sublist i len bs) = false.
Proof.
  intros Hlen Hi Hb0 Hsh.
  assert (Heq : i + 1 = len) by lia.
  rewrite (sublist_cons_nth bs i len Hlen Hi), Heq, sublist_nil.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with true by (symmetry; rewrite andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma utf8_step_2 (bs : list Z) (i len : Z) :
  Zlength bs = len ->
  0 <= i < len ->
  194 <= Znth i bs <= 223 ->
  2 <= len - i ->
  utf8_valid_bytes (sublist i len bs) =
    andb (is_utf8_cont (Znth (i + 1) bs)) (utf8_valid_bytes (sublist (i + 2) len bs)).
Proof.
  intros Hlen Hi Hb0 Hrem.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
  replace (i + 1 + 1) with (i + 2) by lia.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with true by (symmetry; rewrite andb_true_iff; split; apply Z.leb_le; lia).
  f_equal. unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

Lemma utf8_step_3_short (bs : list Z) (i len : Z) :
  Zlength bs = len ->
  0 <= i < len ->
  224 <= Znth i bs <= 239 ->
  len - i < 3 ->
  utf8_valid_bytes (sublist i len bs) = false.
Proof.
  intros Hlen Hi Hb0 Hsh.
  assert (Hcases : i + 1 = len \/ i + 2 = len) by lia.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  destruct Hcases as [H1 | H2].
  - rewrite H1, sublist_nil. rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
    replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with false by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
    destruct (Z.eqb (Znth i bs) 224) eqn:E224; [reflexivity |].
    destruct (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
                  (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) eqn:Emid; [reflexivity |].
    destruct (Z.eqb (Znth i bs) 237) eqn:E237; [reflexivity |].
    apply Z.eqb_neq in E224; apply Z.eqb_neq in E237.
    apply orb_false_iff in Emid as [Hm1 Hm2].
    exfalso.
    assert (225 <= Znth i bs <= 236 \/ 238 <= Znth i bs <= 239) by lia.
    destruct H as [Ha | Hb].
    + apply andb_false_iff in Hm1 as [H|H]; [apply Z.leb_gt in H | apply Z.leb_gt in H]; lia.
    + apply andb_false_iff in Hm2 as [H|H]; [apply Z.leb_gt in H | apply Z.leb_gt in H]; lia.
  - rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
    replace (i + 1 + 1) with len by lia.
    rewrite sublist_nil. rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
    replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with false by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
    destruct (Z.eqb (Znth i bs) 224) eqn:E224; [reflexivity |].
    destruct (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
                  (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) eqn:Emid; [reflexivity |].
    destruct (Z.eqb (Znth i bs) 237) eqn:E237; [reflexivity |].
    apply Z.eqb_neq in E224; apply Z.eqb_neq in E237.
    apply orb_false_iff in Emid as [Hm1 Hm2].
    exfalso.
    assert (225 <= Znth i bs <= 236 \/ 238 <= Znth i bs <= 239) by lia.
    destruct H as [Ha | Hb].
    + apply andb_false_iff in Hm1 as [H|H]; [apply Z.leb_gt in H | apply Z.leb_gt in H]; lia.
    + apply andb_false_iff in Hm2 as [H|H]; [apply Z.leb_gt in H | apply Z.leb_gt in H]; lia.
Qed.

Lemma utf8_step_4_short (bs : list Z) (i len : Z) :
  Zlength bs = len ->
  0 <= i < len ->
  240 <= Znth i bs <= 244 ->
  len - i < 4 ->
  utf8_valid_bytes (sublist i len bs) = false.
Proof.
  intros Hlen Hi Hb0 Hsh.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  assert (Htail : exists x0, sublist (i + 1) len bs = x0 /\ (length x0 < 3)%nat).
  { eexists; split; [reflexivity |].
    rewrite <- ZtoNat_Zlength, Zlength_sublist by lia. lia. }
  destruct Htail as [r0 [Hr0 Hlen0]]. rewrite Hr0.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with false by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
  replace (Znth i bs =? 224) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
               (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) with false
    by (symmetry; apply orb_false_iff; split; apply andb_false_iff; right; apply Z.leb_gt; lia).
  replace (Znth i bs =? 237) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct r0 as [|b1 [|b2 [|b3 r3]]]; try (simpl in Hlen0; lia);
    destruct (Znth i bs =? 240); destruct (andb (241 <=? Znth i bs) (Znth i bs <=? 243));
    destruct (Znth i bs =? 244); reflexivity.
Qed.

Lemma utf8_step_bad_lead (bs : list Z) (i len : Z) :
  Zlength bs = len ->
  0 <= i < len ->
  ((128 <= Znth i bs <= 193) \/ 245 <= Znth i bs) ->
  utf8_valid_bytes (sublist i len bs) = false.
Proof.
  intros Hlen Hi Hbad.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with false
    by (symmetry; destruct Hbad; apply andb_false_iff; [left | right]; apply Z.leb_gt; lia).
  replace (Znth i bs =? 224) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
               (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) with false
    by (symmetry; apply orb_false_iff; split; apply andb_false_iff; destruct Hbad;
        [left | right | left | right]; apply Z.leb_gt; lia).
  replace (Znth i bs =? 237) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (Znth i bs =? 240) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (andb (241 <=? Znth i bs) (Znth i bs <=? 243)) with false
    by (symmetry; destruct Hbad; apply andb_false_iff; [left | right]; apply Z.leb_gt; lia).
  replace (Znth i bs =? 244) with false by (symmetry; apply Z.eqb_neq; lia).
  reflexivity.
Qed.

Lemma utf8_step_3_e0 (bs : list Z) (i len : Z) :
  Zlength bs = len -> 0 <= i < len -> Znth i bs = 224 -> 3 <= len - i ->
  utf8_valid_bytes (sublist i len bs) =
    andb (160 <=? Znth (i + 1) bs) (andb (Znth (i + 1) bs <=? 191)
    (andb (is_utf8_cont (Znth (i + 2) bs)) (utf8_valid_bytes (sublist (i + 3) len bs)))).
Proof.
  intros Hlen Hi Hb0 Hrem.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1) len Hlen ltac:(lia)).
  replace (i + 1 + 1) with (i + 2) by lia.
  replace (i + 2 + 1) with (i + 3) by lia.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  rewrite Hb0. cbn -[utf8_valid_aux sublist length Znth is_utf8_cont].
  f_equal; f_equal; f_equal. unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

Lemma utf8_step_3_mid (bs : list Z) (i len : Z) :
  Zlength bs = len -> 0 <= i < len ->
  (225 <= Znth i bs <= 236 \/ 238 <= Znth i bs <= 239) -> 3 <= len - i ->
  utf8_valid_bytes (sublist i len bs) =
    andb (is_utf8_cont (Znth (i + 1) bs))
    (andb (is_utf8_cont (Znth (i + 2) bs)) (utf8_valid_bytes (sublist (i + 3) len bs))).
Proof.
  intros Hlen Hi Hb0 Hrem.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1) len Hlen ltac:(lia)).
  replace (i + 1 + 1) with (i + 2) by lia.
  replace (i + 2 + 1) with (i + 3) by lia.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with false by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
  replace (Znth i bs =? 224) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
               (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) with true
    by (symmetry; apply orb_true_iff; destruct Hb0; [left | right]; apply andb_true_iff; split; apply Z.leb_le; lia).
  f_equal; f_equal. unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

Lemma utf8_step_3_ed (bs : list Z) (i len : Z) :
  Zlength bs = len -> 0 <= i < len -> Znth i bs = 237 -> 3 <= len - i ->
  utf8_valid_bytes (sublist i len bs) =
    andb (128 <=? Znth (i + 1) bs) (andb (Znth (i + 1) bs <=? 159)
    (andb (is_utf8_cont (Znth (i + 2) bs)) (utf8_valid_bytes (sublist (i + 3) len bs)))).
Proof.
  intros Hlen Hi Hb0 Hrem.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1) len Hlen ltac:(lia)).
  replace (i + 1 + 1) with (i + 2) by lia.
  replace (i + 2 + 1) with (i + 3) by lia.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  rewrite Hb0. cbn -[utf8_valid_aux sublist length Znth is_utf8_cont].
  f_equal; f_equal; f_equal. unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

Lemma utf8_step_4_f0 (bs : list Z) (i len : Z) :
  Zlength bs = len -> 0 <= i < len -> Znth i bs = 240 -> 4 <= len - i ->
  utf8_valid_bytes (sublist i len bs) =
    andb (144 <=? Znth (i + 1) bs) (andb (Znth (i + 1) bs <=? 191)
    (andb (is_utf8_cont (Znth (i + 2) bs))
    (andb (is_utf8_cont (Znth (i + 3) bs)) (utf8_valid_bytes (sublist (i + 4) len bs))))).
Proof.
  intros Hlen Hi Hb0 Hrem.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1 + 1) len Hlen ltac:(lia)).
  replace (i + 1 + 1) with (i + 2) by lia.
  replace (i + 2 + 1) with (i + 3) by lia.
  replace (i + 3 + 1) with (i + 4) by lia.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  rewrite Hb0. cbn -[utf8_valid_aux sublist length Znth is_utf8_cont].
  f_equal; f_equal; f_equal; f_equal. unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

Lemma utf8_step_4_mid (bs : list Z) (i len : Z) :
  Zlength bs = len -> 0 <= i < len -> 241 <= Znth i bs <= 243 -> 4 <= len - i ->
  utf8_valid_bytes (sublist i len bs) =
    andb (is_utf8_cont (Znth (i + 1) bs))
    (andb (is_utf8_cont (Znth (i + 2) bs))
    (andb (is_utf8_cont (Znth (i + 3) bs)) (utf8_valid_bytes (sublist (i + 4) len bs)))).
Proof.
  intros Hlen Hi Hb0 Hrem.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1 + 1) len Hlen ltac:(lia)).
  replace (i + 1 + 1) with (i + 2) by lia.
  replace (i + 2 + 1) with (i + 3) by lia.
  replace (i + 3 + 1) with (i + 4) by lia.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  replace (Znth i bs <? 128) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) with false by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
  replace (Znth i bs =? 224) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
               (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) with false
    by (symmetry; apply orb_false_iff; split; apply andb_false_iff; right; apply Z.leb_gt; lia).
  replace (Znth i bs =? 237) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (Znth i bs =? 240) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (andb (241 <=? Znth i bs) (Znth i bs <=? 243)) with true
    by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  f_equal; f_equal; f_equal. unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

Lemma utf8_step_4_f4 (bs : list Z) (i len : Z) :
  Zlength bs = len -> 0 <= i < len -> Znth i bs = 244 -> 4 <= len - i ->
  utf8_valid_bytes (sublist i len bs) =
    andb (128 <=? Znth (i + 1) bs) (andb (Znth (i + 1) bs <=? 143)
    (andb (is_utf8_cont (Znth (i + 2) bs))
    (andb (is_utf8_cont (Znth (i + 3) bs)) (utf8_valid_bytes (sublist (i + 4) len bs))))).
Proof.
  intros Hlen Hi Hb0 Hrem.
  rewrite (sublist_cons_nth bs i len Hlen Hi).
  rewrite (sublist_cons_nth bs (i + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1) len Hlen ltac:(lia)).
  rewrite (sublist_cons_nth bs (i + 1 + 1 + 1) len Hlen ltac:(lia)).
  replace (i + 1 + 1) with (i + 2) by lia.
  replace (i + 2 + 1) with (i + 3) by lia.
  replace (i + 3 + 1) with (i + 4) by lia.
  rewrite utf8_valid_bytes_unfold at 1. cbn [utf8_valid_aux].
  rewrite Hb0. cbn -[utf8_valid_aux sublist length Znth is_utf8_cont].
  f_equal; f_equal; f_equal; f_equal. unfold utf8_valid_bytes. apply utf8_valid_aux_extra; simpl; lia.
Qed.

(* ========================================================================= *)
(* 1. keel_cabi_check_rune                                                   *)
(* ========================================================================= *)

Lemma body_cabi_check_rune :
  semax_body Vprog Gprog_cabi_check f_keel_cabi_check_rune cabi_check_rune_spec.
Proof.
  start_function.
  forward_if.
  - forward. entailer!.
    unfold is_valid_rune_z.
    replace (r <=? 1114111) with false by (symmetry; apply Z.leb_gt; rep_lia).
    reflexivity.
  - forward_if (temp _t'1 (Vint (Int.repr (if andb (Z.leb 55296 r) (Z.leb r 57343) then 1 else 0)))).
    + forward. entailer!.
      replace (55296 <=? r) with true by (symmetry; apply Z.leb_le; rep_lia).
      simpl. destruct (r <=? 57343) eqn:Hle.
      * rewrite Z.leb_le in Hle. destruct (zlt 57343 r); [lia | reflexivity].
      * rewrite Z.leb_gt in Hle. destruct (zlt 57343 r); [reflexivity | lia].
    + forward. entailer!.
      replace (55296 <=? r) with false by (symmetry; apply Z.leb_gt; rep_lia).
      reflexivity.
    + forward_if.
      * forward. entailer!.
        unfold is_valid_rune_z.
        destruct (andb (55296 <=? r) (r <=? 57343)) eqn:Hs; [| contradiction].
        apply andb_true_iff in Hs as [Hlo Hhi].
        apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
        replace (r <? 55296) with false by (symmetry; apply Z.ltb_ge; lia).
        replace (57343 <? r) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite andb_false_r. reflexivity.
      * forward. entailer!.
        unfold is_valid_rune_z.
        destruct (andb (55296 <=? r) (r <=? 57343)) eqn:Hs; [discriminate |].
        replace (r <=? 1114111) with true by (symmetry; apply Z.leb_le; rep_lia).
        apply andb_false_iff in Hs as [Hlo | Hhi].
        { apply Z.leb_gt in Hlo. replace (r <? 55296) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
        { apply Z.leb_gt in Hhi. replace (57343 <? r) with true by (symmetry; apply Z.ltb_lt; lia). rewrite orb_true_r. reflexivity. }
Qed.

(* ========================================================================= *)
(* 2. cabi_check_fail                                                        *)
(* ========================================================================= *)

Lemma body_cabi_check_fail :
  semax_body Vprog Gprog_cabi_check f_cabi_check_fail cabi_check_fail_spec.
Proof.
  start_function.
  unfold opt_out_i32_any, opt_out_i32.
  destruct (eq_dec out_p nullval) as [-> | Hne].
  - rewrite ?if_true by reflexivity.
    forward_if (PROP () LOCAL (temp _out_err_code nullval; temp _code (Vint (Int.repr code))) SEP (emp)).
    + exfalso; congruence.
    + forward. entailer!.
    + forward.
  - rewrite ?if_false by exact Hne.
    assert_PROP (isptr out_p) by entailer!.
    forward_if (PROP () LOCAL (temp _out_err_code out_p; temp _code (Vint (Int.repr code)))
                       SEP (data_at Tsh tint (Vint (Int.repr code)) out_p)).
    + forward. entailer!.
    + exfalso; destruct out_p; simpl in *; try contradiction; try congruence.
    + forward. unfold opt_out_i32. rewrite if_false by exact Hne. entailer!.
Qed.

(* ========================================================================= *)
(* 3. keel_cabi_check_flex_align8                                            *)
(* ========================================================================= *)

Lemma body_cabi_check_flex_align8 :
  semax_body Vprog Gprog_cabi_check f_keel_cabi_check_flex_align8 cabi_check_flex_align8_spec.
Proof.
  start_function.
  destruct (eq_dec out_p nullval) as [-> | Hne].
  - rewrite ?if_true by reflexivity.
    forward_if.
    + forward.
    + exfalso; congruence.
  - rewrite ?if_false by exact Hne.
    assert_PROP (isptr out_p) by entailer!.
    forward_if.
    + exfalso; destruct out_p; simpl in *; try contradiction; try congruence.
    + forward_if (temp _t'1 (Vint (Int.repr
      (if andb (negb (Z.eqb esz 0)) (Z.ltb ((Int64.max_unsigned - off) / esz)%Z cnt) then 1 else 0)))).
      * forward.
        entailer!.
        assert (Hesz_nz : esz <> 0) by (intro; subst; contradiction).
        assert (Hdiv_eq : Int64.unsigned (Int64.divu (Int64.sub (Int64.repr (-1)) (Int64.repr off)) (Int64.repr esz))
                          = ((Int64.max_unsigned - off) / esz)%Z).
        { unfold Int64.divu, Int64.sub.
          replace (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned by reflexivity.
          rewrite (Int64.unsigned_repr off) by rep_lia.
          rewrite (Int64.unsigned_repr (Int64.max_unsigned - off)) by rep_lia.
          rewrite (Int64.unsigned_repr esz) by rep_lia.
          rewrite Int64.unsigned_repr by (split; [apply Z.div_pos; lia | apply Z.le_trans with (Int64.max_unsigned - off); [apply Z.div_le_upper_bound; nia | lia]]).
          reflexivity. }
        replace (esz =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        cbn [negb andb].
        unfold Int64.cmpu, Int64.ltu.
        replace (Int64.repr (-1 - off)) with (Int64.sub (Int64.repr (-1)) (Int64.repr off))
          by (unfold Int64.sub; replace (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned by reflexivity;
              rewrite (Int64.unsigned_repr off) by rep_lia;
              apply Int64.eqm_samerepr; unfold Int64.eqm, Zbits.eqmod; exists 1; unfold Int64.max_unsigned; ring).
        rewrite Int64.unsigned_repr by rep_lia.
        rewrite Hdiv_eq.
        destruct (zlt ((Int64.max_unsigned - off) / esz)%Z cnt) as [Hlt | Hge].
        -- replace (((Int64.max_unsigned - off) / esz <? cnt)%Z) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
        -- replace (((Int64.max_unsigned - off) / esz <? cnt)%Z) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
      * forward. entailer!.
        assert (Hesz0 : esz = 0).
        { apply (f_equal Int64.unsigned) in H7. rewrite Int64.unsigned_repr in H7 by rep_lia. exact H7. }
        rewrite Hesz0. reflexivity.
      * forward_if.
        -- assert (Hov : andb (negb (esz =? 0)) (((Int64.max_unsigned - off) / esz <? cnt)%Z) = true).
           { destruct (andb (negb (esz =? 0)) (((Int64.max_unsigned - off) / esz <? cnt)%Z)) eqn:E; [reflexivity |].
             unfold Z.div in E. rewrite E in *. exfalso; congruence. }
           forward. entailer!; unfold flex_align8_z; rewrite Hov; try reflexivity; cancel.
        -- assert (Hov : andb (negb (esz =? 0)) (((Int64.max_unsigned - off) / esz <? cnt)%Z) = false).
           { destruct (andb (negb (esz =? 0)) (((Int64.max_unsigned - off) / esz <? cnt)%Z)) eqn:E; [| reflexivity].
             unfold Z.div in E. rewrite E in *. exfalso; exact (Int.one_not_zero H7). }
           assert (Hbody_le : (cnt * esz <= Int64.max_unsigned - off)%Z).
           { apply andb_false_iff in Hov as [Hz | Hge].
             - apply negb_false_iff, Z.eqb_eq in Hz. rewrite Hz; lia.
             - apply Z.ltb_ge in Hge.
               destruct (Z.eq_dec esz 0) as [-> | Hnz]; [lia |].
               assert (Hesz_pos : 0 < esz) by lia.
               apply Z.le_trans with (esz * ((Int64.max_unsigned - off) / esz))%Z; [nia |].
               apply Z.mul_div_le; lia. }
           assert (Hbody_r : 0 <= (cnt * esz)%Z <= Int64.max_unsigned) by nia.
           assert (Hsz0_range : 0 <= (off + cnt * esz)%Z <= Int64.max_unsigned) by nia.
           forward. forward.
           assert (Hsz0_sub :
             Int64.unsigned (Int64.sub (Int64.repr (-1)) (Int64.repr (off + cnt * esz))) =
               (Int64.max_unsigned - (off + cnt * esz))%Z).
           { unfold Int64.sub.
             replace (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned by reflexivity.
             rewrite (Int64.unsigned_repr (off + cnt * esz)) by rep_lia.
             apply Int64.unsigned_repr; rep_lia. }
           assert (Hsz0_repr :
             Int64.add (Int64.repr off) (Int64.mul (Int64.repr cnt) (Int64.repr esz)) =
               Int64.repr (off + cnt * esz)).
           { unfold Int64.add, Int64.mul.
             rewrite (Int64.unsigned_repr cnt) by rep_lia.
             rewrite (Int64.unsigned_repr esz) by rep_lia.
             rewrite (Int64.unsigned_repr off) by rep_lia.
             rewrite (Int64.unsigned_repr (cnt * esz)) by rep_lia.
             reflexivity. }
           forward_if.
           { forward. entailer!;
             assert (Hext_lt : (Int64.max_unsigned - (off + cnt * esz) <? extra)%Z = true)
               by (apply Z.ltb_lt;
                   unfold Int64.ltu in *;
                   rewrite Hsz0_sub, (Int64.unsigned_repr extra) in * by rep_lia;
                   match goal with H : (if zlt _ _ then true else false) = true |- _ =>
                     destruct (zlt _ _); [lia | discriminate]
                   end);
             unfold flex_align8_z; rewrite Hov, Hext_lt; try reflexivity; cancel. }
           { forward.
             assert (Hextra_le : (extra <= Int64.max_unsigned - (off + cnt * esz))%Z).
             { match goal with H : Int64.ltu _ (Int64.repr extra) = false |- _ =>
                 rewrite Hsz0_repr in H; unfold Int64.ltu in H;
                 rewrite Hsz0_sub, (Int64.unsigned_repr extra) in H by rep_lia;
                 destruct (zlt (Int64.max_unsigned - (off + cnt * esz)) extra); [discriminate | lia]
               end. }
             assert (Hext_ge : (Int64.max_unsigned - (off + cnt * esz) <? extra)%Z = false)
               by (apply Z.ltb_ge; lia).
             set (sz1 := (off + cnt * esz + extra)%Z) in *.
             assert (Hsz1_range : 0 <= sz1 <= Int64.max_unsigned) by (subst sz1; lia).
             assert (Hsz1_eq :
               Int64.add (Int64.add (Int64.repr off) (Int64.mul (Int64.repr cnt) (Int64.repr esz))) (Int64.repr extra) =
               Int64.repr sz1).
             { rewrite Hsz0_repr. unfold Int64.add, sz1.
               rewrite (Int64.unsigned_repr (off + cnt * esz)) by rep_lia.
               rewrite (Int64.unsigned_repr extra) by rep_lia.
               reflexivity. }
             forward_if (temp _sz (Vlong (Int64.repr (if Z.ltb sz1 min_sz then min_sz else sz1)))).
             - forward. entailer!.
               replace (sz1 <? min_sz) with true
                 by (symmetry; apply Z.ltb_lt;
                     match goal with H : Int64.ltu _ _ = true |- _ =>
                       rewrite ?Hsz1_eq in H; unfold Int64.ltu in H;
                       rewrite (Int64.unsigned_repr sz1), (Int64.unsigned_repr min_sz) in H by rep_lia;
                       destruct (zlt sz1 min_sz); [lia | discriminate]
                     end).
               reflexivity.
             - forward. entailer!.
               replace (sz1 <? min_sz) with false
                 by (symmetry; apply Z.ltb_ge;
                     match goal with H : Int64.ltu _ _ = false |- _ =>
                       rewrite ?Hsz1_eq in H; unfold Int64.ltu in H;
                       rewrite (Int64.unsigned_repr sz1), (Int64.unsigned_repr min_sz) in H by rep_lia;
                       destruct (zlt sz1 min_sz); [discriminate | lia]
                     end).
               reflexivity.
             - set (sz2 := if Z.ltb sz1 min_sz then min_sz else sz1) in *.
               assert (Hsz2_range : 0 <= sz2 <= Int64.max_unsigned) by (subst sz2; destruct (sz1 <? min_sz); lia).
               forward_if.
               + assert (Hsz2_lt : (Int64.max_unsigned - 7 <? sz2)%Z = true).
                 { apply Z.ltb_lt.
                   replace (Int64.unsigned (Int64.sub (Int64.repr (-1)) (Int64.repr 7))) with (Int64.max_unsigned - 7)%Z in *
                     by (unfold Int64.sub; change (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned;
                         change (Int64.unsigned (Int64.repr 7)) with 7; symmetry; apply Int64.unsigned_repr; rep_lia).
                   rewrite (Int64.unsigned_repr sz2) in * by rep_lia. lia. }
                 forward. entailer!;
                   unfold flex_align8_z; rewrite Hov; fold sz1; rewrite Hext_ge; fold sz2; rewrite Hsz2_lt; try reflexivity; cancel.
               + assert (Hsz2_ge : (Int64.max_unsigned - 7 <? sz2)%Z = false).
                 { apply Z.ltb_ge.
                   replace (Int64.unsigned (Int64.sub (Int64.repr (-1)) (Int64.repr 7))) with (Int64.max_unsigned - 7)%Z in *
                     by (unfold Int64.sub; change (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned;
                         change (Int64.unsigned (Int64.repr 7)) with 7; symmetry; apply Int64.unsigned_repr; rep_lia).
                   rewrite (Int64.unsigned_repr sz2) in * by rep_lia. lia. }
                 forward. forward. entailer!;
                   unfold flex_align8_z; rewrite Hov; fold sz1; rewrite Hext_ge; fold sz2; rewrite Hsz2_ge; try cancel.
                 f_equal. f_equal.
                 assert (Hnot : Int64.not (Int64.repr 7) = Int64.repr (Z.lnot 7)).
                 { pose proof (Int64.eq_spec (Int64.not (Int64.repr 7)) (Int64.repr (Z.lnot 7))) as Heq.
                   change (Int64.eq (Int64.not (Int64.repr 7)) (Int64.repr (Z.lnot 7))) with true in Heq.
                   exact Heq. }
                 rewrite Hnot, Int64_and_repr_Z.
                 reflexivity. }
Qed.

(* ========================================================================= *)
(* 4. keel_cabi_check_utf8                                                   *)
(* ========================================================================= *)

Lemma zero_ext8_repr z :
  0 <= z <= 255 -> Int.zero_ext 8 (Int.repr z) = Int.repr z.
Proof.
  intros Hz. apply Int.same_bits_eq; intros n Hn.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt n 8); [reflexivity |].
  rewrite Int.testbit_repr by lia.
  symmetry. apply Z.bits_above_log2; [lia |].
  destruct (Z.eq_dec z 0) as [-> | Hnz]; [simpl; lia |].
  assert (Hlog : Z.log2 z < 8).
  { apply Z.log2_lt_pow2; [lia |]. change (2 ^ 8) with 256. lia. }
  lia.
Qed.

Lemma tc_val_Vubyte_Z z :
  0 <= z <= 255 -> tc_val tuchar (Vint (Int.repr z)).
Proof.
  intros Hz. unfold tc_val, tuchar. simpl.
  change Byte.max_unsigned with 255.
  rewrite Int.unsigned_repr by rep_lia.
  lia.
Qed.

Lemma bool_ne_zero_u (b : bool) :
  Int.repr (if b then 1 else 0) <> Int.zero -> b = true.
Proof. destruct b; [reflexivity | intro H; exfalso; apply H; reflexivity]. Qed.

Lemma bool_eq_zero_u (b : bool) :
  Int.repr (if b then 1 else 0) = Int.zero -> b = false.
Proof. destruct b; [intro H; exfalso; exact (Int.one_not_zero H) | reflexivity]. Qed.

Lemma inv_bool_ne_zero_u (b : bool) :
  Int.repr (if b then 0 else 1) <> Int.zero -> b = false.
Proof. destruct b; [intro H; exfalso; apply H; reflexivity | reflexivity]. Qed.

Lemma inv_bool_eq_zero_u (b : bool) :
  Int.repr (if b then 0 else 1) = Int.zero -> b = true.
Proof. destruct b; [reflexivity | intro H; exfalso; exact (Int.one_not_zero H)]. Qed.

Ltac u8_flag_true E :=
  match goal with
  | H : (if _ then 1%Z else 0%Z) <> 0%Z |- _ => rewrite E in H; exfalso; apply H; reflexivity
  | H : Int.repr (if _ then 1%Z else 0%Z) <> Int.zero |- _ => rewrite E in H; exfalso; apply H; reflexivity
  | H : (if _ then 0%Z else 1%Z) = 0%Z |- _ => rewrite E in H; exfalso; discriminate H
  | H : Int.repr (if _ then 0%Z else 1%Z) = Int.zero |- _ => rewrite E in H; exfalso; exact (Int.one_not_zero H)
  | H : _ <> _ |- _ => rewrite E in H; exfalso; apply H; reflexivity
  | H : _ = _ |- _ => rewrite E in H; exfalso; first [discriminate H | exact (Int.one_not_zero H)]
  end.

Ltac u8_flag_false E :=
  match goal with
  | H : (if _ then 1%Z else 0%Z) = 0%Z |- _ => rewrite E in H; exfalso; discriminate H
  | H : Int.repr (if _ then 1%Z else 0%Z) = Int.zero |- _ => rewrite E in H; exfalso; exact (Int.one_not_zero H)
  | H : (if _ then 0%Z else 1%Z) <> 0%Z |- _ => rewrite E in H; exfalso; apply H; reflexivity
  | H : Int.repr (if _ then 0%Z else 1%Z) <> Int.zero |- _ => rewrite E in H; exfalso; apply H; reflexivity
  | H : _ = _ |- _ => rewrite E in H; exfalso; first [discriminate H | exact (Int.one_not_zero H)]
  | H : _ <> _ |- _ => rewrite E in H; exfalso; apply H; reflexivity
  end.

Ltac load_u8 Hb :=
  forward;
  rewrite !Znth_map by (rewrite ?Zlength_map; lia);
  unfold Vubyte; rewrite byte_repr_range by exact Hb;
  try (entailer!; apply tc_val_Vubyte_Z; exact Hb);
  try rewrite (zero_ext8_repr _ Hb).

Ltac utf8_ret_norm Hne :=
  try (replace (Zlength _ =? 0) with false by (symmetry; apply Z.eqb_neq; lia));
  try (unfold is_null_b; rewrite if_false by exact Hne; simpl).

Lemma Int64_sub_unsigned_eq a b :
  0 <= b -> b <= a -> a <= Int64.max_unsigned ->
  Int64.unsigned (Int64.sub (Int64.repr a) (Int64.repr b)) = (a - b)%Z.
Proof.
  intros ? ? ?. unfold Int64.sub.
  rewrite (Int64.unsigned_repr a) by rep_lia.
  rewrite (Int64.unsigned_repr b) by rep_lia.
  apply Int64.unsigned_repr; rep_lia.
Qed.

Ltac bad_flag_any E :=
  exfalso;
  try rewrite E in *;
  match goal with
  | H : 0%Z <> 0%Z |- _ => apply H; reflexivity
  | H : 1%Z = 0%Z |- _ => discriminate H
  | H : Int.repr 0%Z <> Int.zero |- _ => apply H; reflexivity
  | H : Int.repr 1%Z = Int.zero |- _ => exact (Int.one_not_zero H)
  end.

Ltac bad_cont Hb Hc :=
  exfalso;
  match type of Hb with
  | 0 <= ?x <= 255 =>
      match goal with
      | H : Int.and (Int.repr x) (Int.repr 192) <> Int.repr 128 |- _ =>
          apply H; apply (is_utf8_cont_eq _ Hb); exact Hc
      end
  end.

Ltac good_cont Hb :=
  symmetry;
  match type of Hb with
  | 0 <= ?x <= 255 =>
      match goal with
      | H : Int.and (Int.repr x) (Int.repr 192) = Int.repr 128 |- _ =>
          apply (is_utf8_cont_eq _ Hb); exact H
      end
  end.

Lemma byte_range_Znth bs len i :
  Forall (fun b => 0 <= b <= 255) bs -> Zlength bs = len -> 0 <= i < len ->
  0 <= Znth i bs <= 255.
Proof.
  intros Hfa Hlen Hi. rewrite Forall_forall in Hfa.
  apply Hfa, Znth_In. lia.
Qed.

Lemma body_cabi_check_utf8 :
  semax_body Vprog Gprog_cabi_check f_keel_cabi_check_utf8 cabi_check_utf8_spec.
Proof.
  start_function.
  forward_if.
  - assert (Hlen0 : len = 0).
    { match goal with H : Int64.repr len = Int64.repr 0 |- _ =>
        apply (f_equal Int64.unsigned) in H; rewrite Int64.unsigned_repr in H by rep_lia; exact H
      | H : Int64.repr len = Int64.zero |- _ =>
        apply (f_equal Int64.unsigned) in H; rewrite Int64.unsigned_repr in H by rep_lia; exact H
      end. }
    forward.
  - assert (Hlen_pos : 0 < len)
      by first [ rep_lia
               | match goal with H : _ |- _ => assert (len <> 0) by (intro; subst; congruence); lia end
               | match goal with H : Int64.repr len <> _ |- _ =>
                   assert (len <> 0) by (intro; subst; apply H; reflexivity); lia end ].
    replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    simpl.
    destruct (eq_dec data nullval) as [-> | Hne].
    + unfold is_null_b. rewrite if_true by reflexivity. simpl.
      forward_if.
      * forward. entailer!;
          replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
          unfold is_null_b; rewrite if_true by reflexivity; simpl; try reflexivity; cancel.
      * exfalso; congruence.
    + unfold is_null_b. rewrite if_false by exact Hne. simpl.
      match goal with H : len = 0 \/ _ |- _ =>
        destruct H as [Hz | [Hdn | [Hblen Hbs]]]; [lia | contradiction |] end.
      assert_PROP (isptr data) by entailer!.
      forward_if.
      * exfalso; destruct data; simpl in *; try contradiction; try congruence.
      * forward. {
      forward_while
        (EX i : Z,
          PROP (0 <= i <= len;
                utf8_valid_bytes bs = utf8_valid_bytes (sublist i len bs))
          LOCAL (temp _i (Vlong (Int64.repr i));
                 temp _data data;
                 temp _len (Vlong (Int64.repr len)))
          SEP (data_at sh (tarray tuchar len) (map Vubyte (map Byte.repr bs)) data)).
      * Exists 0. entailer!. rewrite sublist_same by lia. reflexivity.
      * entailer!.
      * (* Loop body: 0 <= i < len *)
        assert (Hi : 0 <= i < len)
          by first [ rep_lia
                   | match goal with H : Int64.ltu _ _ = true |- _ =>
                       unfold Int64.ltu in H; rewrite ?Int64.unsigned_repr in H by rep_lia;
                       destruct (zlt i len); [lia | discriminate] end
                   | match goal with H : Int64.unsigned _ < Int64.unsigned _ |- _ =>
                       rewrite ?Int64.unsigned_repr in H by rep_lia; lia end ].
        assert (Hb0r : 0 <= Znth i bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
        forward.
        all: rewrite !Znth_map by (rewrite ?Zlength_map; lia).
        all: unfold Vubyte; rewrite byte_repr_range by exact Hb0r.
        try (entailer!; apply tc_val_Vubyte_Z; exact Hb0r).
        forward.
        rewrite (zero_ext8_repr (Znth i bs) Hb0r).
        (* Case 1: b0 < 0x80 *)
        forward_if.
        { forward. Exists (i + 1). entailer!.
          rewrite H5. apply utf8_step_ascii; [first [exact Hblen | reflexivity] | exact Hi |
            rewrite ?zero_ext8_repr in * by lia; rewrite ?Int.unsigned_repr in * by rep_lia; lia]. }
        assert (Hb0_ge128 : 128 <= Znth i bs)
          by (rewrite ?zero_ext8_repr in * by lia; rewrite ?Int.unsigned_repr in * by rep_lia; lia).
        (* Case 2: 0xC2 <= b0 <= 0xDF *)
        forward_if (temp _t'8 (Vint (Int.repr (if andb (194 <=? Znth i bs) (Znth i bs <=? 223) then 1 else 0)))).
        { forward. entailer!.
          replace (194 <=? Znth i bs) with true by (symmetry; apply Z.leb_le; rewrite ?zero_ext8_repr in * by lia; rewrite ?Int.unsigned_repr in * by rep_lia; rep_lia).
          simpl. destruct (Znth i bs <=? 223) eqn:Hle.
          - apply Z.leb_le in Hle. destruct (zlt 223 (Znth i bs)); [lia | reflexivity].
          - apply Z.leb_gt in Hle. destruct (zlt 223 (Znth i bs)); [reflexivity | lia]. }
        { forward. entailer!.
          replace (194 <=? Znth i bs) with false by (symmetry; apply Z.leb_gt; rep_lia).
          reflexivity. }
        (* 2-byte UTF-8 *)
        forward_if.
                { assert (H2b : andb (194 <=? Znth i bs) (Znth i bs <=? 223) = true).
          { destruct (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) eqn:E; [reflexivity |].
            exfalso; apply H7'; rewrite ?E; reflexivity. }
          apply andb_true_iff in H2b as [Hlo Hhi]. apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_2_short bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia)
              ltac:(unfold Int64.sub in *; rewrite ?Int64.unsigned_repr in * by rep_lia; lia)).
            reflexivity. }
          assert (Hrem : 2 <= len - i)
            by (try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia;
                rewrite (Int64.unsigned_repr 2) in * by rep_lia;
                lia).
          assert (Hb1r : 0 <= Znth (i + 1) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          load_u8 Hb1r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_2 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia) Hrem).
            destruct (is_utf8_cont (Znth (i + 1) bs)) eqn:Hc; [| reflexivity].
            exfalso. apply H9. rewrite ?zero_ext8_repr by exact Hb1r. apply (is_utf8_cont_eq _ Hb1r); exact Hc. }
          forward. Exists (i + 2). entailer!.
          rewrite H5, (utf8_step_2 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia) Hrem).
          assert (Hc : is_utf8_cont (Znth (i + 1) bs) = true).
          { apply (is_utf8_cont_eq _ Hb1r). rewrite ?zero_ext8_repr in H9 by exact Hb1r. exact H9. }
          rewrite Hc. reflexivity. }
        (* Case 3: b0 == 0xE0 *)
        forward_if.
        { assert (Hb0_eq : Znth i bs = 224) by rep_lia.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_short bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia)
              ltac:(try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 3) in * by rep_lia; lia)).
            reflexivity. }
          assert (Hrem : 3 <= len - i)
            by (try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 3) in * by rep_lia; lia).
          assert (Hb1r : 0 <= Znth (i + 1) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb2r : 0 <= Znth (i + 2) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          load_u8 Hb1r.
          forward_if (temp _t'1 (Vint (Int.repr (if andb (160 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 191) then 0 else 1)))).
          { forward. entailer!.
            replace (160 <=? Znth (i + 1) bs) with false by (symmetry; apply Z.leb_gt; rep_lia). reflexivity. }
          { load_u8 Hb1r.
            forward. entailer!.
            replace (160 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; rep_lia).
            simpl. destruct (Znth (i + 1) bs <=? 191) eqn:Hle.
            - apply Z.leb_le in Hle. destruct (zlt 191 (Znth (i + 1) bs)); [lia | reflexivity].
            - apply Z.leb_gt in Hle. destruct (zlt 191 (Znth (i + 1) bs)); [reflexivity | lia]. }
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_e0 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            destruct (andb (160 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 191)) eqn:Hb; [bad_flag_any Hb |].
            apply andb_false_iff in Hb as [Hla | Hlb]; [rewrite Hla | rewrite Hlb, andb_false_r]; reflexivity. }
          assert (Hb1_ok : 160 <= Znth (i + 1) bs <= 191).
          { destruct (andb (160 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 191)) eqn:Hb; [| bad_flag_any Hb].
            apply andb_true_iff in Hb as [Hla Hlb]; apply Z.leb_le in Hla; apply Z.leb_le in Hlb; lia. }
          load_u8 Hb2r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_e0 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            replace (160 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
            replace (Znth (i + 1) bs <=? 191) with true by (symmetry; apply Z.leb_le; lia).
            simpl. destruct (is_utf8_cont (Znth (i + 2) bs)) eqn:Hc; [| reflexivity].
            exfalso. apply H11. apply (is_utf8_cont_eq _ Hb2r); exact Hc. }
          forward. Exists (i + 3). entailer!.
          rewrite H5, (utf8_step_3_e0 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
          replace (160 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
          replace (Znth (i + 1) bs <=? 191) with true by (symmetry; apply Z.leb_le; lia).
          replace (is_utf8_cont (Znth (i + 2) bs)) with true by (symmetry; apply (is_utf8_cont_eq _ Hb2r); exact H11).
          reflexivity. }
        (* Case 4: 0xE1..0xEC || 0xEE..0xEF *)
        forward_if (temp _t'6 (Vint (Int.repr (if andb (225 <=? Znth i bs) (Znth i bs <=? 236) then 1 else 0)))).
        { forward. entailer!.
          replace (225 <=? Znth i bs) with true by (symmetry; apply Z.leb_le; rep_lia).
          simpl. destruct (Znth i bs <=? 236) eqn:Hle.
          - apply Z.leb_le in Hle. destruct (zlt 236 (Znth i bs)); [lia | reflexivity].
          - apply Z.leb_gt in Hle. destruct (zlt 236 (Znth i bs)); [reflexivity | lia]. }
        { forward. entailer!.
          replace (225 <=? Znth i bs) with false by (symmetry; apply Z.leb_gt; rep_lia).
          reflexivity. }
        forward_if (temp _t'7 (Vint (Int.repr
          (if orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
                  (andb (238 <=? Znth i bs) (Znth i bs <=? 239)) then 1 else 0)))).
        { forward. entailer!.
          destruct (andb (225 <=? Znth i bs) (Znth i bs <=? 236)) eqn:E225; [reflexivity | bad_flag_any E225]. }
        { forward_if.
          - forward. forward. entailer!.
            destruct (andb (225 <=? Znth i bs) (Znth i bs <=? 236)) eqn:E225; [bad_flag_any E225 |].
            replace (238 <=? Znth i bs) with true by (symmetry; apply Z.leb_le; rep_lia).
            simpl. destruct (Znth i bs <=? 239) eqn:Hle.
            + apply Z.leb_le in Hle. destruct (zlt 239 (Znth i bs)); [lia | reflexivity].
            + apply Z.leb_gt in Hle. destruct (zlt 239 (Znth i bs)); [reflexivity | lia].
          - forward. entailer!.
            destruct (andb (225 <=? Znth i bs) (Znth i bs <=? 236)) eqn:E225; [bad_flag_any E225 |].
            replace (238 <=? Znth i bs) with false by (symmetry; apply Z.leb_gt; rep_lia).
            reflexivity. }
        forward_if.
        { assert (Hmid : 225 <= Znth i bs <= 236 \/ 238 <= Znth i bs <= 239).
          { destruct (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
                          (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) eqn:Hm; [| bad_flag_any Hm].
            apply orb_true_iff in Hm as [Hm1 | Hm2];
            [ apply andb_true_iff in Hm1 as [Ha Hb]; left; apply Z.leb_le in Ha; apply Z.leb_le in Hb; lia
            | apply andb_true_iff in Hm2 as [Hc Hd]; right; apply Z.leb_le in Hc; apply Z.leb_le in Hd; lia ]. }
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_short bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia)
              ltac:(try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 3) in * by rep_lia; lia)).
            reflexivity. }
          assert (Hrem : 3 <= len - i)
            by (try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 3) in * by rep_lia; lia).
          assert (Hb1r : 0 <= Znth (i + 1) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb2r : 0 <= Znth (i + 2) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          load_u8 Hb1r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_mid bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hmid Hrem).
            destruct (is_utf8_cont (Znth (i + 1) bs)) eqn:Hc; [| reflexivity].
            exfalso. apply H11. apply (is_utf8_cont_eq _ Hb1r); exact Hc. }
          load_u8 Hb2r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_mid bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hmid Hrem).
            destruct (is_utf8_cont (Znth (i + 2) bs)) eqn:Hc;
            [ exfalso; apply H12; apply (is_utf8_cont_eq _ Hb2r); exact Hc
            | simpl; rewrite ?andb_false_r; reflexivity ]. }
          forward. Exists (i + 3). entailer!.
          rewrite H5, (utf8_step_3_mid bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hmid Hrem).
          replace (is_utf8_cont (Znth (i + 1) bs)) with true by (symmetry; apply (is_utf8_cont_eq _ Hb1r); exact H11).
          replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
          reflexivity. }
        (* Case 5: b0 == 0xED *)
        forward_if.
        { assert (Hb0_eq : Znth i bs = 237) by rep_lia.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_short bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia)
              ltac:(try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 3) in * by rep_lia; lia)).
            reflexivity. }
          assert (Hrem : 3 <= len - i)
            by (try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 3) in * by rep_lia; lia).
          assert (Hb1r : 0 <= Znth (i + 1) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb2r : 0 <= Znth (i + 2) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          load_u8 Hb1r.
          forward_if (temp _t'2 (Vint (Int.repr (if andb (128 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 159) then 0 else 1)))).
          { forward. entailer!.
            replace (128 <=? Znth (i + 1) bs) with false by (symmetry; apply Z.leb_gt; rep_lia). reflexivity. }
          { load_u8 Hb1r.
            forward. entailer!.
            replace (128 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; rep_lia).
            simpl. destruct (Znth (i + 1) bs <=? 159) eqn:Hle.
            - apply Z.leb_le in Hle. destruct (zlt 159 (Znth (i + 1) bs)); [lia | reflexivity].
            - apply Z.leb_gt in Hle. destruct (zlt 159 (Znth (i + 1) bs)); [reflexivity | lia]. }
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_ed bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            destruct (andb (128 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 159)) eqn:Hb; [bad_flag_any Hb |].
            apply andb_false_iff in Hb as [Hla | Hlb]; [rewrite Hla | rewrite Hlb, andb_false_r]; reflexivity. }
          assert (Hb1_ok : 128 <= Znth (i + 1) bs <= 159).
          { destruct (andb (128 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 159)) eqn:Hb; [| bad_flag_any Hb].
            apply andb_true_iff in Hb as [Hla Hlb]; apply Z.leb_le in Hla; apply Z.leb_le in Hlb; lia. }
          load_u8 Hb2r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_3_ed bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            replace (128 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
            replace (Znth (i + 1) bs <=? 159) with true by (symmetry; apply Z.leb_le; lia).
            simpl. destruct (is_utf8_cont (Znth (i + 2) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb2r Hc. }
          forward. Exists (i + 3). entailer!.
          rewrite H5, (utf8_step_3_ed bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
          replace (128 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
          replace (Znth (i + 1) bs <=? 159) with true by (symmetry; apply Z.leb_le; lia).
          replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
          reflexivity. }
        (* Case 6: b0 == 0xF0 *)
        forward_if.
        { assert (Hb0_eq : Znth i bs = 240) by rep_lia.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_short bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia)
              ltac:(try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 4) in * by rep_lia; lia)).
            reflexivity. }
          assert (Hrem : 4 <= len - i)
            by (try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 4) in * by rep_lia; lia).
          assert (Hb1r : 0 <= Znth (i + 1) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb2r : 0 <= Znth (i + 2) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb3r : 0 <= Znth (i + 3) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          load_u8 Hb1r.
          forward_if (temp _t'3 (Vint (Int.repr (if andb (144 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 191) then 0 else 1)))).
          { forward. entailer!.
            replace (144 <=? Znth (i + 1) bs) with false by (symmetry; apply Z.leb_gt; rep_lia). reflexivity. }
          { load_u8 Hb1r.
            forward. entailer!.
            replace (144 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; rep_lia).
            simpl. destruct (Znth (i + 1) bs <=? 191) eqn:Hle.
            - apply Z.leb_le in Hle. destruct (zlt 191 (Znth (i + 1) bs)); [lia | reflexivity].
            - apply Z.leb_gt in Hle. destruct (zlt 191 (Znth (i + 1) bs)); [reflexivity | lia]. }
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_f0 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            destruct (andb (144 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 191)) eqn:Hb; [bad_flag_any Hb |].
            apply andb_false_iff in Hb as [Hla | Hlb]; [rewrite Hla | rewrite Hlb, andb_false_r]; reflexivity. }
          assert (Hb1_ok : 144 <= Znth (i + 1) bs <= 191).
          { destruct (andb (144 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 191)) eqn:Hb; [| bad_flag_any Hb].
            apply andb_true_iff in Hb as [Hla Hlb]; apply Z.leb_le in Hla; apply Z.leb_le in Hlb; lia. }
          load_u8 Hb2r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_f0 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            replace (144 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
            replace (Znth (i + 1) bs <=? 191) with true by (symmetry; apply Z.leb_le; lia).
            simpl. destruct (is_utf8_cont (Znth (i + 2) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb2r Hc. }
          load_u8 Hb3r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_f0 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            replace (144 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
            replace (Znth (i + 1) bs <=? 191) with true by (symmetry; apply Z.leb_le; lia).
            replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
            simpl. destruct (is_utf8_cont (Znth (i + 3) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb3r Hc. }
          forward. Exists (i + 4). entailer!.
          rewrite H5, (utf8_step_4_f0 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
          replace (144 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
          replace (Znth (i + 1) bs <=? 191) with true by (symmetry; apply Z.leb_le; lia).
          replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
          replace (is_utf8_cont (Znth (i + 3) bs)) with true by (good_cont Hb3r).
          reflexivity. }
        (* Case 7: 0xF1..0xF3 *)
        forward_if (temp _t'5 (Vint (Int.repr (if andb (241 <=? Znth i bs) (Znth i bs <=? 243) then 1 else 0)))).
        { forward. entailer!.
          replace (241 <=? Znth i bs) with true by (symmetry; apply Z.leb_le; rep_lia).
          simpl. destruct (Znth i bs <=? 243) eqn:Hle.
          - apply Z.leb_le in Hle. destruct (zlt 243 (Znth i bs)); [lia | reflexivity].
          - apply Z.leb_gt in Hle. destruct (zlt 243 (Znth i bs)); [reflexivity | lia]. }
        { forward. entailer!.
          replace (241 <=? Znth i bs) with false by (symmetry; apply Z.leb_gt; rep_lia).
          reflexivity. }
        forward_if.
        { assert (Hmid : 241 <= Znth i bs <= 243).
          { destruct (andb (241 <=? Znth i bs) (Znth i bs <=? 243)) eqn:Hm; [| bad_flag_any Hm].
            apply andb_true_iff in Hm as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb; lia. }
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_short bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia)
              ltac:(try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 4) in * by rep_lia; lia)).
            reflexivity. }
          assert (Hrem : 4 <= len - i)
            by (try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 4) in * by rep_lia; lia).
          assert (Hb1r : 0 <= Znth (i + 1) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb2r : 0 <= Znth (i + 2) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb3r : 0 <= Znth (i + 3) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          load_u8 Hb1r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_mid bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hmid Hrem).
            destruct (is_utf8_cont (Znth (i + 1) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb1r Hc. }
          load_u8 Hb2r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_mid bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hmid Hrem).
            replace (is_utf8_cont (Znth (i + 1) bs)) with true by (good_cont Hb1r).
            destruct (is_utf8_cont (Znth (i + 2) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb2r Hc. }
          load_u8 Hb3r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_mid bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hmid Hrem).
            replace (is_utf8_cont (Znth (i + 1) bs)) with true by (good_cont Hb1r).
            replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
            destruct (is_utf8_cont (Znth (i + 3) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb3r Hc. }
          forward. Exists (i + 4). entailer!.
          rewrite H5, (utf8_step_4_mid bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hmid Hrem).
          replace (is_utf8_cont (Znth (i + 1) bs)) with true by (good_cont Hb1r).
          replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
          replace (is_utf8_cont (Znth (i + 3) bs)) with true by (good_cont Hb3r).
          reflexivity. }
        (* Case 8: b0 == 0xF4 *)
        forward_if.
        { assert (Hb0_eq : Znth i bs = 244) by rep_lia.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_short bs i _ ltac:(first [exact Hblen | reflexivity]) Hi ltac:(lia)
              ltac:(try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 4) in * by rep_lia; lia)).
            reflexivity. }
          assert (Hrem : 4 <= len - i)
            by (try rewrite (Int64_sub_unsigned_eq _ i) in * by lia; try rewrite (Int64.unsigned_repr (_ - i)) in * by lia; rewrite (Int64.unsigned_repr 4) in * by rep_lia; lia).
          assert (Hb1r : 0 <= Znth (i + 1) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb2r : 0 <= Znth (i + 2) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          assert (Hb3r : 0 <= Znth (i + 3) bs <= 255) by (apply (byte_range_Znth bs len _ Hbs Hblen); lia).
          load_u8 Hb1r.
          forward_if (temp _t'4 (Vint (Int.repr (if andb (128 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 143) then 0 else 1)))).
          { forward. entailer!.
            replace (128 <=? Znth (i + 1) bs) with false by (symmetry; apply Z.leb_gt; rep_lia). reflexivity. }
          { load_u8 Hb1r.
            forward. entailer!.
            replace (128 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; rep_lia).
            simpl. destruct (Znth (i + 1) bs <=? 143) eqn:Hle.
            - apply Z.leb_le in Hle. destruct (zlt 143 (Znth (i + 1) bs)); [lia | reflexivity].
            - apply Z.leb_gt in Hle. destruct (zlt 143 (Znth (i + 1) bs)); [reflexivity | lia]. }
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_f4 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            destruct (andb (128 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 143)) eqn:Hb; [bad_flag_any Hb |].
            apply andb_false_iff in Hb as [Hla | Hlb]; [rewrite Hla | rewrite Hlb, andb_false_r]; reflexivity. }
          assert (Hb1_ok : 128 <= Znth (i + 1) bs <= 143).
          { destruct (andb (128 <=? Znth (i + 1) bs) (Znth (i + 1) bs <=? 143)) eqn:Hb; [| bad_flag_any Hb].
            apply andb_true_iff in Hb as [Hla Hlb]; apply Z.leb_le in Hla; apply Z.leb_le in Hlb; lia. }
          load_u8 Hb2r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_f4 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            replace (128 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
            replace (Znth (i + 1) bs <=? 143) with true by (symmetry; apply Z.leb_le; lia).
            simpl. destruct (is_utf8_cont (Znth (i + 2) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb2r Hc. }
          load_u8 Hb3r.
          forward_if.
          { forward. entailer!; utf8_ret_norm Hne; try cancel.
            rewrite H5, (utf8_step_4_f4 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
            replace (128 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
            replace (Znth (i + 1) bs <=? 143) with true by (symmetry; apply Z.leb_le; lia).
            replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
            simpl. destruct (is_utf8_cont (Znth (i + 3) bs)) eqn:Hc; [| reflexivity].
            bad_cont Hb3r Hc. }
          forward. Exists (i + 4). entailer!.
          rewrite H5, (utf8_step_4_f4 bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hb0_eq Hrem).
          replace (128 <=? Znth (i + 1) bs) with true by (symmetry; apply Z.leb_le; lia).
          replace (Znth (i + 1) bs <=? 143) with true by (symmetry; apply Z.leb_le; lia).
          replace (is_utf8_cont (Znth (i + 2) bs)) with true by (good_cont Hb2r).
          replace (is_utf8_cont (Znth (i + 3) bs)) with true by (good_cont Hb3r).
          reflexivity. }
        (* Invalid lead byte *)
        forward. entailer!; utf8_ret_norm Hne; try cancel.
        assert (Hbad : (128 <= Znth i bs <= 193) \/ 245 <= Znth i bs).
        { (* Deduce directly from the negated guards *)
          destruct (andb (194 <=? Znth i bs) (Znth i bs <=? 223)) eqn:C2; [bad_flag_any C2 |].
          destruct (orb (andb (225 <=? Znth i bs) (Znth i bs <=? 236))
                        (andb (238 <=? Znth i bs) (Znth i bs <=? 239))) eqn:C4; [bad_flag_any C4 |].
          destruct (andb (241 <=? Znth i bs) (Znth i bs <=? 243)) eqn:C7; [bad_flag_any C7 |].
          lia. }
        rewrite H5, (utf8_step_bad_lead bs i _ ltac:(first [exact Hblen | reflexivity]) Hi Hbad).
        reflexivity.
      * (* Loop exit: i = len *)
        forward. entailer!; utf8_ret_norm Hne; try cancel.
        assert (Heq : i = Zlength bs)
          by (first [ rep_lia
                    | match goal with H : Int64.ltu _ _ = false |- _ =>
                        unfold Int64.ltu in H; rewrite !Int64.unsigned_repr in H by rep_lia;
                        destruct (zlt i (Zlength bs)); [discriminate | lia] end ]).
        rewrite Heq, sublist_nil in H5. rewrite H5. reflexivity. }
Qed.
