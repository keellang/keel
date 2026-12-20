(** FV-3b Part 2: Deductive VST 3.2beta verification of
    - `keel_gc_core_cheney_next` (scan < free_idx and empty worklist)
    - `keel_gc_core_mark_slot` (NULL, already marked, worklist full -1, mark+enqueue 1)
    - `keel_gc_core_sweep_step` (NULL end, marked retain+unmark, unmarked unlink)
    - `keel_gc_core_write_barrier` (NULL/self/non-old/old-child/already-rem 0,
      remset full -1, and record 1) *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.c11_spike.keel_gc_core_clight.
Require Import KeelProofs.fv3b.gc_core_specs.

(* ========================================================================= *)
(* Bitmask Helpers for uint8_t Flags                                         *)
(* ========================================================================= *)

Lemma Int_and_repr (x y : Z) :
  Int.and (Int.repr x) (Int.repr y) = Int.repr (Z.land x y).
Proof.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and, !Int.testbit_repr by lia.
  symmetry; apply Z.land_spec.
Qed.

Lemma Int_or_repr (x y : Z) :
  Int.or (Int.repr x) (Int.repr y) = Int.repr (Z.lor x y).
Proof.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_or, !Int.testbit_repr by lia.
  symmetry; apply Z.lor_spec.
Qed.

Lemma Z_land_byte_bound (fl bit : Z) :
  0 <= fl <= Byte.max_unsigned ->
  0 <= bit <= Byte.max_unsigned ->
  0 <= Z.land fl bit <= Byte.max_unsigned.
Proof.
  intros Hfl Hbit.
  split.
  - apply Z.land_nonneg; left; lia.
  - assert (Hones : Z.land fl bit <= Z.ones 8).
    { change (Z.ones 8) with 255.
      assert (Hle : Z.land fl bit < 2 ^ 8).
      { rewrite <- (Z.mod_small (Z.land fl bit) (2 ^ 8)).
        - apply Z.mod_pos_bound; lia.
        - split; [apply Z.land_nonneg; left; lia |].
          apply Z.log2_lt_cancel.
          destruct (Z.eq_dec (Z.land fl bit) 0) as [-> | Hnz]; [simpl; lia |].
          assert (Hlt : Z.log2 (Z.land fl bit) <= Z.min (Z.log2 fl) (Z.log2 bit)).
          { apply Z.log2_land; lia. }
          assert (Hfl8 : Z.log2 fl < 8).
          { apply Z.log2_lt_pow2; [| change (2 ^ 8) with 256; rep_lia].
            destruct (Z.eq_dec fl 0); [subst; rewrite Z.land_0_l in Hnz; contradiction | lia]. }
          simpl; lia. }
      lia. }
    change (Z.ones 8) with Byte.max_unsigned in Hones.
    exact Hones.
Qed.

Lemma Z_lor_byte_bound (fl bit : Z) :
  0 <= fl <= Byte.max_unsigned ->
  0 <= bit <= Byte.max_unsigned ->
  0 <= Z.lor fl bit <= Byte.max_unsigned.
Proof.
  intros Hfl Hbit.
  split.
  - apply Z.lor_nonneg; lia.
  - destruct (Z.eq_dec (Z.lor fl bit) 0) as [-> | Hnz]; [rep_lia |].
    assert (Hnn : 0 <= Z.lor fl bit) by (apply Z.lor_nonneg; lia).
    assert (Hlt : Z.lor fl bit < 2 ^ 8).
    { apply Z.log2_lt_pow2; [lia |].
      rewrite Z.log2_lor by lia.
      apply Z.max_lub_lt.
      - destruct (Z.eq_dec fl 0) as [-> | Hflnz]; [simpl; lia |].
        apply Z.log2_lt_pow2; [lia | change (2 ^ 8) with 256; rep_lia].
      - destruct (Z.eq_dec bit 0) as [-> | Hbitnz]; [simpl; lia |].
        apply Z.log2_lt_pow2; [lia | change (2 ^ 8) with 256; rep_lia]. }
    change (2 ^ 8) with (Byte.max_unsigned + 1) in Hlt.
    lia.
Qed.

Lemma Int_and_byte_zero_iff (fl bit : Z) :
  0 <= fl <= Byte.max_unsigned ->
  0 <= bit <= Byte.max_unsigned ->
  Int.eq (Int.and (Int.repr fl) (Int.repr bit)) Int.zero = negb (flags_has fl bit).
Proof.
  intros Hfl Hbit.
  unfold flags_has, Int.eq.
  rewrite Int_and_repr, Int.unsigned_zero.
  pose proof (Z_land_byte_bound fl bit Hfl Hbit).
  rewrite Int.unsigned_repr by rep_lia.
  destruct (Z.eqb_spec (Z.land fl bit) 0), (zeq (Z.land fl bit) 0); try lia; reflexivity.
Qed.

Lemma Int_and_byte_eq_zero_iff (fl bit : Z) :
  0 <= fl <= Byte.max_unsigned ->
  0 <= bit <= Byte.max_unsigned ->
  (Int.and (Int.repr fl) (Int.repr bit) = Int.zero <-> flags_has fl bit = false).
Proof.
  intros Hfl Hbit.
  pose proof (Int_and_byte_zero_iff fl bit Hfl Hbit) as Heq.
  split; intros H.
  - rewrite H, Int.eq_true in Heq. destruct (flags_has fl bit); [discriminate | reflexivity].
  - rewrite H in Heq; simpl in Heq.
    pose proof (Int.eq_spec (Int.and (Int.repr fl) (Int.repr bit)) Int.zero) as Hs.
    rewrite Heq in Hs. exact Hs.
Qed.

Lemma byte_clear_marked (fl : Z) :
  0 <= fl <= Byte.max_unsigned ->
  Int.and (Int.repr fl) (Int.zero_ext 8 (Int.not (Int.repr 2))) =
  Int.repr (Z.land fl (Z.lnot KEEL_GC_CORE_MARKED_Z)).
Proof.
  intros Hfl.
  assert (Hmask : Int.zero_ext 8 (Int.not (Int.repr 2)) = Int.repr 253).
  { pose proof (Int.eq_spec (Int.zero_ext 8 (Int.not (Int.repr 2))) (Int.repr 253)) as Heq.
    change (Int.eq (Int.zero_ext 8 (Int.not (Int.repr 2))) (Int.repr 253)) with true in Heq.
    exact Heq. }
  rewrite Hmask, Int_and_repr.
  f_equal.
  apply Z.bits_inj'. intros n Hn.
  rewrite !Z.land_spec, Z.lnot_spec by lia.
  unfold KEEL_GC_CORE_MARKED_Z.
  destruct (Z_lt_dec n 8) as [Hlt | Hge].
  - f_equal.
    assert (Hcases : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7) by lia.
    destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; reflexivity.
  - assert (Hfl0 : Z.testbit fl n = false).
    { destruct (Z.eq_dec fl 0) as [-> | Hnz]; [apply Z.bits_0 |].
      apply Z.bits_above_log2; [lia |].
      assert (Hl : Z.log2 fl < 8).
      { apply Z.log2_lt_pow2; [lia | change (2 ^ 8) with 256; rep_lia]. }
      lia. }
    rewrite Hfl0. reflexivity.
Qed.

Lemma Z_land_lnot_byte_bound (fl bit : Z) :
  0 <= fl <= Byte.max_unsigned ->
  0 <= Z.land fl (Z.lnot bit) <= Byte.max_unsigned.
Proof.
  intros Hfl.
  split; [apply Z.land_nonneg; left; lia |].
  destruct (Z.eq_dec (Z.land fl (Z.lnot bit)) 0) as [-> | Hnz]; [rep_lia |].
  assert (Hnn : 0 <= Z.land fl (Z.lnot bit)) by (apply Z.land_nonneg; left; lia).
  assert (Hlt : Z.land fl (Z.lnot bit) < 2 ^ 8).
  { apply Z.log2_lt_pow2; [lia |].
    apply Z.lt_le_trans with (m := 8); [| lia].
    destruct (Z_lt_dec (Z.log2 (Z.land fl (Z.lnot bit))) 8) as [H8 | Hge]; [exact H8 |].
    exfalso.
    pose proof (Z.bit_log2 (Z.land fl (Z.lnot bit)) ltac:(lia)) as Hbit.
    rewrite Z.land_spec in Hbit.
    assert (Hfl0 : Z.testbit fl (Z.log2 (Z.land fl (Z.lnot bit))) = false).
    { destruct (Z.eq_dec fl 0) as [-> | Hflnz]; [apply Z.bits_0 |].
      apply Z.bits_above_log2; [lia |].
      assert (Hl : Z.log2 fl < 8) by (apply Z.log2_lt_pow2; [lia | change (2 ^ 8) with 256; rep_lia]).
      lia. }
    rewrite Hfl0 in Hbit. discriminate. }
  change (2 ^ 8) with (Byte.max_unsigned + 1) in Hlt.
  lia.
Qed.

Lemma Int_zero_ext_byte (fl : Z) :
  0 <= fl <= Byte.max_unsigned ->
  Int.zero_ext 8 (Int.repr fl) = Int.repr fl.
Proof.
  intros Hfl.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt i 8); [reflexivity |].
  rewrite Int.testbit_repr by lia.
  symmetry.
  destruct (Z.eq_dec fl 0) as [-> | Hnz]; [apply Z.bits_0 |].
  apply Z.bits_above_log2; [lia |].
  assert (Hl : Z.log2 fl < 8).
  { apply Z.log2_lt_pow2; [lia | change (2 ^ 8) with 256; rep_lia]. }
  lia.
Qed.

Ltac solve_flag_bool fl bit :=
  unfold Val.of_bool, bool2val, Int.eq, flags_has;
  rewrite ?Int_zero_ext_byte by rep_lia;
  rewrite ?Int_and_repr, ?Int.unsigned_zero;
  pose proof (Z_land_byte_bound fl bit ltac:(rep_lia) ltac:(rep_lia));
  rewrite ?Int.unsigned_repr by rep_lia;
  destruct (Z.eqb_spec (Z.land fl bit) 0), (zeq (Z.land fl bit) 0);
  try lia; reflexivity.

Ltac unfold_hdr :=
  unfold hdr_rep; cbn [hm_kind hm_res hm_res2 hm_size hm_next].

(* ========================================================================= *)
(* 1. keel_gc_core_cheney_next                                               *)
(* ========================================================================= *)

Lemma body_cheney_next :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_cheney_next cheney_next_spec.
Proof.
  start_function.
  destruct ws as [items_ptr entries scan free_idx cap]; fv3b_cbn_recs.
  forward.
  forward.
  forward_if.
  - forward.
    forward.
    forward.
    forward.
    + entailer!.
      apply Forall_Znth; [assumption | rep_lia].
    + forward.
      fv3b_cbn_recs.
      destruct (zlt scan free_idx); [| rep_lia].
      entailer!.
  - forward.
    fv3b_cbn_recs.
    destruct (zlt scan free_idx); [rep_lia |].
    entailer!.
Qed.

(* ========================================================================= *)
(* 2. keel_gc_core_mark_slot                                                 *)
(* ========================================================================= *)

Lemma body_mark_slot :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_mark_slot mark_slot_spec.
Proof.
  start_function.
  destruct shs as [[sh_obj sh_wl] sh_items].
  destruct m as [kind res res2 sz nxt].
  destruct ws as [items_ptr entries scan free_idx cap].
  fv3b_unpack_pre; fv3b_cbn_recs; Intros.
  destruct (eq_dec obj nullval) as [-> | Hnn].
  - (* Case 1: obj == NULL *)
    forward_if (temp _t'1 (Vint Int.one)).
    + forward. entailer!.
    + contradiction.
    + forward_if.
      * forward.
      * exfalso; simpl in *; try discriminate; try congruence; rep_lia.
  - (* Case 2: obj <> NULL *)
    unfold_hdr.
    forward_if (temp _t'1 (Val.of_bool (flags_has fl KEEL_GC_CORE_MARKED_Z))).
    + subst; contradiction.
    + forward.
      forward.
      entailer!.
      unfold KEEL_GC_CORE_MARKED_Z; solve_flag_bool fl 2.
    + forward_if.
      * assert (Hm : flags_has fl KEEL_GC_CORE_MARKED_Z = true)
          by (destruct (flags_has fl KEEL_GC_CORE_MARKED_Z); [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
        forward.
        fv3b_cbn_recs.
        unfold classify_mark; rewrite !if_false by exact Hnn; rewrite Hm.
        unfold_hdr; entailer!.
      * assert (Hnm : flags_has fl KEEL_GC_CORE_MARKED_Z = false)
          by (destruct (flags_has fl KEEL_GC_CORE_MARKED_Z); [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]).
        forward.
        forward.
        forward_if.
        -- assert (Hcl : classify_mark obj fl free_idx cap = MarkNeedStorage).
           { unfold classify_mark; rewrite if_false by exact Hnn; rewrite Hnm.
             destruct (Z.leb_spec cap free_idx); [reflexivity | rep_lia]. }
           forward.
           fv3b_cbn_recs; rewrite Hcl; try rewrite if_false by exact Hnn.
           unfold_hdr; entailer!.
        -- assert (Hlt : free_idx < cap) by rep_lia.
           assert (Hcl : classify_mark obj fl free_idx cap = MarkRecorded).
           { unfold classify_mark; rewrite if_false by exact Hnn; rewrite Hnm.
             destruct (Z.leb_spec cap free_idx); [lia | reflexivity]. }
           forward.
           forward.
           forward.
           forward.
           forward.
           forward.
           forward.
           fv3b_cbn_recs; rewrite Hcl.
           unfold_hdr; unfold KEEL_GC_CORE_MARKED_Z.
           pose proof (Z_lor_byte_bound fl 2 ltac:(rep_lia) ltac:(rep_lia)).
           rewrite ?Int_zero_ext_byte by rep_lia.
           rewrite ?Int_or_repr.
           rewrite ?Int_zero_ext_byte by rep_lia.
           entailer!;
             try (rewrite Int64.add_unsigned, !Int64.unsigned_repr by rep_lia; entailer!).
Qed.

(* ========================================================================= *)
(* 3. keel_gc_core_sweep_step                                                *)
(* ========================================================================= *)

Lemma body_sweep_step :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_sweep_step sweep_step_spec.
Proof.
  start_function.
  destruct shs as [[[sh_cp sh_cur] sh_old] sh_adv].
  destruct m as [kind res res2 sz nxt].
  destruct ost as [old_head old_count old_bytes].
  fv3b_unpack_pre; fv3b_cbn_recs; Intros.
  destruct (eq_dec cur nullval) as [-> | Hnn].
  - (* Case 1: cur == NULL *)
    forward.
    forward.
    forward_if.
    + forward.
      fv3b_cbn_recs.
      unfold classify_sweep; rewrite if_true by reflexivity.
      entailer!.
    + contradiction.
  - (* Case 2: cur <> NULL *)
    unfold_hdr.
    forward.
    forward.
    forward_if.
    + subst; contradiction.
    + forward.
      forward_if.
      * assert (Hm : flags_has fl KEEL_GC_CORE_MARKED_Z = true).
        { pose proof (Int_and_byte_eq_zero_iff fl KEEL_GC_CORE_MARKED_Z ltac:(lia) ltac:(unfold KEEL_GC_CORE_MARKED_Z; rep_lia)) as Hiff.
          unfold KEEL_GC_CORE_MARKED_Z in Hiff |- *.
          destruct (flags_has fl 2); [reflexivity |].
          exfalso.
          match goal with
          | Hnz : Int.and (Int.repr fl) (Int.repr 2) <> Int.zero |- _ =>
              apply Hnz; apply Hiff; reflexivity
          end. }
        assert (Hcl : classify_sweep cur fl = SweepRetain).
        { unfold classify_sweep; rewrite if_false by exact Hnn; rewrite Hm; reflexivity. }
        forward.
        forward.
        forward.
        forward.
        fv3b_cbn_recs; rewrite Hcl.
        unfold_hdr.
        pose proof (Z_land_lnot_byte_bound fl KEEL_GC_CORE_MARKED_Z ltac:(lia)).
        rewrite ?Int_zero_ext_byte by rep_lia.
        rewrite ?byte_clear_marked by lia.
        rewrite ?Int_zero_ext_byte by rep_lia.
        entailer!.
      * assert (Hnm : flags_has fl KEEL_GC_CORE_MARKED_Z = false).
        { pose proof (Int_and_byte_eq_zero_iff fl KEEL_GC_CORE_MARKED_Z ltac:(lia) ltac:(unfold KEEL_GC_CORE_MARKED_Z; rep_lia)) as Hiff.
          unfold KEEL_GC_CORE_MARKED_Z in Hiff |- *.
          apply Hiff.
          match goal with
          | Hz : Int.and (Int.repr fl) (Int.repr 2) = Int.zero |- _ => exact Hz
          end. }
        assert (Hcl : classify_sweep cur fl = SweepUnlink).
        { unfold classify_sweep; rewrite if_false by exact Hnn; rewrite Hnm; reflexivity. }
        assert (Hunl : 1 <= old_count /\ sz <= old_bytes).
        { match goal with H : classify_sweep cur fl = SweepUnlink -> _ |- _ => exact (H Hcl) end. }
        destruct Hunl as [Hcnt1 Hszle].
        forward.
        forward.
        forward.
        forward.
        forward.
        forward.
        forward.
        forward.
        forward.
        fv3b_cbn_recs; rewrite Hcl.
        unfold_hdr.
        entailer!.
Qed.

(* ========================================================================= *)
(* 4. keel_gc_core_write_barrier                                             *)
(* ========================================================================= *)

Lemma wb_self_noop (p : val) (fl : Z) :
  wb_should_record p p fl fl = false.
Proof.
  unfold wb_should_record.
  destruct (eq_dec p nullval); [reflexivity |].
  destruct (flags_has fl KEEL_GC_CORE_OLD_Z); reflexivity.
Qed.

Lemma body_write_barrier :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_write_barrier write_barrier_spec.
Proof.
  start_function.
  destruct shs as [[[sh_rs sh_entries] sh_owner] sh_child].
  destruct rs as [entries_ptr entries count cap].
  destruct om as [okind ores ores2 osz onext].
  destruct cm as [ckind cres cres2 csz cnext].
  fv3b_unpack_pre; fv3b_cbn_recs; Intros.
  destruct (eq_dec owner nullval) as [-> | Hon].
  - (* Case 1: owner == NULL *)
    assert (Hcl : classify_wb nullval child ofl cfl count cap = WbNoop)
      by (unfold classify_wb, wb_should_record; rewrite if_true by reflexivity; reflexivity).
    forward_if (temp _t'1 (Vint Int.one)).
    + forward. entailer!.
    + contradiction.
    + forward_if (temp _t'2 (Vint Int.one)).
      * forward. entailer!.
      * exfalso; simpl in *; try discriminate; try congruence; rep_lia.
      * forward_if (temp _t'3 (Vint Int.one)).
        -- forward. entailer!.
        -- exfalso; simpl in *; try discriminate; try congruence; rep_lia.
        -- forward_if (temp _t'4 (Vint Int.one)).
           ++ forward. entailer!.
           ++ exfalso; simpl in *; try discriminate; try congruence; rep_lia.
           ++ forward_if.
              ** forward.
                 fv3b_cbn_recs; rewrite Hcl.
                 entailer!.
              ** exfalso; simpl in *; try discriminate; try congruence; rep_lia.
  - unfold wb_objs_sep.
    destruct (eq_dec child nullval) as [-> | Hcn].
    + (* Case 2: owner <> NULL, child == NULL *)
      rewrite if_false by exact Hon.
      destruct (eq_dec owner nullval); [contradiction |].
      Intros.
      forward_if (temp _t'1 (Vint Int.one)).
      * contradiction.
      * forward. entailer!.
      * forward_if (temp _t'2 (Vint Int.one)).
        -- forward. entailer!.
        -- exfalso; simpl in *; try discriminate; try congruence; rep_lia.
        -- forward_if (temp _t'3 (Vint Int.one)).
           ++ forward. entailer!.
           ++ exfalso; simpl in *; try discriminate; try congruence; rep_lia.
           ++ forward_if (temp _t'4 (Vint Int.one)).
              ** forward. entailer!.
              ** exfalso; simpl in *; try discriminate; try congruence; rep_lia.
              ** forward_if.
                 --- assert (Hcl : classify_wb owner nullval ofl cfl count cap = WbNoop)
                       by (unfold classify_wb, wb_should_record; rewrite if_false by exact Hon; rewrite if_true by reflexivity; reflexivity).
                     forward.
                     fv3b_cbn_recs; rewrite Hcl.
                     unfold wb_objs_sep.
                     rewrite !if_false by exact Hon; rewrite !if_true by reflexivity.
                     entailer!.
                 --- exfalso; simpl in *; try discriminate; try congruence; rep_lia.
    + destruct (eq_dec owner child) as [Heqoc | Hneoc].
      * (* Case 3: owner == child <> NULL (self-store always no-op) *)
        assert (Hself : ofl = cfl /\ mkHdrMeta okind ores ores2 osz onext = mkHdrMeta ckind cres cres2 csz cnext)
          by (match goal with H : owner = child -> _ |- _ => exact (H Heqoc) end).
        destruct Hself as [Heqfl _].
        subst ofl child; rewrite if_false by exact Hon.
        assert_PROP (isptr owner) by entailer!.
        unfold_hdr.
        forward_if (temp _t'1 (Vint Int.zero)).
        -- contradiction.
        -- forward. entailer!.
           destruct owner; try contradiction; reflexivity.
        -- forward_if (temp _t'2 (Val.of_bool (negb (flags_has cfl KEEL_GC_CORE_OLD_Z)))).
           ++ exfalso; simpl in *; try discriminate; try congruence; rep_lia.
           ++ forward. forward. entailer!.
              unfold KEEL_GC_CORE_OLD_Z; solve_flag_bool cfl 1.
           ++ forward_if (temp _t'3 (Vint Int.one)).
              ** forward. entailer!.
              ** assert (Hold : flags_has cfl KEEL_GC_CORE_OLD_Z = true)
                   by (destruct (flags_has cfl KEEL_GC_CORE_OLD_Z); [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
                 forward. forward. entailer!.
                 unfold KEEL_GC_CORE_OLD_Z in Hold.
                 replace (Vint Int.one) with (Val.of_bool (flags_has cfl 1)) by (rewrite Hold; reflexivity).
                 solve_flag_bool cfl 1.
              ** forward_if (temp _t'4 (Vint Int.one)).
                 --- forward. entailer!.
                 --- exfalso; simpl in *; try discriminate; try congruence; rep_lia.
                 --- forward_if.
                     +++ forward.
                         fv3b_cbn_recs.
                         unfold classify_wb; rewrite wb_self_noop.
                         unfold wb_objs_sep; try (rewrite if_true by reflexivity); try (rewrite if_false by exact Hon).
                         unfold_hdr; entailer!.
                     +++ exfalso; simpl in *; try discriminate; try congruence; rep_lia.
      * (* Case 4: owner <> child, both non-NULL *)
        rewrite if_false by exact Hon.
        Intros.
        assert_PROP (isptr owner) by entailer!.
        assert_PROP (isptr child) by entailer!.
        unfold_hdr.
        forward_if (temp _t'1 (Vint Int.zero)).
        -- subst; contradiction.
        -- forward. entailer!.
           destruct child; try contradiction; reflexivity.
        -- forward_if (temp _t'2 (Val.of_bool (negb (flags_has ofl KEEL_GC_CORE_OLD_Z)))).
           ++ exfalso; simpl in *; try discriminate; try congruence; rep_lia.
           ++ forward. forward. entailer!.
              unfold KEEL_GC_CORE_OLD_Z; solve_flag_bool ofl 1.
           ++ set (b3 := orb (negb (flags_has ofl KEEL_GC_CORE_OLD_Z)) (flags_has cfl KEEL_GC_CORE_OLD_Z)).
              forward_if (temp _t'3 (Val.of_bool b3)).
              ** assert (Hno : flags_has ofl KEEL_GC_CORE_OLD_Z = false)
                   by (destruct (flags_has ofl KEEL_GC_CORE_OLD_Z); [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]).
                 forward. subst b3; rewrite Hno; entailer!.
              ** assert (Ho : flags_has ofl KEEL_GC_CORE_OLD_Z = true)
                   by (destruct (flags_has ofl KEEL_GC_CORE_OLD_Z); [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
                 forward. forward. entailer!.
                 subst b3; rewrite Ho; simpl.
                 unfold KEEL_GC_CORE_OLD_Z; solve_flag_bool cfl 1.
              ** set (b4 := orb b3 (flags_has ofl KEEL_GC_CORE_REMEMBERED_Z)).
                 forward_if (temp _t'4 (Val.of_bool b4)).
                 --- assert (Hb3t : b3 = true)
                       by (destruct b3; [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
                     forward. subst b4; rewrite Hb3t; entailer!.
                 --- assert (Hb3f : b3 = false)
                       by (destruct b3; [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]).
                     forward. forward. entailer!.
                     subst b4; rewrite Hb3f; simpl.
                     unfold KEEL_GC_CORE_REMEMBERED_Z; solve_flag_bool ofl 4.
                 --- assert (Hb4_wb : b4 = negb (wb_should_record owner child ofl cfl)).
                     { subst b4 b3; unfold wb_should_record.
                       rewrite !if_false by assumption.
                       destruct (flags_has ofl KEEL_GC_CORE_OLD_Z),
                                (flags_has cfl KEEL_GC_CORE_OLD_Z),
                                (flags_has ofl KEEL_GC_CORE_REMEMBERED_Z); reflexivity. }
                     forward_if.
                     +++ assert (Hb4t : b4 = true)
                           by (destruct b4; [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
                         assert (Hcl : classify_wb owner child ofl cfl count cap = WbNoop).
                         { unfold classify_wb; rewrite Hb4t in Hb4_wb.
                           destruct (wb_should_record owner child ofl cfl); [discriminate | reflexivity]. }
                         forward.
                         fv3b_cbn_recs; rewrite Hcl.
                         unfold wb_objs_sep; try (rewrite if_false by exact Hneoc); try (rewrite if_false by exact Hon); try (rewrite if_false by exact Hcn).
                         unfold_hdr; entailer!.
                     +++ assert (Hb4f : b4 = false)
                           by (destruct b4; [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]).
                         assert (Hwb : wb_should_record owner child ofl cfl = true).
                         { rewrite Hb4f in Hb4_wb; destruct (wb_should_record owner child ofl cfl); [reflexivity | discriminate]. }
                         forward.
                         forward.
                         forward_if.
                         *** assert (Hcl : classify_wb owner child ofl cfl count cap = WbNeedStorage).
                             { unfold classify_wb; rewrite Hwb.
                               destruct (Z.leb_spec cap count); [reflexivity | rep_lia]. }
                             forward.
                             fv3b_cbn_recs; rewrite Hcl.
                             unfold wb_objs_sep; try (rewrite if_false by exact Hneoc); try (rewrite if_false by exact Hon); try (rewrite if_false by exact Hcn).
                             unfold_hdr; entailer!.
                         *** assert (Hlt : count < cap) by rep_lia.
                             assert (Hcl : classify_wb owner child ofl cfl count cap = WbRecorded).
                             { unfold classify_wb; rewrite Hwb.
                               destruct (Z.leb_spec cap count); [lia | reflexivity]. }
                             forward.
                             forward.
                             forward.
                             forward.
                             forward.
                             forward.
                             forward.
                             fv3b_cbn_recs; rewrite Hcl.
                             unfold wb_objs_sep; try (rewrite if_false by exact Hneoc); try (rewrite if_false by exact Hon); try (rewrite if_false by exact Hcn).
                             unfold_hdr; unfold KEEL_GC_CORE_REMEMBERED_Z.
                             pose proof (Z_lor_byte_bound ofl 4 ltac:(rep_lia) ltac:(rep_lia)).
                             rewrite ?Int_zero_ext_byte by rep_lia.
                             rewrite ?Int_or_repr.
                             rewrite ?Int_zero_ext_byte by rep_lia.
                             entailer!;
                               try (rewrite Int64.add_unsigned, !Int64.unsigned_repr by rep_lia; entailer!).
Qed.
