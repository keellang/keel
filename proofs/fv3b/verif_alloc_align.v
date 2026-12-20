(** FV-3b Part 1: Deductive VST 3.2beta verification of
    - `keel_gc_core_checked_align8` (all inputs including < 24 and overflow)
    - `keel_gc_core_nursery_alloc` (all failure guards + aligned bump-alloc,
      zero-fill loop, header init, and zeroed raw_memvals trailing payload)
    - `keel_gc_core_poison_nursery` (full [0..cap) poison loop + used := 0) *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.c11_spike.keel_gc_core_clight.
Require Import KeelProofs.fv3b.gc_core_specs.

(* ========================================================================= *)
(* Pure Arithmetic Soundness of align8_z                                     *)
(* ========================================================================= *)

Lemma Int64_and_repr (x y : Z) :
  Int64.and (Int64.repr x) (Int64.repr y) = Int64.repr (Z.land x y).
Proof.
  apply Int64.same_bits_eq; intros i Hi.
  rewrite Int64.bits_and, !Int64.testbit_repr by lia.
  symmetry; apply Z.land_spec.
Qed.

Lemma Z_land_lnot_7 (x : Z) :
  0 <= x ->
  Z.land x (Z.lnot 7) = ((x / 8) * 8)%Z.
Proof.
  intros Hx.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lnot_spec by lia.
  replace (((x / 8) * 8)%Z) with (Z.shiftl (Z.shiftr x 3) 3).
  - rewrite Z.shiftl_spec by lia.
    destruct (Z_lt_dec n 3) as [Hlt | Hge].
    + assert (H7 : Z.testbit 7 n = true).
      { assert (Hn012 : n = 0 \/ n = 1 \/ n = 2) by lia.
        destruct Hn012 as [-> | [-> | ->]]; reflexivity. }
      rewrite H7, andb_false_r.
      symmetry. apply Z.testbit_neg_r; lia.
    + assert (H7 : Z.testbit 7 n = false).
      { apply Z.bits_above_log2; [lia | simpl; lia]. }
      rewrite H7, andb_true_r.
      rewrite Z.shiftr_spec by lia.
      replace (n - 3 + 3) with n by lia.
      reflexivity.
  - rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    reflexivity.
Qed.

Lemma align8_z_sound (sz : Z) :
  0 <= sz <= Int64.max_unsigned ->
  align8_clamped sz <= Int64.max_unsigned - 7 ->
  KEEL_HDR_SIZE_Z <= align8_z sz <= Int64.max_unsigned /\
  Z.land (align8_z sz) 7 = 0 /\
  align8_z sz mod 8 = 0 /\
  align8_clamped sz <= align8_z sz < align8_clamped sz + 8.
Proof.
  intros Hsz Hnoov.
  unfold align8_z, align8_clamped, KEEL_HDR_SIZE_Z in *.
  rewrite Z_land_lnot_7 by lia.
  pose proof (Z.div_mod (Z.max 24 sz + 7) 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (Z.max 24 sz + 7) 8 ltac:(lia)) as Hmb.
  assert (Hdiv : (((Z.max 24 sz + 7) / 8) * 8)%Z = Z.max 24 sz + 7 - (Z.max 24 sz + 7) mod 8) by lia.
  assert (Hmod : ((((Z.max 24 sz + 7) / 8) * 8)%Z) mod 8 = 0).
  { apply Z_mod_mult. }
  assert (Hland : Z.land ((((Z.max 24 sz + 7) / 8) * 8)%Z) 7 = 0).
  { change 7 with (Z.ones 3).
    rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8.
    exact Hmod. }
  assert (Hmax : Int64.max_unsigned = 18446744073709551615) by reflexivity.
  repeat split; try lia; try exact Hland; try exact Hmod.
Qed.

(* ========================================================================= *)
(* 1. keel_gc_core_checked_align8                                            *)
(* ========================================================================= *)

Lemma body_checked_align8 :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_checked_align8 checked_align8_spec.
Proof.
  start_function.
  forward_if (temp _size (Vlong (Int64.repr (align8_clamped size)))).
  - forward.
    entailer!.
    unfold align8_clamped, KEEL_HDR_SIZE_Z.
    rewrite Z.max_l by rep_lia. reflexivity.
  - forward.
    entailer!.
    unfold align8_clamped, KEEL_HDR_SIZE_Z.
    rewrite Z.max_r by rep_lia. reflexivity.
  - set (csz := align8_clamped size) in *.
    assert (Hcsz : 24 <= csz <= Int64.max_unsigned).
    { subst csz; unfold align8_clamped, KEEL_HDR_SIZE_Z; rep_lia. }
    forward_if.
    + forward.
      replace (Int64.unsigned (Int64.repr (-1 - 7))) with (Int64.max_unsigned - 7) in H0 by reflexivity.
      rewrite Int64.unsigned_repr in H0 by rep_lia.
      destruct (zlt (Int64.max_unsigned - 7) csz); [| lia].
      entailer!.
    + forward.
      forward.
      replace (Int64.unsigned (Int64.repr (-1 - 7))) with (Int64.max_unsigned - 7) in H0 by reflexivity.
      rewrite Int64.unsigned_repr in H0 by rep_lia.
      destruct (zlt (Int64.max_unsigned - 7) csz) as [Hov | Hnoov]; [lia |].
      entailer!.
      f_equal.
      unfold align8_z; fold csz.
      assert (Hnot : Int64.not (Int64.repr 7) = Int64.repr (Z.lnot 7)).
      { pose proof (Int64.eq_spec (Int64.not (Int64.repr 7)) (Int64.repr (Z.lnot 7))) as Heq.
        change (Int64.eq (Int64.not (Int64.repr 7)) (Int64.repr (Z.lnot 7))) with true in Heq.
        exact Heq. }
      rewrite Hnot, Int64_and_repr.
      reflexivity.
Qed.

(* ========================================================================= *)
(* 2. keel_gc_core_poison_nursery                                            *)
(* ========================================================================= *)

Lemma upd_Znth_Zrepeat_step {A : Type} `{Inhabitant A} (v : A) (i n : Z) (xs : list A) :
  0 <= i < n ->
  Zlength xs = n ->
  upd_Znth i (Zrepeat v i ++ sublist i n xs) v =
  Zrepeat v (i + 1) ++ sublist (i + 1) n xs.
Proof.
  intros Hi Hlen.
  rewrite upd_Znth_app2 by (rewrite Zlength_Zrepeat, Zlength_sublist; lia).
  rewrite Zlength_Zrepeat by lia.
  rewrite Z.sub_diag.
  rewrite (sublist_split i (i + 1) n xs) by lia.
  rewrite upd_Znth_app1 by (rewrite Zlength_sublist; lia).
  rewrite upd_Znth0_old by (rewrite Zlength_sublist; lia).
  rewrite Zlength_sublist by lia.
  replace (i + 1 - i) with 1 by lia.
  rewrite sublist_nil.
  change [v] with (Zrepeat v 1).
  rewrite app_assoc, Zrepeat_app by lia.
  reflexivity.
Qed.

Lemma body_poison_nursery :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_poison_nursery poison_nursery_spec.
Proof.
  start_function.
  destruct ar as [base cap used]; fv3b_cbn_recs.
  forward.
  forward_loop
    (EX i : Z,
      PROP (0 <= i <= cap)
      LOCAL (temp _i (Vlong (Int64.repr i));
             temp _arena arena;
             temp _poison_byte (Vint (Int.repr poison_byte)))
      SEP (data_at sh_ar t_arena
             (base, (Vlong (Int64.repr cap), Vlong (Int64.repr used))) arena;
           data_at sh_buf (tarray tuchar cap)
             (Zrepeat (Vint (Int.repr poison_byte)) i ++ sublist i cap old_bytes) base))
    break:
    (PROP ()
     LOCAL (temp _arena arena;
            temp _poison_byte (Vint (Int.repr poison_byte)))
     SEP (data_at sh_ar t_arena
            (base, (Vlong (Int64.repr cap), Vlong (Int64.repr used))) arena;
          data_at sh_buf (tarray tuchar cap)
            (Zrepeat (Vint (Int.repr poison_byte)) cap) base)).
  - Exists 0. entailer!.
    rewrite Zrepeat_0, app_nil_l, sublist_same by lia.
    entailer!.
  - Intros i.
    forward.
    forward_if.
    + assert (Hlt : i < cap) by rep_lia.
      forward.
      forward.
      forward.
      Exists (i + 1).
      entailer!.
      rewrite upd_Znth_Zrepeat_step by lia.
      entailer!.
    + forward.
      assert (Hi : i = cap) by rep_lia.
      subst i.
      rewrite sublist_nil, app_nil_r.
      entailer!.
  - forward.
    entailer!.
Qed.

(* ========================================================================= *)
(* 3. keel_gc_core_nursery_alloc                                             *)
(* ========================================================================= *)

Lemma land_7_eq_0_iff (x : Z) :
  0 <= x <= Int64.max_unsigned ->
  Int64.and (Int64.repr x) (Int64.repr 7) = Int64.zero <-> Z.land x 7 = 0.
Proof.
  intros Hx.
  rewrite Int64_and_repr.
  split; intros H.
  - apply (f_equal Int64.unsigned) in H.
    rewrite Int64.unsigned_zero in H.
    assert (Hb : 0 <= Z.land x 7 <= 7).
    { change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ 3) with 8. pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
      change (Z.ones 3) with 7. lia. }
    rewrite Int64.unsigned_repr in H by rep_lia.
    exact H.
  - rewrite H. reflexivity.
Qed.

Lemma body_nursery_alloc :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_nursery_alloc nursery_alloc_spec.
Proof.
  start_function.
  destruct ar as [base cap used]; fv3b_cbn_recs.
  set (b1 := orb (Z.ltb aligned_size KEEL_HDR_SIZE_Z)
                 (negb (Z.eqb (Z.land aligned_size 7) 0))).
  set (b2 := orb b1 (Z.ltb cap used)).
  set (b3 := negb (nursery_alloc_ok used cap aligned_size)).
  forward_if
    (PROP ()
     LOCAL (temp _t'1 (Val.of_bool b1);
            temp _arena arena;
            temp _kind (Vint (Int.repr kind));
            temp _aligned_size (Vlong (Int64.repr aligned_size)))
     SEP (data_at sh_ar t_arena
            (base, (Vlong (Int64.repr cap), Vlong (Int64.repr used))) arena;
          if zle used cap
          then data_at sh_buf (tarray tuchar (cap - used)) free_bytes (offset_val used base)
          else emp)).
  - forward.
    entailer!.
    subst b1; unfold KEEL_HDR_SIZE_Z in *.
    destruct (Z.ltb_spec aligned_size 24); [reflexivity | rep_lia].
  - forward.
    entailer!.
    subst b1; unfold KEEL_HDR_SIZE_Z, Val.of_bool, Int64.cmpu, Int64.eq in *.
    destruct (Z.ltb_spec aligned_size 24); [rep_lia |].
    assert (Hb : 0 <= Z.land aligned_size 7 <= 7).
    { change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
      change (2 ^ 3) with 8. pose proof (Z.mod_pos_bound aligned_size 8 ltac:(lia)).
      change (Z.ones 3) with 7. lia. }
    rewrite ?Int.unsigned_repr, ?Int.signed_repr by rep_lia.
    rewrite ?Int64_and_repr, ?Int64.unsigned_repr by rep_lia.
    destruct (Z.eqb_spec (Z.land aligned_size 7) 0) as [Hz | Hnz];
    destruct (zeq (Z.land aligned_size 7) 0); try lia; reflexivity.
  - forward_if
      (PROP ()
       LOCAL (temp _t'2 (Val.of_bool b2);
              temp _arena arena;
              temp _kind (Vint (Int.repr kind));
              temp _aligned_size (Vlong (Int64.repr aligned_size)))
       SEP (data_at sh_ar t_arena
              (base, (Vlong (Int64.repr cap), Vlong (Int64.repr used))) arena;
            if zle used cap
            then data_at sh_buf (tarray tuchar (cap - used)) free_bytes (offset_val used base)
            else emp)).
    + forward.
      entailer!.
      subst b2.
      destruct b1; [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia].
    + assert (Hb1f : b1 = false) by (destruct b1; [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]).
      forward.
      forward.
      forward.
      entailer!.
      subst b2; rewrite Hb1f; simpl.
      unfold Val.of_bool, Int64.ltu.
      rewrite !Int64.unsigned_repr by rep_lia.
      destruct (Z.ltb_spec cap used), (zlt cap used); try lia; reflexivity.
    + forward_if
        (PROP ()
         LOCAL (temp _t'3 (Val.of_bool b3);
                temp _arena arena;
                temp _kind (Vint (Int.repr kind));
                temp _aligned_size (Vlong (Int64.repr aligned_size)))
         SEP (data_at sh_ar t_arena
                (base, (Vlong (Int64.repr cap), Vlong (Int64.repr used))) arena;
              if zle used cap
              then data_at sh_buf (tarray tuchar (cap - used)) free_bytes (offset_val used base)
              else emp)).
      * assert (Hb2t : b2 = true) by (destruct b2; [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
        assert (Hb3t : b3 = true).
        { subst b3 b2 b1; unfold nursery_alloc_ok, KEEL_HDR_SIZE_Z in *.
          destruct (Z.ltb_spec aligned_size 24), (Z.leb_spec 24 aligned_size),
                   (Z.eqb_spec (Z.land aligned_size 7) 0),
                   (Z.ltb_spec cap used), (Z.leb_spec used cap);
            simpl in *; try lia; try discriminate; reflexivity. }
        forward.
        rewrite Hb3t.
        entailer!.
      * assert (Hb2f : b2 = false) by (destruct b2; [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]).
        assert (Hle_uc : used <= cap).
        { subst b2 b1. destruct (Z.ltb_spec cap used); [rewrite orb_true_r in Hb2f; discriminate | lia]. }
        assert (Hb3eq : b3 = Z.ltb (cap - used) aligned_size).
        { subst b3 b2 b1; unfold nursery_alloc_ok, KEEL_HDR_SIZE_Z in *.
          destruct (Z.ltb_spec aligned_size 24), (Z.leb_spec 24 aligned_size),
                   (Z.eqb_spec (Z.land aligned_size 7) 0),
                   (Z.ltb_spec cap used), (Z.leb_spec used cap),
                   (Z.ltb_spec (cap - used) aligned_size),
                   (Z.leb_spec aligned_size (cap - used));
            simpl in *; try lia; try discriminate; reflexivity. }
        forward.
        forward.
        forward.
        rewrite Hb3eq.
        entailer!.
        unfold Val.of_bool, bool2val, Int64.cmpu, Int64.ltu, Int64.sub.
        rewrite ?Int64.unsigned_repr by rep_lia.
        destruct (Z.ltb_spec (cap - used) aligned_size), (zlt (cap - used) aligned_size);
          try lia; reflexivity.
      * forward_if.
        -- assert (Hokf : nursery_alloc_ok used cap aligned_size = false).
           { destruct (nursery_alloc_ok used cap aligned_size); [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]. }
           forward.
           fv3b_cbn_recs.
           rewrite Hokf.
           destruct (zle used cap); entailer!.
        -- assert (Hok : nursery_alloc_ok used cap aligned_size = true).
           { destruct (nursery_alloc_ok used cap aligned_size); [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]. }
           assert (Hbounds : KEEL_HDR_SIZE_Z <= aligned_size /\
                             Z.land aligned_size 7 = 0 /\
                             used <= cap /\
                             aligned_size <= cap - used).
           { unfold nursery_alloc_ok in Hok.
             repeat rewrite andb_true_iff in Hok.
             destruct Hok as [? [? [? ?]]].
             repeat split; try (apply Z.leb_le; assumption); try (apply Z.eqb_eq; assumption). }
           destruct Hbounds as (Hsz24 & Halign & Huc & Hfit).
           destruct (H5 Huc) as (Hfb_len & Hptr_bd & Hfc_fn).
           specialize (Hfc_fn Hok).
           destruct (zle used cap); [| lia].
           (* Split free_bytes into [0 .. aligned_size) and [aligned_size .. cap - used) *)
           assert_PROP (field_compatible0 (tarray tuchar (cap - used))
                          [ArraySubsc aligned_size] (offset_val used base)) as Hfc_split.
           { entailer!. }
           rewrite (split2_data_at_Tarray_tuchar sh_buf (cap - used) aligned_size free_bytes
                      (offset_val used base)) by lia.
           rewrite field_address0_offset by exact Hfc_split.
           simpl (nested_field_offset _ _).
           rewrite offset_offset_val.
           Intros.
           forward.
           forward.
           forward.
           (* Zero-fill loop over [0 .. aligned_size) *)
           forward_for_simple_bound aligned_size
             (EX i : Z,
               PROP (0 <= i <= aligned_size)
               LOCAL (temp _bytes (offset_val used base);
                      temp _arena arena;
                      temp _kind (Vint (Int.repr kind));
                      temp _aligned_size (Vlong (Int64.repr aligned_size)))
               SEP (data_at sh_ar t_arena
                      (base, (Vlong (Int64.repr cap), Vlong (Int64.repr used))) arena;
                    data_at sh_buf (tarray tuchar aligned_size)
                      (Zrepeat (Vint Int.zero) i ++ sublist i aligned_size (sublist 0 aligned_size free_bytes))
                      (offset_val used base);
                    data_at sh_buf (tarray tuchar (cap - used - aligned_size))
                      (sublist aligned_size (cap - used) free_bytes)
                      (offset_val (used + aligned_size) base))).
           ++ entailer!.
              replace (Zrepeat (Vint Int.zero) 0 ++ sublist 0 aligned_size (sublist 0 aligned_size free_bytes))
                with (sublist 0 aligned_size free_bytes) by list_solve.
              entailer!.
           ++ forward.
              entailer!.
              rewrite upd_Znth_Zrepeat_step by list_solve.
              entailer!.
           ++ (* Post-loop: split [0 .. aligned_size) into [0 .. 24) header + [24 .. aligned_size) payload *)
              rewrite sublist_nil, app_nil_r.
              assert_PROP (field_compatible0 (tarray tuchar aligned_size)
                             [ArraySubsc KEEL_HDR_SIZE_Z] (offset_val used base)) as Hfc_hdr.
              { unfold KEEL_HDR_SIZE_Z in *; entailer!. }
              assert (Hsz_split :
                data_at sh_buf (tarray tuchar aligned_size)
                  (Zrepeat (Vint Int.zero) aligned_size) (offset_val used base)
                ⊢ data_at sh_buf t_hdr (hdr_rep 0 (mkHdrMeta 0 0 0 0 nullval))
                    (offset_val used base) *
                  raw_memvals sh_buf (offset_val (used + KEEL_HDR_SIZE_Z) base)
                    (repeat (Byte Byte.zero) (Z.to_nat (aligned_size - KEEL_HDR_SIZE_Z)))).
              { rewrite (split2_data_at_Tarray_tuchar sh_buf aligned_size KEEL_HDR_SIZE_Z
                           (Zrepeat (Vint Int.zero) aligned_size) (offset_val used base))
                  by (unfold KEEL_HDR_SIZE_Z in *; rewrite ?Zlength_Zrepeat; lia).
                rewrite !sublist_Zrepeat by (unfold KEEL_HDR_SIZE_Z in *; lia).
                replace (KEEL_HDR_SIZE_Z - 0) with KEEL_HDR_SIZE_Z by lia.
                rewrite field_address0_offset by exact Hfc_hdr.
                simpl (nested_field_offset _ _).
                rewrite offset_offset_val.
                iIntros "[H24 Hpay]".
                iSplitL "H24".
                - iApply (data_at_tuchar_zeros_24_to_hdr sh_buf (offset_val used base)
                            (writable_readable_share SH0) Hfc_fn).
                  { destruct (offset_val used base); try contradiction.
                    unfold KEEL_HDR_SIZE_Z in *; lia. }
                  iExact "H24".
                - iApply (data_at_tuchar_zeros_to_raw_memvals sh_buf (aligned_size - KEEL_HDR_SIZE_Z)
                            (offset_val (used + KEEL_HDR_SIZE_Z) base)
                            (writable_readable_share SH0) ltac:(unfold KEEL_HDR_SIZE_Z in *; lia)).
                  { destruct base; try contradiction.
                    simpl in Hptr_bd |- *.
                    set (j := Ptrofs.add i (Ptrofs.repr used)) in *.
                    replace (Ptrofs.add i (Ptrofs.repr (used + KEEL_HDR_SIZE_Z)))
                      with (Ptrofs.add j (Ptrofs.repr KEEL_HDR_SIZE_Z)).
                    - unfold Ptrofs.add.
                      pose proof (Ptrofs.unsigned_range j).
                      rewrite (Ptrofs.unsigned_repr KEEL_HDR_SIZE_Z) by (unfold KEEL_HDR_SIZE_Z; rep_lia).
                      rewrite Ptrofs.unsigned_repr by (unfold KEEL_HDR_SIZE_Z in *; rep_lia).
                      unfold KEEL_HDR_SIZE_Z in *; lia.
                    - subst j. rewrite Ptrofs.add_assoc. f_equal.
                      unfold Ptrofs.add.
                      rewrite !Ptrofs.unsigned_repr by (unfold KEEL_HDR_SIZE_Z in *; rep_lia).
                      reflexivity. }
                  iExact "Hpay". }
              sep_apply Hsz_split.
              Intros.
              unfold hdr_rep; fv3b_cbn_recs.
              forward.
              forward.
              forward.
              forward.
              forward.
              forward.
              forward.
              forward.
              fv3b_cbn_recs.
              rewrite Hok.
              unfold hdr_rep; fv3b_cbn_recs.
              entailer!.
Qed.
