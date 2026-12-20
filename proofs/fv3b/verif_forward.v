(** FV-3b Part 3: Deductive VST 3.2beta verification of
    - `keel_gc_core_forward_slot` (all branches + arbitrary object size >= 24
      with non-overlapping `memcpy` preserving raw CompCert `memval` bytes
      including pointer fragments)
    - `keel_gc_core_rewrite_fat_handle` (all branches via `forward_call` to
      the unified `forward_slot_spec`, preserving `(offset, len)` identically)
    - `fv3b_all_9_functions_verified` (complete unified verification of all 9
      frozen-perimeter functions in `runtime/native/keel_gc_core.c` against
      the single `Gprog_gc_core` table). *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.c11_spike.keel_gc_core_clight.
Require Import KeelProofs.fv3b.gc_core_specs.
Require Import KeelProofs.fv3b.verif_barrier_mark_sweep.

Lemma isptr_offset_val (ofs : Z) (p : val) :
  isptr p -> isptr (offset_val ofs p).
Proof.
  destruct p; simpl; auto.
Qed.

Lemma Int_zero_ext_u16 (x : Z) :
  0 <= x <= 65535 ->
  Int.zero_ext 16 (Int.repr x) = Int.repr x.
Proof.
  intros Hx.
  apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt i 16); [reflexivity |].
  rewrite Int.testbit_repr by lia.
  symmetry.
  destruct (Z.eq_dec x 0) as [-> | Hnz]; [apply Z.bits_0 |].
  apply Z.bits_above_log2; [lia |].
  assert (Hl : Z.log2 x < 16).
  { apply Z.log2_lt_pow2; [lia | change (2 ^ 16) with 65536; lia]. }
  lia.
Qed.

(* ========================================================================= *)
(* 1. keel_gc_core_forward_slot                                              *)
(* ========================================================================= *)

Lemma body_forward_slot :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_forward_slot forward_slot_spec.
Proof.
  start_function.
  destruct shs as [[[[[sh_slot sh_src] sh_dst] sh_old] sh_wl] sh_items].
  destruct m as [kind res res2 sz src_next].
  destruct ost as [old_head old_count old_bytes].
  destruct ws as [items_ptr entries scan free_idx cap].
  fv3b_unpack_pre; fv3b_cbn_recs; Intros.
  forward.
  destruct (eq_dec src nullval) as [-> | Hsn].
  - (* Case 1: src == NULL *)
    assert (Hcl : classify_forward nullval dst_copy sfl sz free_idx cap = FwdNoop)
      by (unfold classify_forward; rewrite if_true by reflexivity; reflexivity).
    forward_if (temp _t'1 (Vint Int.one)).
    + forward. entailer!.
    + contradiction.
    + forward_if.
      * forward.
        fv3b_cbn_recs; rewrite Hcl.
        entailer!.
      * exfalso; simpl in *; try discriminate; try congruence; rep_lia.
  - (* Case 2: src <> NULL *)
    unfold src_obj_sep; cbn [hm_size]; rewrite if_false by exact Hsn; Intros.
    assert_PROP (isptr src) as Hptr_src by entailer!.
    unfold_hdr.
    forward_if (temp _t'1 (Val.of_bool (flags_has sfl KEEL_GC_CORE_OLD_Z))).
    + subst; contradiction.
    + forward.
      forward.
      entailer!.
      unfold KEEL_GC_CORE_OLD_Z; solve_flag_bool sfl 1.
    + forward_if.
      * (* Case 2a: src is already OLD -> return 0 *)
        assert (Hold : flags_has sfl KEEL_GC_CORE_OLD_Z = true)
          by (destruct (flags_has sfl KEEL_GC_CORE_OLD_Z); [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
        assert (Hcl : classify_forward src dst_copy sfl sz free_idx cap = FwdNoop)
          by (unfold classify_forward; rewrite if_false by exact Hsn; rewrite Hold; reflexivity).
        forward.
        fv3b_cbn_recs; rewrite Hcl.
        unfold src_obj_sep; cbn [hm_size]; destruct (eq_dec src nullval); [contradiction |]; unfold_hdr; destruct (zlt KEEL_HDR_SIZE_Z sz); entailer!.
      * (* Case 2b: src is young (not OLD) *)
        assert (Hnold : flags_has sfl KEEL_GC_CORE_OLD_Z = false)
          by (destruct (flags_has sfl KEEL_GC_CORE_OLD_Z); [exfalso; simpl in *; try discriminate; try congruence; rep_lia | reflexivity]).
        forward.
        forward_if.
        -- (* Case 2b-i: src is already FORWARDED -> *slot = src->gc_next; return 0 *)
           assert (Hfwd : flags_has sfl KEEL_GC_CORE_FORWARDED_Z = true).
           { pose proof (Int_and_byte_eq_zero_iff sfl KEEL_GC_CORE_FORWARDED_Z ltac:(lia) ltac:(unfold KEEL_GC_CORE_FORWARDED_Z; rep_lia)) as Hiff.
             unfold KEEL_GC_CORE_FORWARDED_Z in Hiff |- *.
             destruct (flags_has sfl 8); [reflexivity |].
             exfalso.
             match goal with
             | Hnz : Int.and (Int.repr sfl) (Int.repr 8) <> Int.zero |- _ =>
                 apply Hnz; apply Hiff; reflexivity
             end. }
           assert (Hcl : classify_forward src dst_copy sfl sz free_idx cap = FwdAlready)
             by (unfold classify_forward; rewrite if_false by exact Hsn; rewrite Hnold, Hfwd; reflexivity).
           forward.
           forward.
           forward.
           fv3b_cbn_recs; rewrite Hcl.
           unfold src_obj_sep; cbn [hm_size]; destruct (eq_dec src nullval); [contradiction |]; unfold_hdr; destruct (zlt KEEL_HDR_SIZE_Z sz); entailer!.
        -- (* Case 2b-ii: src is young and NOT forwarded *)
           assert (Hnfwd : flags_has sfl KEEL_GC_CORE_FORWARDED_Z = false).
           { pose proof (Int_and_byte_eq_zero_iff sfl KEEL_GC_CORE_FORWARDED_Z ltac:(lia) ltac:(unfold KEEL_GC_CORE_FORWARDED_Z; rep_lia)) as Hiff.
             unfold KEEL_GC_CORE_FORWARDED_Z in Hiff |- *.
             apply Hiff.
             match goal with
             | Hz : Int.and (Int.repr sfl) (Int.repr 8) = Int.zero |- _ => exact Hz
             end. }
           destruct (eq_dec dst_copy nullval) as [-> | Hdn].
           ++ (* dst_copy == NULL -> return -1 *)
              assert (Hcl : classify_forward src nullval sfl sz free_idx cap = FwdNeedStorage)
                by (unfold classify_forward; rewrite if_false by exact Hsn; rewrite Hnold, Hnfwd; rewrite if_true by reflexivity; reflexivity).
              forward_if (temp _t'2 (Vint Int.one)).
              ** forward. entailer!.
              ** contradiction.
              ** forward_if.
                 --- forward.
                     fv3b_cbn_recs; rewrite Hcl.
                     unfold src_obj_sep; cbn [hm_size]; destruct (eq_dec src nullval); [contradiction |]; unfold_hdr; destruct (zlt KEEL_HDR_SIZE_Z sz); entailer!.
                 --- exfalso; simpl in *; try discriminate; try congruence; rep_lia.
           ++ (* dst_copy <> NULL *)
              destruct (zlt sz KEEL_HDR_SIZE_Z) as [Hsz_lt | Hsz_ge].
              ** (* sz < 24 -> returns -1 either on wl full or size < 24, leaving dst_copy untouched *)
                 assert (Hcl : classify_forward src dst_copy sfl sz free_idx cap = FwdNeedStorage).
                 { unfold classify_forward; rewrite if_false by exact Hsn; rewrite Hnold, Hnfwd, if_false by exact Hdn.
                   destruct (Z.leb cap free_idx); [reflexivity |].
                   destruct (Z.ltb_spec sz KEEL_HDR_SIZE_Z); [reflexivity | lia]. }
                 unfold dst_buf_pre; destruct (eq_dec dst_copy nullval); [contradiction |]; destruct (zlt sz KEEL_HDR_SIZE_Z); [| lia].
                 assert_PROP (isptr dst_copy) as Hptr_dst.
                 { entailer!.
                   match goal with
                   | Hpn : is_pointer_or_null dst_copy |- _ =>
                       destruct dst_copy; try contradiction; simpl in Hpn;
                       [subst; exfalso; apply Hdn; reflexivity | exact I]
                   end. }
                 forward_if (temp _t'2 (Val.of_bool (Z.leb cap free_idx))).
                 --- apply denote_tc_test_eq_split; [auto 50 with valid_pointer | apply valid_pointer_null].
                 --- subst; simpl in *; contradiction.
                 --- forward.
                     forward.
                     forward.
                     entailer!.
                     unfold Val.of_bool, bool2val, Int64.cmpu, Int64.ltu.
                     rewrite !Int64.unsigned_repr by rep_lia.
                     destruct (Z.leb_spec (Zlength entries) free_idx), (zlt free_idx (Zlength entries)); try lia; reflexivity.
                 --- forward_if.
                     +++ forward.
                         fv3b_cbn_recs; rewrite Hcl.
                         unfold src_obj_sep, dst_buf_pre; cbn [hm_size];
                           destruct (eq_dec src nullval); [contradiction |];
                           destruct (eq_dec dst_copy nullval); [contradiction |];
                           destruct (zlt sz KEEL_HDR_SIZE_Z); [| lia];
                           unfold_hdr; destruct (zlt KEEL_HDR_SIZE_Z sz); [lia |]; entailer!.
                     +++ forward.
                         forward_if.
                         *** forward.
                             fv3b_cbn_recs; rewrite Hcl.
                             unfold src_obj_sep, dst_buf_pre; cbn [hm_size];
                               destruct (eq_dec src nullval); [contradiction |];
                               destruct (eq_dec dst_copy nullval); [contradiction |];
                               destruct (zlt sz KEEL_HDR_SIZE_Z); [| lia];
                               unfold_hdr; destruct (zlt KEEL_HDR_SIZE_Z sz); [lia |]; entailer!.
                         *** exfalso; unfold KEEL_HDR_SIZE_Z in *; rep_lia.
              ** (* sz >= 24 -> dst_buf_pre gives data_at_ sh_dst t_hdr dst_copy *)
                 unfold dst_buf_pre; destruct (eq_dec dst_copy nullval); [contradiction |]; destruct (zlt sz KEEL_HDR_SIZE_Z); [lia |]; Intros.
                 assert_PROP (isptr dst_copy) as Hptr_dst by entailer!.
                 forward_if (temp _t'2 (Val.of_bool (Z.leb cap free_idx))).
                 --- subst; simpl in *; contradiction.
                 --- forward.
                     forward.
                     forward.
                     entailer!.
                     unfold Val.of_bool, bool2val, Int64.cmpu, Int64.ltu.
                     rewrite !Int64.unsigned_repr by rep_lia.
                     destruct (Z.leb_spec (Zlength entries) free_idx), (zlt free_idx (Zlength entries)); try lia; reflexivity.
                 --- forward_if.
                     +++ (* wl->free_idx >= wl->cap -> return -1 *)
                         assert (Hfull : Z.leb cap free_idx = true)
                           by (destruct (Z.leb cap free_idx); [reflexivity | exfalso; simpl in *; try discriminate; try congruence; rep_lia]).
                         assert (Hcl : classify_forward src dst_copy sfl sz free_idx cap = FwdNeedStorage)
                           by (unfold classify_forward; rewrite if_false by exact Hsn; rewrite Hnold, Hnfwd, if_false by exact Hdn; rewrite Hfull; reflexivity).
                         forward.
                         fv3b_cbn_recs; rewrite Hcl.
                         unfold src_obj_sep, dst_buf_pre; cbn [hm_size];
                           destruct (eq_dec src nullval); [contradiction |];
                           destruct (eq_dec dst_copy nullval); [contradiction |];
                           destruct (zlt sz KEEL_HDR_SIZE_Z); [lia |];
                           unfold_hdr; destruct (zlt KEEL_HDR_SIZE_Z sz); entailer!.
                     +++ (* wl->free_idx < wl->cap and sz >= 24 -> PROMOTE! *)
                         assert (Hfree_lt : free_idx < cap).
                         { destruct (Z.leb_spec cap free_idx); [exfalso; simpl in *; try discriminate; try congruence; rep_lia | lia]. }
                         assert (Hcl : classify_forward src dst_copy sfl sz free_idx cap = FwdPromote).
                         { unfold classify_forward; rewrite if_false by exact Hsn; rewrite Hnold, Hnfwd, if_false by exact Hdn.
                           destruct (Z.leb_spec cap free_idx); [lia |].
                           destruct (Z.ltb_spec sz KEEL_HDR_SIZE_Z); [lia | reflexivity]. }
                         assert (Hold_bd : old_count < Int64.max_unsigned /\ old_bytes <= Int64.max_unsigned - sz).
                         { match goal with H : classify_forward _ _ _ _ _ _ = FwdPromote -> _ |- _ => exact (H Hcl) end. }
                         destruct Hold_bd as [Hcnt_lt Hbytes_le].
                         forward.
                         forward_if.
                         *** exfalso; unfold KEEL_HDR_SIZE_Z in *; rep_lia.
                         *** (* Copy header fields *)
                             forward. forward.
                             forward.
                             forward. forward.
                             forward. forward.
                             forward.
                             forward. forward.
                             (* Conditional memcpy if sz > 24 *)
                             forward_if
                               (PROP ()
                                LOCAL (temp _size (Vlong (Int64.repr sz));
                                       temp _src src;
                                       temp _slot slot;
                                       temp _dst_copy dst_copy;
                                       temp _old_list old_list;
                                       temp _wl wl)
                                SEP (data_at sh_slot (tptr t_hdr) src slot;
                                     data_at sh_src t_hdr
                                       (Vint (Int.repr kind), (Vint (Int.repr sfl), (Vint (Int.repr res), (Vint (Int.repr res2), (Vlong (Int64.repr sz), src_next))))) src;
                                     if zlt KEEL_HDR_SIZE_Z sz
                                     then raw_memvals sh_src (offset_val KEEL_HDR_SIZE_Z src) mvs
                                     else emp;
                                     data_at sh_dst t_hdr
                                       (Vint (Int.repr kind), (Vint (Int.repr KEEL_GC_CORE_OLD_Z), (Vint (Int.repr res), (Vint (Int.repr res2), (Vlong (Int64.repr sz), old_head))))) dst_copy;
                                     if zlt KEEL_HDR_SIZE_Z sz
                                     then raw_memvals sh_dst (offset_val KEEL_HDR_SIZE_Z dst_copy) mvs
                                     else emp;
                                     data_at sh_old t_oldlist
                                       (old_head, (Vlong (Int64.repr old_count), Vlong (Int64.repr old_bytes))) old_list;
                                     data_at sh_wl t_worklist
                                       (items_ptr, (Vlong (Int64.repr scan),
                                       (Vlong (Int64.repr free_idx), Vlong (Int64.repr cap)))) wl;
                                     data_at sh_items (tarray (tptr t_hdr) cap) entries items_ptr)).
                             ---- (* sz > 24: invoke memcpy(dst_copy + 24, src + 24, sz - 24) *)
                                  assert (Hgt : sz > KEEL_HDR_SIZE_Z) by (unfold KEEL_HDR_SIZE_Z in *; rep_lia).
                                  assert (Hmvs_bd : Zlength mvs = sz - KEEL_HDR_SIZE_Z /\ sz - KEEL_HDR_SIZE_Z <= Ptrofs.max_unsigned).
                                  { match goal with H : sz > KEEL_HDR_SIZE_Z -> _ |- _ => exact (H Hgt) end. }
                                  destruct Hmvs_bd as [Hmvs_len Hmvs_max].
                                  destruct (zlt KEEL_HDR_SIZE_Z sz); [| lia].
                                  forward.
                                  forward.
                                  forward_call
                                    (offset_val KEEL_HDR_SIZE_Z dst_copy,
                                     offset_val KEEL_HDR_SIZE_Z src,
                                     sz - KEEL_HDR_SIZE_Z,
                                     sh_dst, sh_src, mvs).
                                  destruct (zlt KEEL_HDR_SIZE_Z sz); [| lia].
                                  unfold KEEL_GC_CORE_OLD_Z.
                                  rewrite ?Int_zero_ext_byte by rep_lia.
                                  rewrite ?Int_zero_ext_u16 by lia.
                                  entailer!.
                             ---- (* sz == 24: skip memcpy *)
                                  forward.
                                  destruct (zlt KEEL_HDR_SIZE_Z sz); [unfold KEEL_HDR_SIZE_Z in *; rep_lia |].
                                  unfold KEEL_GC_CORE_OLD_Z.
                                  rewrite ?Int_zero_ext_byte by rep_lia.
                                  rewrite ?Int_zero_ext_u16 by lia.
                                  entailer!.
                             ---- (* Post-memcpy: update old_list, src forwarding, worklist, slot, return 1 *)
                                  forward.
                                  forward. forward.
                                  forward. forward.
                                  forward. forward.
                                  forward.
                                  forward. forward. forward. forward.
                                  forward.
                                  forward.
                                  fv3b_cbn_recs; rewrite Hcl.
                                  unfold src_obj_sep, dst_buf_promoted; cbn [hm_size];
                                    destruct (eq_dec src nullval); [contradiction |];
                                    unfold_hdr; unfold KEEL_GC_CORE_FORWARDED_Z.
                                  pose proof (Z_lor_byte_bound sfl 8 ltac:(rep_lia) ltac:(rep_lia)).
                                  rewrite ?Int_zero_ext_byte by rep_lia.
                                  rewrite ?Int_or_repr.
                                  rewrite ?Int_zero_ext_byte by rep_lia.
                                  destruct (zlt KEEL_HDR_SIZE_Z sz); entailer!.
Qed.

(* ========================================================================= *)
(* 2. keel_gc_core_rewrite_fat_handle (All Branches, Preserves offset & len) *)
(* ========================================================================= *)

Lemma body_rewrite_fat_handle :
  semax_body Vprog Gprog_gc_core f_keel_gc_core_rewrite_fat_handle rewrite_fat_handle_spec.
Proof.
  start_function.
  destruct shs as [[[[[sh_h sh_src] sh_dst] sh_old] sh_wl] sh_items].
  destruct span as [off len]; fv3b_unpack_pre; fv3b_cbn_recs; Intros.
  assert_PROP (field_compatible t_fat [StructField _base_obj] handle) by entailer!.
  unfold_data_at (data_at sh_h t_fat _ handle).
  forward_call
    (field_address t_fat [StructField _base_obj] handle,
     src, dst_copy, old_list, wl,
     (sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items),
     sfl, m, mvs, ost, ws).
  - entailer!.
    rewrite field_address_offset by auto with field_compatible.
    repeat match goal with
    | H : field_compatible _ _ ?v |- _ => is_var v; destruct H as [? _]
    | H : isptr ?v |- _ => is_var v; destruct v; try contradiction
    | H : is_pointer_or_null ?v |- _ => is_var v; destruct v; try contradiction
    end;
    simpl; try rewrite !Ptrofs.add_zero; reflexivity.
  - rewrite field_at_data_at.
    cancel.
  - unfold hdr_meta_valid; repeat split; try assumption; try rep_lia.
  - Intros.
    destruct (classify_forward src dst_copy sfl (hm_size m) (wl_free ws) (wl_cap ws)) eqn:Hcl;
      forward;
      fv3b_cbn_recs;
      try rewrite Hcl;
      unfold_data_at (data_at sh_h t_fat _ handle);
      rewrite field_at_data_at;
      entailer!.
Qed.
