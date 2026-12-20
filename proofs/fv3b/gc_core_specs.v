(** FV-3b: Complete Unified VST 3.2beta Function Specifications for
    `runtime/native/keel_gc_core.c` (all 9 frozen-perimeter GC primitives
    plus the external C11 `memcpy` byte/provenance contract).

    Every function in `keel_gc_core.c` has a single total specification
    covering all normal, boundary, overflow, and capacity-request paths,
    all registered together in `Gprog_gc_core`. *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.c11_spike.keel_gc_core_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(* ========================================================================= *)
(* Struct Types & Flag Constants                                             *)
(* ========================================================================= *)

Definition t_hdr : type := Tstruct _KeelGcCoreHdr noattr.
Definition t_fat : type := Tstruct _KeelGcCoreFatHandle noattr.
Definition t_arena : type := Tstruct _KeelGcCoreArena noattr.
Definition t_remset : type := Tstruct _KeelGcCoreRemset noattr.
Definition t_oldlist : type := Tstruct _KeelGcCoreOldList noattr.
Definition t_worklist : type := Tstruct _KeelGcCoreWorklist noattr.

Definition KEEL_GC_CORE_OLD_Z : Z := 1.
Definition KEEL_GC_CORE_MARKED_Z : Z := 2.
Definition KEEL_GC_CORE_REMEMBERED_Z : Z := 4.
Definition KEEL_GC_CORE_FORWARDED_Z : Z := 8.
Definition KEEL_HDR_SIZE_Z : Z := 24.

(* ========================================================================= *)
(* Pure Bit / Alignment / Branch Decision Functions                          *)
(* ========================================================================= *)

Definition flags_has (fl bit : Z) : bool :=
  negb (Z.eqb (Z.land fl bit) 0).

Definition align8_clamped (sz : Z) : Z :=
  Z.max KEEL_HDR_SIZE_Z sz.

Definition align8_z (sz : Z) : Z :=
  Z.land (align8_clamped sz + 7) (Z.lnot 7).

Definition nursery_alloc_ok (used cap aligned_size : Z) : bool :=
  andb (Z.leb KEEL_HDR_SIZE_Z aligned_size)
    (andb (Z.eqb (Z.land aligned_size 7) 0)
      (andb (Z.leb used cap)
            (Z.leb aligned_size (cap - used)))).

Definition wb_should_record (owner child : val) (ofl cfl : Z) : bool :=
  andb (negb (if eq_dec owner nullval then true else false))
    (andb (negb (if eq_dec child nullval then true else false))
      (andb (flags_has ofl KEEL_GC_CORE_OLD_Z)
        (andb (negb (flags_has cfl KEEL_GC_CORE_OLD_Z))
              (negb (flags_has ofl KEEL_GC_CORE_REMEMBERED_Z))))).

Inductive wb_outcome : Type :=
| WbNoop
| WbNeedStorage
| WbRecorded.

Definition classify_wb (owner child : val) (ofl cfl count cap : Z) : wb_outcome :=
  if wb_should_record owner child ofl cfl then
    if Z.leb cap count then WbNeedStorage else WbRecorded
  else WbNoop.

Inductive forward_outcome : Type :=
| FwdNoop
| FwdAlready
| FwdNeedStorage
| FwdPromote.

Definition classify_forward (src dst_copy : val) (sfl sz free_idx cap : Z) : forward_outcome :=
  if eq_dec src nullval then FwdNoop
  else if flags_has sfl KEEL_GC_CORE_OLD_Z then FwdNoop
  else if flags_has sfl KEEL_GC_CORE_FORWARDED_Z then FwdAlready
  else if eq_dec dst_copy nullval then FwdNeedStorage
  else if Z.leb cap free_idx then FwdNeedStorage
  else if Z.ltb sz KEEL_HDR_SIZE_Z then FwdNeedStorage
  else FwdPromote.

Inductive mark_outcome : Type :=
| MarkNoop
| MarkNeedStorage
| MarkRecorded.

Definition classify_mark (obj : val) (fl free_idx cap : Z) : mark_outcome :=
  if eq_dec obj nullval then MarkNoop
  else if flags_has fl KEEL_GC_CORE_MARKED_Z then MarkNoop
  else if Z.leb cap free_idx then MarkNeedStorage
  else MarkRecorded.

Inductive sweep_outcome : Type :=
| SweepEnd
| SweepRetain
| SweepUnlink.

Definition classify_sweep (cur : val) (fl : Z) : sweep_outcome :=
  if eq_dec cur nullval then SweepEnd
  else if flags_has fl KEEL_GC_CORE_MARKED_Z then SweepRetain
  else SweepUnlink.

(* ========================================================================= *)
(* Concrete Struct State Records                                             *)
(* ========================================================================= *)

Record HdrMeta := mkHdrMeta {
  hm_kind : Z;
  hm_res : Z;
  hm_res2 : Z;
  hm_size : Z;
  hm_next : val
}.

Definition hdr_meta_valid (m : HdrMeta) : Prop :=
  0 <= hm_kind m <= Byte.max_unsigned /\
  0 <= hm_res m <= 65535 /\
  0 <= hm_res2 m <= Int.max_unsigned /\
  0 <= hm_size m <= Int64.max_unsigned /\
  is_pointer_or_null (hm_next m).

Definition hdr_rep (fl : Z) (m : HdrMeta) : reptype t_hdr :=
  (Vint (Int.repr (hm_kind m)),
   (Vint (Int.repr fl),
    (Vint (Int.repr (hm_res m)),
     (Vint (Int.repr (hm_res2 m)),
      (Vlong (Int64.repr (hm_size m)), hm_next m))))).

Record ArenaState := mkArenaState {
  ar_base : val;
  ar_cap : Z;
  ar_used : Z
}.

Record OldState := mkOldState {
  os_head : val;
  os_count : Z;
  os_bytes : Z
}.

Record WlState := mkWlState {
  wl_items : val;
  wl_entries : list val;
  wl_scan : Z;
  wl_free : Z;
  wl_cap : Z
}.

Record RemsetState := mkRemsetState {
  rs_entries_ptr : val;
  rs_entries : list val;
  rs_count : Z;
  rs_cap : Z
}.

(* ========================================================================= *)
(* Raw CompCert memval Byte-Range Ownership (Preserves Pointer Provenance)   *)
(* ========================================================================= *)

(** Ownership of a contiguous byte slice holding exact CompCert `memval`s
    (both `Byte b` scalar octets and `Fragment v q i` pointer fragments).
    This models `memcpy` on trailing object payloads without C11 aliasing UB
    or pointer-provenance loss. *)
Definition raw_memvals (sh : share) (p : val) (mvs : list memval) : mpred :=
  match p with
  | Vptr b ofs =>
      (⌜Ptrofs.unsigned ofs + Zlength mvs < Ptrofs.modulus⌝ ∧
       [∗ list] i ↦ mv ∈ mvs,
         gen_heap.mapsto (H := share_instance)
           (b, Ptrofs.unsigned ofs + Z.of_nat i) (dshare.DfracOwn (share_alg.Share sh)) (res_predicates.VAL mv))%I
  | _ => FF
  end.

Lemma raw_memvals_local_facts sh p mvs :
  raw_memvals sh p mvs ⊢ ⌜isptr p⌝.
Proof.
  destruct p; simpl; try (iIntros "[]").
  iIntros "_". iPureIntro. exact I.
Qed.

Lemma address_mapsto_zeros_to_big_sepL sh b k ofs :
  ([∗ list] x ∈ seq 0 k,
     gen_heap.mapsto (H := share_instance) (b, ofs + Z.of_nat x)
       (dshare.DfracOwn (share_alg.Share sh)) (res_predicates.VAL (Byte Byte.zero)))%I
  ⊢ ([∗ list] i ↦ mv ∈ repeat (Byte Byte.zero) k,
       gen_heap.mapsto (H := share_instance) (b, ofs + Z.of_nat i)
         (dshare.DfracOwn (share_alg.Share sh)) (res_predicates.VAL mv))%I.
Proof.
  revert ofs. induction k as [| k' IH]; intros ofs; simpl.
  - iIntros "_". done.
  - iIntros "[H0 Hrest]".
    iSplitL "H0".
    + iExact "H0".
    + iPoseProof (IH (ofs + 1) with "[Hrest]") as "Htail".
      { rewrite <- seq_shift, big_sepL_fmap.
        iApply (big_sepL_impl with "Hrest").
        iModIntro. iIntros (idx x Hx) "Hx".
        replace (ofs + Z.of_nat (S x)) with (ofs + 1 + Z.of_nat x) by lia.
        iExact "Hx". }
      iApply (big_sepL_impl with "Htail").
      iModIntro. iIntros (idx x Hx) "Hx".
      replace (ofs + 1 + Z.of_nat idx) with (ofs + Z.pos (Pos.of_succ_nat idx)) by lia.
      iExact "Hx".
Qed.

Lemma mapsto_zeros_to_raw_memvals sh p n :
  0 <= n ->
  mapsto_memory_block.mapsto_zeros n sh p ⊢
  raw_memvals sh p (repeat (Byte Byte.zero) (Z.to_nat n)).
Proof.
  intros Hn.
  destruct p; simpl; try (iIntros "[]").
  iIntros "[%Hrange Hz]".
  iSplit.
  - iPureIntro. rewrite Zlength_repeat by lia. lia.
  - rewrite mapsto_memory_block.address_mapsto_zeros_eq.
    unfold mapsto_memory_block.address_mapsto_zeros'.
    rewrite Nat2Z.id.
    iApply address_mapsto_zeros_to_big_sepL.
    iApply (big_sepL_impl with "Hz").
    iModIntro. iIntros (idx x Hx) "Hx".
    unfold adr_add; simpl. iExact "Hx".
Qed.

Lemma data_at_tuchar_zero_1_to_mapsto_zeros sh b ofs :
  readable_share sh ->
  0 <= ofs ->
  ofs + 1 < Ptrofs.modulus ->
  data_at sh tuchar (Vint Int.zero) (Vptr b (Ptrofs.repr ofs)) ⊢
  mapsto_memory_block.mapsto_zeros 1 sh (Vptr b (Ptrofs.repr ofs)).
Proof.
  intros Hsh Hofs Hbd.
  unfold data_at, field_at, at_offset.
  simpl (nested_field_offset _ _).
  rewrite offset_val_zero_Vptr.
  unfold data_at_rec; simpl.
  unfold mapsto_memory_block.mapsto.
  simpl. rewrite if_true by exact Hsh.
  rewrite (prop_false_andp (Vint Int.zero = Vundef)) by discriminate.
  rewrite bi.or_False.
  unfold mapsto_memory_block.mapsto_zeros; simpl.
  iIntros "[_ [_ Haddr]]".
  iSplit; [iPureIntro; rewrite Ptrofs.unsigned_repr by rep_lia; lia|].
  iSplitL "Haddr"; [iExact "Haddr" | done].
Qed.

Lemma data_at_tuchar_zeros_to_mapsto_zeros_nat sh k b ofs :
  readable_share sh ->
  0 <= ofs ->
  ofs + Z.of_nat k < Ptrofs.modulus ->
  data_at sh (tarray tuchar (Z.of_nat k))
    (Zrepeat (Vint Int.zero) (Z.of_nat k)) (Vptr b (Ptrofs.repr ofs)) ⊢
  mapsto_memory_block.mapsto_zeros (Z.of_nat k) sh (Vptr b (Ptrofs.repr ofs)).
Proof.
  intros Hsh. revert ofs.
  induction k as [| k' IH]; intros ofs Hofs Hbd.
  - change (Z.of_nat 0) with 0.
    unfold mapsto_memory_block.mapsto_zeros; simpl.
    rewrite prop_true_andp by (rewrite Ptrofs.unsigned_repr by rep_lia; lia).
    apply data_at_zero_array_inv; auto.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat k')) with (1 + Z.of_nat k') by lia.
    iIntros "Harr".
    iDestruct (data_at_local_facts with "Harr") as "%Hfc".
    destruct Hfc as [Hfc _].
    assert (Hfc0 : field_compatible0 (tarray tuchar (1 + Z.of_nat k')) [ArraySubsc 1] (Vptr b (Ptrofs.repr ofs)))
      by (auto with field_compatible).
    iAssert (data_at sh (tarray tuchar 1) (Zrepeat (Vint Int.zero) 1) (Vptr b (Ptrofs.repr ofs)) ∗
             data_at sh (tarray tuchar (Z.of_nat k')) (Zrepeat (Vint Int.zero) (Z.of_nat k'))
               (field_address0 (tarray tuchar (1 + Z.of_nat k')) [ArraySubsc 1] (Vptr b (Ptrofs.repr ofs))))%I
      with "[Harr]" as "[H1 Hrest]".
    { rewrite <- Zrepeat_app by lia.
      rewrite (split2_data_at_Tarray_app 1 (1 + Z.of_nat k') sh tuchar
                 (Zrepeat (Vint Int.zero) 1) (Zrepeat (Vint Int.zero) (Z.of_nat k'))
                 (Vptr b (Ptrofs.repr ofs)))
        by (rewrite Zlength_Zrepeat; lia).
      replace (1 + Z.of_nat k' - 1) with (Z.of_nat k') by lia.
      iExact "Harr". }
    rewrite aggregate_pred.mapsto_zeros_split by lia.
    iSplitL "H1".
    + rewrite data_at_singleton_array_eq by reflexivity.
      iApply (data_at_tuchar_zero_1_to_mapsto_zeros sh b ofs Hsh Hofs ltac:(lia) with "H1").
    + rewrite field_address0_offset by exact Hfc0.
      simpl. unfold offset_val.
      replace (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.repr 1)) with (Ptrofs.repr (ofs + 1))
        by (rewrite Ptrofs.add_unsigned, !Ptrofs.unsigned_repr by rep_lia; reflexivity).
      iApply (IH (ofs + 1) ltac:(lia) ltac:(lia) with "Hrest").
Qed.

Lemma data_at_tuchar_zeros_to_mapsto_zeros sh n p :
  readable_share sh ->
  0 <= n ->
  (match p with
   | Vptr _ ofs => Ptrofs.unsigned ofs + n < Ptrofs.modulus
   | _ => False
   end) ->
  data_at sh (tarray tuchar n) (Zrepeat (Vint Int.zero) n) p ⊢
  mapsto_memory_block.mapsto_zeros n sh p.
Proof.
  intros Hsh Hn Hbd.
  destruct p; try contradiction.
  rewrite <- (Ptrofs.repr_unsigned i).
  rewrite <- (Z2Nat.id n Hn).
  apply data_at_tuchar_zeros_to_mapsto_zeros_nat; [exact Hsh | | ].
  - pose proof (Ptrofs.unsigned_range i); lia.
  - rewrite Z2Nat.id by lia. exact Hbd.
Qed.

Lemma data_at_tuchar_zeros_to_raw_memvals sh n p :
  readable_share sh ->
  0 <= n ->
  (match p with
   | Vptr _ ofs => Ptrofs.unsigned ofs + n < Ptrofs.modulus
   | _ => False
   end) ->
  data_at sh (tarray tuchar n) (Zrepeat (Vint Int.zero) n) p ⊢
  raw_memvals sh p (repeat (Byte Byte.zero) (Z.to_nat n)).
Proof.
  intros Hsh Hn Hbd.
  rewrite data_at_tuchar_zeros_to_mapsto_zeros by assumption.
  apply mapsto_zeros_to_raw_memvals; assumption.
Qed.

Lemma data_at_tuchar_zeros_24_to_hdr sh p :
  readable_share sh ->
  field_compatible t_hdr nil p ->
  (match p with
   | Vptr _ ofs => Ptrofs.unsigned ofs + KEEL_HDR_SIZE_Z < Ptrofs.modulus
   | _ => False
   end) ->
  data_at sh (tarray tuchar KEEL_HDR_SIZE_Z) (Zrepeat (Vint Int.zero) KEEL_HDR_SIZE_Z) p ⊢
  data_at sh t_hdr (hdr_rep 0 (mkHdrMeta 0 0 0 0 nullval)) p.
Proof.
  intros Hsh Hfc Hbd.
  rewrite data_at_tuchar_zeros_to_mapsto_zeros by (assumption || (unfold KEEL_HDR_SIZE_Z; lia)).
  change KEEL_HDR_SIZE_Z with (sizeof t_hdr).
  iIntros "Hz".
  assert (Hcomp : complete_legal_cosu_type t_hdr = true).
  { destruct Hfc as [_ [Hcomp _]]. exact Hcomp. }
  assert (Hnv : fully_nonvolatile (rank_type cenv_cs t_hdr) t_hdr = true).
  { unfold t_hdr.
    change (rank_type cenv_cs (Tstruct _KeelGcCoreHdr noattr)) with 1%nat.
    reflexivity. }
  assert (Hzv : zero_val t_hdr = hdr_rep 0 (mkHdrMeta 0 0 0 0 nullval)).
  { unfold hdr_rep, t_hdr.
    rewrite zero_val_eq. simpl.
    rewrite (zero_val_eq tuchar), (zero_val_eq tushort), (zero_val_eq tuint),
            (zero_val_eq tulong), (zero_val_eq (tptr (Tstruct _KeelGcCoreHdr noattr))).
    simpl. reflexivity. }
  iPoseProof (mapsto_zero_data_at_zero t_hdr sh p Hsh Hcomp Hnv Hfc with "Hz") as "Hhdr".
  rewrite Hzv.
  iExact "Hhdr".
Qed.

(* ========================================================================= *)
(* External C11 `memcpy` Specification (TCB Boundary per proofs/TCB.md §2)   *)
(* ========================================================================= *)

Definition memcpy_spec : ident * funspec :=
  DECLARE _memcpy
    WITH dst : val, src : val, n : Z, sh_dst : share, sh_src : share, mvs : list memval
    PRE [ tptr tvoid, tptr tvoid, tulong ]
      PROP (writable_share sh_dst; readable_share sh_src;
            0 <= n <= Ptrofs.max_unsigned; n <= Int64.max_unsigned;
            Zlength mvs = n;
            isptr dst; isptr src)
      PARAMS (dst; src; Vlong (Int64.repr n))
      SEP (memory_block sh_dst n dst; raw_memvals sh_src src mvs)
    POST [ tptr tvoid ]
      PROP ()
      RETURN (dst)
      SEP (raw_memvals sh_dst dst mvs; raw_memvals sh_src src mvs).

(* ========================================================================= *)
(* 1. keel_gc_core_checked_align8                                            *)
(* ========================================================================= *)

Definition checked_align8_spec : ident * funspec :=
  DECLARE _keel_gc_core_checked_align8
    WITH size : Z, out : val, sh_out : share, old_out : val
    PRE [ tulong, tptr tulong ]
      PROP (writable_share sh_out;
            0 <= size <= Int64.max_unsigned)
      PARAMS (Vlong (Int64.repr size); out)
      SEP (data_at sh_out tulong old_out out)
    POST [ tint ]
      PROP ()
      RETURN (Vint (if zlt (Int64.max_unsigned - 7) (align8_clamped size)
                    then Int.zero else Int.one))
      SEP (data_at sh_out tulong
             (if zlt (Int64.max_unsigned - 7) (align8_clamped size)
              then old_out
              else Vlong (Int64.repr (align8_z size))) out).

(* ========================================================================= *)
(* 2. keel_gc_core_nursery_alloc                                             *)
(* ========================================================================= *)

Definition nursery_alloc_spec : ident * funspec :=
  DECLARE _keel_gc_core_nursery_alloc
    WITH arena : val, kind : Z, aligned_size : Z,
         sh_ar : share, sh_buf : share, ar : ArenaState, free_bytes : list val
    PRE [ tptr t_arena, tuchar, tulong ]
      PROP (writable_share sh_ar; writable_share sh_buf;
            0 <= kind <= Byte.max_unsigned;
            0 <= aligned_size <= Int64.max_unsigned;
            0 <= ar_cap ar <= Ptrofs.max_unsigned; ar_cap ar <= Int64.max_unsigned;
            0 <= ar_used ar <= Int64.max_unsigned;
            isptr (ar_base ar);
            (ar_used ar <= ar_cap ar ->
              Zlength free_bytes = ar_cap ar - ar_used ar /\
              (match offset_val (ar_used ar) (ar_base ar) with
               | Vptr _ ofs => Ptrofs.unsigned ofs + (ar_cap ar - ar_used ar) < Ptrofs.modulus
               | _ => False
               end) /\
              (nursery_alloc_ok (ar_used ar) (ar_cap ar) aligned_size = true ->
                field_compatible t_hdr nil (offset_val (ar_used ar) (ar_base ar)))))
      PARAMS (arena; Vint (Int.repr kind); Vlong (Int64.repr aligned_size))
      SEP (data_at sh_ar t_arena
             (ar_base ar, (Vlong (Int64.repr (ar_cap ar)), Vlong (Int64.repr (ar_used ar)))) arena;
           if zle (ar_used ar) (ar_cap ar)
           then data_at sh_buf (tarray tuchar (ar_cap ar - ar_used ar))
                  free_bytes (offset_val (ar_used ar) (ar_base ar))
           else emp)
    POST [ tptr t_hdr ]
      PROP ()
      RETURN (if nursery_alloc_ok (ar_used ar) (ar_cap ar) aligned_size
              then offset_val (ar_used ar) (ar_base ar)
              else nullval)
      SEP (if nursery_alloc_ok (ar_used ar) (ar_cap ar) aligned_size
           then
             data_at sh_ar t_arena
               (ar_base ar, (Vlong (Int64.repr (ar_cap ar)),
                             Vlong (Int64.repr (ar_used ar + aligned_size)))) arena *
             data_at sh_buf t_hdr
               (hdr_rep 0 (mkHdrMeta kind 0 0 aligned_size nullval))
               (offset_val (ar_used ar) (ar_base ar)) *
             raw_memvals sh_buf
               (offset_val (ar_used ar + KEEL_HDR_SIZE_Z) (ar_base ar))
               (repeat (Byte Byte.zero) (Z.to_nat (aligned_size - KEEL_HDR_SIZE_Z))) *
             data_at sh_buf (tarray tuchar (ar_cap ar - ar_used ar - aligned_size))
               (sublist aligned_size (ar_cap ar - ar_used ar) free_bytes)
               (offset_val (ar_used ar + aligned_size) (ar_base ar))
           else
             data_at sh_ar t_arena
               (ar_base ar, (Vlong (Int64.repr (ar_cap ar)),
                             Vlong (Int64.repr (ar_used ar)))) arena *
             (if zle (ar_used ar) (ar_cap ar)
              then data_at sh_buf (tarray tuchar (ar_cap ar - ar_used ar))
                     free_bytes (offset_val (ar_used ar) (ar_base ar))
              else emp)).

(* ========================================================================= *)
(* 3. keel_gc_core_poison_nursery                                            *)
(* ========================================================================= *)

Definition poison_nursery_spec : ident * funspec :=
  DECLARE _keel_gc_core_poison_nursery
    WITH arena : val, poison_byte : Z, sh_ar : share, sh_buf : share,
         ar : ArenaState, old_bytes : list val
    PRE [ tptr t_arena, tuchar ]
      PROP (writable_share sh_ar; writable_share sh_buf;
            0 <= poison_byte <= Byte.max_unsigned;
            0 <= ar_cap ar <= Ptrofs.max_unsigned; ar_cap ar <= Int64.max_unsigned;
            0 <= ar_used ar <= Int64.max_unsigned;
            isptr (ar_base ar);
            Zlength old_bytes = ar_cap ar)
      PARAMS (arena; Vint (Int.repr poison_byte))
      SEP (data_at sh_ar t_arena
             (ar_base ar, (Vlong (Int64.repr (ar_cap ar)), Vlong (Int64.repr (ar_used ar)))) arena;
           data_at sh_buf (tarray tuchar (ar_cap ar)) old_bytes (ar_base ar))
    POST [ tvoid ]
      PROP ()
      RETURN ()
      SEP (data_at sh_ar t_arena
             (ar_base ar, (Vlong (Int64.repr (ar_cap ar)), Vlong Int64.zero)) arena;
           data_at sh_buf (tarray tuchar (ar_cap ar))
             (Zrepeat (Vint (Int.repr poison_byte)) (ar_cap ar)) (ar_base ar)).

(* ========================================================================= *)
(* 4. keel_gc_core_write_barrier                                             *)
(* ========================================================================= *)

Definition wb_objs_sep (sh_o sh_c : share) (owner child : val)
    (ofl : Z) (om : HdrMeta) (cfl : Z) (cm : HdrMeta) : mpred :=
  if eq_dec owner child then
    if eq_dec owner nullval then emp
    else data_at sh_o t_hdr (hdr_rep ofl om) owner
  else
    (if eq_dec owner nullval then emp else data_at sh_o t_hdr (hdr_rep ofl om) owner) *
    (if eq_dec child nullval then emp else data_at sh_c t_hdr (hdr_rep cfl cm) child).

Definition write_barrier_spec : ident * funspec :=
  DECLARE _keel_gc_core_write_barrier
    WITH remset : val, owner : val, child : val,
         shs : (share * share * share * share),
         rs : RemsetState, ofl : Z, om : HdrMeta, cfl : Z, cm : HdrMeta
    PRE [ tptr t_remset, tptr t_hdr, tptr t_hdr ]
      PROP (let '(sh_rs, sh_entries, sh_owner, sh_child) := shs in
            writable_share sh_rs /\ writable_share sh_entries /\
            writable_share sh_owner /\ readable_share sh_child;
            is_pointer_or_null owner; is_pointer_or_null child;
            0 <= ofl <= Byte.max_unsigned; 0 <= cfl <= Byte.max_unsigned;
            hdr_meta_valid om; hdr_meta_valid cm;
            owner = child -> ofl = cfl /\ om = cm;
            0 <= rs_count rs <= Int64.max_unsigned;
            0 <= rs_cap rs <= Ptrofs.max_unsigned; rs_cap rs <= Int64.max_unsigned;
            Zlength (rs_entries rs) = rs_cap rs)
      PARAMS (remset; owner; child)
      SEP (let '(sh_rs, sh_entries, sh_owner, sh_child) := shs in
           data_at sh_rs t_remset
             (rs_entries_ptr rs, (Vlong (Int64.repr (rs_count rs)), Vlong (Int64.repr (rs_cap rs)))) remset *
           data_at sh_entries (tarray (tptr t_hdr) (rs_cap rs)) (rs_entries rs) (rs_entries_ptr rs) *
           wb_objs_sep sh_owner sh_child owner child ofl om cfl cm)
    POST [ tint ]
      PROP ()
      RETURN (Vint (match classify_wb owner child ofl cfl (rs_count rs) (rs_cap rs) with
                    | WbNoop => Int.zero
                    | WbNeedStorage => Int.repr (-1)
                    | WbRecorded => Int.one
                    end))
      SEP (let '(sh_rs, sh_entries, sh_owner, sh_child) := shs in
           match classify_wb owner child ofl cfl (rs_count rs) (rs_cap rs) with
           | WbRecorded =>
               data_at sh_rs t_remset
                 (rs_entries_ptr rs, (Vlong (Int64.repr (rs_count rs + 1)), Vlong (Int64.repr (rs_cap rs)))) remset *
               data_at sh_entries (tarray (tptr t_hdr) (rs_cap rs))
                 (upd_Znth (rs_count rs) (rs_entries rs) owner) (rs_entries_ptr rs) *
               wb_objs_sep sh_owner sh_child owner child
                 (Z.lor ofl KEEL_GC_CORE_REMEMBERED_Z) om cfl cm
           | WbNoop | WbNeedStorage =>
               data_at sh_rs t_remset
                 (rs_entries_ptr rs, (Vlong (Int64.repr (rs_count rs)), Vlong (Int64.repr (rs_cap rs)))) remset *
               data_at sh_entries (tarray (tptr t_hdr) (rs_cap rs)) (rs_entries rs) (rs_entries_ptr rs) *
               wb_objs_sep sh_owner sh_child owner child ofl om cfl cm
           end).

(* ========================================================================= *)
(* 5. keel_gc_core_cheney_next                                               *)
(* ========================================================================= *)

Definition cheney_next_spec : ident * funspec :=
  DECLARE _keel_gc_core_cheney_next
    WITH wl : val, sh_wl : share, sh_items : share, ws : WlState
    PRE [ tptr t_worklist ]
      PROP (writable_share sh_wl; readable_share sh_items;
            0 <= wl_scan ws <= wl_free ws; wl_free ws <= wl_cap ws;
            wl_cap ws <= Ptrofs.max_unsigned; wl_cap ws <= Int64.max_unsigned;
            Zlength (wl_entries ws) = wl_cap ws;
            Forall is_pointer_or_null (wl_entries ws))
      PARAMS (wl)
      SEP (data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl;
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws))
    POST [ tptr t_hdr ]
      PROP ()
      RETURN (if zlt (wl_scan ws) (wl_free ws) then Znth (wl_scan ws) (wl_entries ws) else nullval)
      SEP (data_at sh_wl t_worklist
             (wl_items ws,
              (Vlong (Int64.repr (if zlt (wl_scan ws) (wl_free ws)
                                  then wl_scan ws + 1 else wl_scan ws)),
               (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl;
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws)).

(* ========================================================================= *)
(* 6. keel_gc_core_mark_slot                                                 *)
(* ========================================================================= *)

Definition mark_slot_spec : ident * funspec :=
  DECLARE _keel_gc_core_mark_slot
    WITH obj : val, wl : val, shs : (share * share * share),
         fl : Z, m : HdrMeta, ws : WlState
    PRE [ tptr t_hdr, tptr t_worklist ]
      PROP (let '(sh_obj, sh_wl, sh_items) := shs in
            writable_share sh_obj /\ writable_share sh_wl /\ writable_share sh_items;
            is_pointer_or_null obj;
            0 <= fl <= Byte.max_unsigned; hdr_meta_valid m;
            0 <= wl_scan ws <= Int64.max_unsigned;
            0 <= wl_free ws <= Int64.max_unsigned;
            0 <= wl_cap ws <= Ptrofs.max_unsigned; wl_cap ws <= Int64.max_unsigned;
            Zlength (wl_entries ws) = wl_cap ws)
      PARAMS (obj; wl)
      SEP (let '(sh_obj, sh_wl, sh_items) := shs in
           (if eq_dec obj nullval then emp else data_at sh_obj t_hdr (hdr_rep fl m) obj) *
           data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws))
    POST [ tint ]
      PROP ()
      RETURN (Vint (match classify_mark obj fl (wl_free ws) (wl_cap ws) with
                    | MarkNoop => Int.zero
                    | MarkNeedStorage => Int.repr (-1)
                    | MarkRecorded => Int.one
                    end))
      SEP (let '(sh_obj, sh_wl, sh_items) := shs in
           match classify_mark obj fl (wl_free ws) (wl_cap ws) with
           | MarkRecorded =>
               data_at sh_obj t_hdr (hdr_rep (Z.lor fl KEEL_GC_CORE_MARKED_Z) m) obj *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws + 1)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws))
                 (upd_Znth (wl_free ws) (wl_entries ws) obj) (wl_items ws)
           | MarkNoop | MarkNeedStorage =>
               (if eq_dec obj nullval then emp else data_at sh_obj t_hdr (hdr_rep fl m) obj) *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws)
           end).

(* ========================================================================= *)
(* 7. keel_gc_core_sweep_step                                                *)
(* ========================================================================= *)

Definition sweep_step_spec : ident * funspec :=
  DECLARE _keel_gc_core_sweep_step
    WITH cursor : val, cur : val, old_list : val, out_adv : val,
         shs : (share * share * share * share),
         fl : Z, m : HdrMeta, ost : OldState
    PRE [ tptr (tptr t_hdr), tptr t_oldlist, tptr tint ]
      PROP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
            writable_share sh_cp /\ writable_share sh_cur /\
            writable_share sh_old /\ writable_share sh_adv;
            is_pointer_or_null cur;
            0 <= fl <= Byte.max_unsigned; hdr_meta_valid m;
            is_pointer_or_null (os_head ost);
            0 <= os_count ost <= Int64.max_unsigned;
            0 <= os_bytes ost <= Int64.max_unsigned;
            classify_sweep cur fl = SweepUnlink ->
              1 <= os_count ost /\ hm_size m <= os_bytes ost)
      PARAMS (cursor; old_list; out_adv)
      SEP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
           data_at sh_cp (tptr t_hdr) cur cursor *
           (if eq_dec cur nullval then emp else data_at sh_cur t_hdr (hdr_rep fl m) cur) *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at_ sh_adv tint out_adv)
    POST [ tptr t_hdr ]
      PROP ()
      RETURN (match classify_sweep cur fl with
              | SweepEnd | SweepRetain => nullval
              | SweepUnlink => cur
              end)
      SEP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
           match classify_sweep cur fl with
           | SweepEnd =>
               data_at sh_cp (tptr t_hdr) nullval cursor *
               data_at sh_old t_oldlist
                 (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
               data_at sh_adv tint (Vint Int.zero) out_adv
           | SweepRetain =>
               data_at sh_cp (tptr t_hdr) cur cursor *
               data_at sh_cur t_hdr (hdr_rep (Z.land fl (Z.lnot KEEL_GC_CORE_MARKED_Z)) m) cur *
               data_at sh_old t_oldlist
                 (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
               data_at sh_adv tint (Vint Int.one) out_adv
           | SweepUnlink =>
               data_at sh_cp (tptr t_hdr) (hm_next m) cursor *
               data_at sh_cur t_hdr
                 (hdr_rep fl (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) (hm_size m) nullval)) cur *
               data_at sh_old t_oldlist
                 (os_head ost, (Vlong (Int64.repr (os_count ost - 1)),
                                Vlong (Int64.repr (os_bytes ost - hm_size m)))) old_list *
               data_at sh_adv tint (Vint Int.zero) out_adv
           end).

(* ========================================================================= *)
(* 8. keel_gc_core_forward_slot (All Branches + Arbitrary Payload >= 24 B)   *)
(* ========================================================================= *)

Definition src_obj_sep (sh_src : share) (src : val) (sfl : Z) (m : HdrMeta)
    (mvs : list memval) : mpred :=
  if eq_dec src nullval then emp
  else
    data_at sh_src t_hdr (hdr_rep sfl m) src *
    (if zlt KEEL_HDR_SIZE_Z (hm_size m)
     then raw_memvals sh_src (offset_val KEEL_HDR_SIZE_Z src) mvs
     else emp).

Definition dst_buf_pre (sh_dst : share) (dst_copy : val) (sz : Z) : mpred :=
  if eq_dec dst_copy nullval then emp
  else if zlt sz KEEL_HDR_SIZE_Z then valid_pointer dst_copy
  else
    data_at_ sh_dst t_hdr dst_copy *
    (if zlt KEEL_HDR_SIZE_Z sz
     then memory_block sh_dst (sz - KEEL_HDR_SIZE_Z) (offset_val KEEL_HDR_SIZE_Z dst_copy)
     else emp).

Definition dst_buf_promoted (sh_dst : share) (dst_copy : val) (m : HdrMeta)
    (old_head : val) (mvs : list memval) : mpred :=
  data_at sh_dst t_hdr
    (hdr_rep KEEL_GC_CORE_OLD_Z
      (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) (hm_size m) old_head)) dst_copy *
  (if zlt KEEL_HDR_SIZE_Z (hm_size m)
   then raw_memvals sh_dst (offset_val KEEL_HDR_SIZE_Z dst_copy) mvs
   else emp).

Definition forward_slot_spec : ident * funspec :=
  DECLARE _keel_gc_core_forward_slot
    WITH slot : val, src : val, dst_copy : val, old_list : val, wl : val,
         shs : (share * share * share * share * share * share),
         sfl : Z, m : HdrMeta, mvs : list memval, ost : OldState, ws : WlState
    PRE [ tptr (tptr t_hdr), tptr t_hdr, tptr t_oldlist, tptr t_worklist ]
      PROP (let '(sh_slot, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
            writable_share sh_slot /\ writable_share sh_src /\ writable_share sh_dst /\
            writable_share sh_old /\ writable_share sh_wl /\ writable_share sh_items;
            is_pointer_or_null src; is_pointer_or_null dst_copy;
            is_pointer_or_null (os_head ost);
            0 <= sfl <= Byte.max_unsigned; hdr_meta_valid m;
            (hm_size m > KEEL_HDR_SIZE_Z ->
              Zlength mvs = hm_size m - KEEL_HDR_SIZE_Z /\
              hm_size m - KEEL_HDR_SIZE_Z <= Ptrofs.max_unsigned);
            0 <= os_count ost <= Int64.max_unsigned;
            0 <= os_bytes ost <= Int64.max_unsigned;
            0 <= wl_scan ws <= Int64.max_unsigned;
            0 <= wl_free ws <= Int64.max_unsigned;
            0 <= wl_cap ws <= Ptrofs.max_unsigned; wl_cap ws <= Int64.max_unsigned;
            Zlength (wl_entries ws) = wl_cap ws;
            classify_forward src dst_copy sfl (hm_size m) (wl_free ws) (wl_cap ws) = FwdPromote ->
              os_count ost < Int64.max_unsigned /\
              os_bytes ost <= Int64.max_unsigned - hm_size m)
      PARAMS (slot; dst_copy; old_list; wl)
      SEP (let '(sh_slot, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           data_at sh_slot (tptr t_hdr) src slot *
           src_obj_sep sh_src src sfl m mvs *
           dst_buf_pre sh_dst dst_copy (hm_size m) *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws))
    POST [ tint ]
      PROP ()
      RETURN (Vint (match classify_forward src dst_copy sfl (hm_size m) (wl_free ws) (wl_cap ws) with
                    | FwdNoop | FwdAlready => Int.zero
                    | FwdNeedStorage => Int.repr (-1)
                    | FwdPromote => Int.one
                    end))
      SEP (let '(sh_slot, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           match classify_forward src dst_copy sfl (hm_size m) (wl_free ws) (wl_cap ws) with
           | FwdNoop | FwdNeedStorage =>
               data_at sh_slot (tptr t_hdr) src slot *
               src_obj_sep sh_src src sfl m mvs *
               dst_buf_pre sh_dst dst_copy (hm_size m) *
               data_at sh_old t_oldlist
                 (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws)
           | FwdAlready =>
               data_at sh_slot (tptr t_hdr) (hm_next m) slot *
               src_obj_sep sh_src src sfl m mvs *
               dst_buf_pre sh_dst dst_copy (hm_size m) *
               data_at sh_old t_oldlist
                 (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws)
           | FwdPromote =>
               data_at sh_slot (tptr t_hdr) dst_copy slot *
               src_obj_sep sh_src src (Z.lor sfl KEEL_GC_CORE_FORWARDED_Z)
                 (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) (hm_size m) dst_copy) mvs *
               dst_buf_promoted sh_dst dst_copy m (os_head ost) mvs *
               data_at sh_old t_oldlist
                 (dst_copy, (Vlong (Int64.repr (os_count ost + 1)),
                             Vlong (Int64.repr (os_bytes ost + hm_size m)))) old_list *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws + 1)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws))
                 (upd_Znth (wl_free ws) (wl_entries ws) dst_copy) (wl_items ws)
           end).

(* ========================================================================= *)
(* 9. keel_gc_core_rewrite_fat_handle (All Branches, Preserves offset & len) *)
(* ========================================================================= *)

Definition rewrite_fat_handle_spec : ident * funspec :=
  DECLARE _keel_gc_core_rewrite_fat_handle
    WITH handle : val, src : val, span : (Z * Z), dst_copy : val,
         old_list : val, wl : val,
         shs : (share * share * share * share * share * share),
         sfl : Z, m : HdrMeta, mvs : list memval, ost : OldState, ws : WlState
    PRE [ tptr t_fat, tptr t_hdr, tptr t_oldlist, tptr t_worklist ]
      PROP (let '(sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
            writable_share sh_h /\ writable_share sh_src /\ writable_share sh_dst /\
            writable_share sh_old /\ writable_share sh_wl /\ writable_share sh_items;
            is_pointer_or_null src; is_pointer_or_null dst_copy;
            is_pointer_or_null (os_head ost);
            0 <= fst span <= Int64.max_unsigned;
            0 <= snd span <= Int64.max_unsigned;
            0 <= sfl <= Byte.max_unsigned; hdr_meta_valid m;
            (hm_size m > KEEL_HDR_SIZE_Z ->
              Zlength mvs = hm_size m - KEEL_HDR_SIZE_Z /\
              hm_size m - KEEL_HDR_SIZE_Z <= Ptrofs.max_unsigned);
            0 <= os_count ost <= Int64.max_unsigned;
            0 <= os_bytes ost <= Int64.max_unsigned;
            0 <= wl_scan ws <= Int64.max_unsigned;
            0 <= wl_free ws <= Int64.max_unsigned;
            0 <= wl_cap ws <= Ptrofs.max_unsigned; wl_cap ws <= Int64.max_unsigned;
            Zlength (wl_entries ws) = wl_cap ws;
            classify_forward src dst_copy sfl (hm_size m) (wl_free ws) (wl_cap ws) = FwdPromote ->
              os_count ost < Int64.max_unsigned /\
              os_bytes ost <= Int64.max_unsigned - hm_size m)
      PARAMS (handle; dst_copy; old_list; wl)
      SEP (let '(sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           data_at sh_h t_fat
             (src, (Vlong (Int64.repr (fst span)), Vlong (Int64.repr (snd span)))) handle *
           src_obj_sep sh_src src sfl m mvs *
           dst_buf_pre sh_dst dst_copy (hm_size m) *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws))
    POST [ tint ]
      PROP ()
      RETURN (Vint (match classify_forward src dst_copy sfl (hm_size m) (wl_free ws) (wl_cap ws) with
                    | FwdNoop | FwdAlready => Int.zero
                    | FwdNeedStorage => Int.repr (-1)
                    | FwdPromote => Int.one
                    end))
      SEP (let '(sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           match classify_forward src dst_copy sfl (hm_size m) (wl_free ws) (wl_cap ws) with
           | FwdNoop | FwdNeedStorage =>
               data_at sh_h t_fat
                 (src, (Vlong (Int64.repr (fst span)), Vlong (Int64.repr (snd span)))) handle *
               src_obj_sep sh_src src sfl m mvs *
               dst_buf_pre sh_dst dst_copy (hm_size m) *
               data_at sh_old t_oldlist
                 (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws)
           | FwdAlready =>
               data_at sh_h t_fat
                 (hm_next m, (Vlong (Int64.repr (fst span)), Vlong (Int64.repr (snd span)))) handle *
               src_obj_sep sh_src src sfl m mvs *
               dst_buf_pre sh_dst dst_copy (hm_size m) *
               data_at sh_old t_oldlist
                 (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws)
           | FwdPromote =>
               data_at sh_h t_fat
                 (dst_copy, (Vlong (Int64.repr (fst span)), Vlong (Int64.repr (snd span)))) handle *
               src_obj_sep sh_src src (Z.lor sfl KEEL_GC_CORE_FORWARDED_Z)
                 (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) (hm_size m) dst_copy) mvs *
               dst_buf_promoted sh_dst dst_copy m (os_head ost) mvs *
               data_at sh_old t_oldlist
                 (dst_copy, (Vlong (Int64.repr (os_count ost + 1)),
                             Vlong (Int64.repr (os_bytes ost + hm_size m)))) old_list *
               data_at sh_wl t_worklist
                 (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
                 (Vlong (Int64.repr (wl_free ws + 1)), Vlong (Int64.repr (wl_cap ws))))) wl *
               data_at sh_items (tarray (tptr t_hdr) (wl_cap ws))
                 (upd_Znth (wl_free ws) (wl_entries ws) dst_copy) (wl_items ws)
           end).

(* ========================================================================= *)
(* Single Unified Global Function Specification Table for keel_gc_core.c     *)
(* ========================================================================= *)

Definition Gprog_gc_core : funspecs :=
  ltac:(with_library prog
    [ memcpy_spec;
      checked_align8_spec;
      nursery_alloc_spec;
      poison_nursery_spec;
      write_barrier_spec;
      cheney_next_spec;
      mark_slot_spec;
      sweep_step_spec;
      forward_slot_spec;
      rewrite_fat_handle_spec ]).

(* ========================================================================= *)
(* Shared Proof Tactics                                                      *)
(* ========================================================================= *)

Ltac fv3b_cbn_recs :=
  cbn [wl_items wl_entries wl_scan wl_free wl_cap
       ar_base ar_cap ar_used
       hm_kind hm_res hm_res2 hm_size hm_next
       os_head os_count os_bytes
       rs_entries_ptr rs_entries rs_count rs_cap fst snd];
  repeat match goal with
  | H : ?T |- _ =>
      match type of T with
      | Prop => progress cbn [wl_items wl_entries wl_scan wl_free wl_cap
                              ar_base ar_cap ar_used
                              hm_kind hm_res hm_res2 hm_size hm_next
                              os_head os_count os_bytes
                              rs_entries_ptr rs_entries rs_count rs_cap fst snd] in H
      end
  end.

Ltac fv3b_unpack_pre :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : hdr_meta_valid _ |- _ => destruct H as [? [? [? [? ?]]]]
  end.
