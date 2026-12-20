(** M1 C11 GC Proof Blocker Spike — Deductive VST 3.2beta (Iris-backed) + CompCert Clight
    verification directly against runtime/native/keel_gc_core.c.

    Covers all 4 mandatory M1 blocker obligations with complete Qed proofs:
      1. Cross-object Cheney scan loop index bound (keel_gc_core_cheney_next: scan < free_idx)
      2. UB-free object header & forwarding-tag update (keel_gc_core_forward_slot)
      3. Fat-handle (base_obj, offset, len) root-slot rewrite (keel_gc_core_rewrite_fat_handle)
      4. Remembered-set write barrier + old-gen mark-sweep step
         (keel_gc_core_write_barrier, keel_gc_core_sweep_step) *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.compat. Import NoOracle.
Require Import KeelProofs.c11_spike.keel_gc_core_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_hdr : type := Tstruct _KeelGcCoreHdr noattr.
Definition t_fat : type := Tstruct _KeelGcCoreFatHandle noattr.
Definition t_remset : type := Tstruct _KeelGcCoreRemset noattr.
Definition t_oldlist : type := Tstruct _KeelGcCoreOldList noattr.
Definition t_worklist : type := Tstruct _KeelGcCoreWorklist noattr.

Definition KEEL_GC_CORE_OLD_Z : Z := 1.
Definition KEEL_GC_CORE_MARKED_Z : Z := 2.
Definition KEEL_GC_CORE_REMEMBERED_Z : Z := 4.
Definition KEEL_GC_CORE_FORWARDED_Z : Z := 8.
Definition KEEL_HDR_SIZE_Z : Z := 24.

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
(* Blocker 1: Cross-object Cheney scan loop bound (scan < free_idx)          *)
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
(* Blocker 2: UB-free forwarding tag & nursery-to-old evacuation             *)
(* ========================================================================= *)

Definition forward_slot_forwarded_spec : ident * funspec :=
  DECLARE _keel_gc_core_forward_slot
    WITH slot : val, src : val, dst_copy : val, old_list : val, wl : val,
         sh_slot : share, sh_src : share, m : HdrMeta
    PRE [ tptr (tptr t_hdr), tptr t_hdr, tptr t_oldlist, tptr t_worklist ]
      PROP (writable_share sh_slot; readable_share sh_src;
            isptr src; hdr_meta_valid m)
      PARAMS (slot; dst_copy; old_list; wl)
      SEP (data_at sh_slot (tptr t_hdr) src slot;
           data_at sh_src t_hdr (hdr_rep KEEL_GC_CORE_FORWARDED_Z m) src)
    POST [ tint ]
      PROP ()
      RETURN (Vint Int.zero)
      SEP (data_at sh_slot (tptr t_hdr) (hm_next m) slot;
           data_at sh_src t_hdr (hdr_rep KEEL_GC_CORE_FORWARDED_Z m) src).

Definition forward_slot_promote_spec : ident * funspec :=
  DECLARE _keel_gc_core_forward_slot
    WITH slot : val, src : val, dst_copy : val, old_list : val, wl : val,
         shs : (share * share * share * share * share * share),
         m : HdrMeta, ost : OldState, ws : WlState
    PRE [ tptr (tptr t_hdr), tptr t_hdr, tptr t_oldlist, tptr t_worklist ]
      PROP (let '(sh_slot, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
            writable_share sh_slot /\ writable_share sh_src /\ writable_share sh_dst /\
            writable_share sh_old /\ writable_share sh_wl /\ writable_share sh_items;
            isptr src; isptr dst_copy; is_pointer_or_null (os_head ost);
            hdr_meta_valid m; hm_size m = KEEL_HDR_SIZE_Z;
            0 <= os_count ost < Int64.max_unsigned;
            0 <= os_bytes ost <= Int64.max_unsigned - KEEL_HDR_SIZE_Z;
            0 <= wl_scan ws <= wl_free ws; wl_free ws < wl_cap ws;
            wl_cap ws <= Ptrofs.max_unsigned; wl_cap ws <= Int64.max_unsigned;
            Zlength (wl_entries ws) = wl_cap ws;
            Forall is_pointer_or_null (wl_entries ws))
      PARAMS (slot; dst_copy; old_list; wl)
      SEP (let '(sh_slot, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           data_at sh_slot (tptr t_hdr) src slot *
           data_at sh_src t_hdr (hdr_rep 0 m) src *
           data_at_ sh_dst t_hdr dst_copy *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws))
    POST [ tint ]
      PROP ()
      RETURN (Vint Int.one)
      SEP (let '(sh_slot, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           data_at sh_slot (tptr t_hdr) dst_copy slot *
           data_at sh_src t_hdr
             (hdr_rep KEEL_GC_CORE_FORWARDED_Z
               (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) KEEL_HDR_SIZE_Z dst_copy)) src *
           data_at sh_dst t_hdr
             (hdr_rep KEEL_GC_CORE_OLD_Z
               (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) KEEL_HDR_SIZE_Z (os_head ost))) dst_copy *
           data_at sh_old t_oldlist
             (dst_copy, (Vlong (Int64.repr (os_count ost + 1)),
                         Vlong (Int64.repr (os_bytes ost + KEEL_HDR_SIZE_Z)))) old_list *
           data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws + 1)), Vlong (Int64.repr (wl_cap ws))))) wl *
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws))
             (upd_Znth (wl_free ws) (wl_entries ws) dst_copy) (wl_items ws)).

(* ========================================================================= *)
(* Blocker 3: Fat-handle (base_obj, offset, len) root-slot rewrite           *)
(* ========================================================================= *)

Definition rewrite_fat_handle_promote_spec : ident * funspec :=
  DECLARE _keel_gc_core_rewrite_fat_handle
    WITH handle : val, src : val, span : (Z * Z), dst_copy : val,
         old_list : val, wl : val,
         shs : (share * share * share * share * share * share),
         m : HdrMeta, ost : OldState, ws : WlState
    PRE [ tptr t_fat, tptr t_hdr, tptr t_oldlist, tptr t_worklist ]
      PROP (let '(sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
            writable_share sh_h /\ writable_share sh_src /\ writable_share sh_dst /\
            writable_share sh_old /\ writable_share sh_wl /\ writable_share sh_items;
            isptr src; isptr dst_copy; is_pointer_or_null (os_head ost);
            0 <= fst span <= Int64.max_unsigned;
            0 <= snd span <= Int64.max_unsigned;
            hdr_meta_valid m; hm_size m = KEEL_HDR_SIZE_Z;
            0 <= os_count ost < Int64.max_unsigned;
            0 <= os_bytes ost <= Int64.max_unsigned - KEEL_HDR_SIZE_Z;
            0 <= wl_scan ws <= wl_free ws; wl_free ws < wl_cap ws;
            wl_cap ws <= Ptrofs.max_unsigned; wl_cap ws <= Int64.max_unsigned;
            Zlength (wl_entries ws) = wl_cap ws;
            Forall is_pointer_or_null (wl_entries ws))
      PARAMS (handle; dst_copy; old_list; wl)
      SEP (let '(sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           data_at sh_h t_fat
             (src, (Vlong (Int64.repr (fst span)), Vlong (Int64.repr (snd span)))) handle *
           data_at sh_src t_hdr (hdr_rep 0 m) src *
           data_at_ sh_dst t_hdr dst_copy *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws)), Vlong (Int64.repr (wl_cap ws))))) wl *
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws)) (wl_entries ws) (wl_items ws))
    POST [ tint ]
      PROP ()
      RETURN (Vint Int.one)
      SEP (let '(sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items) := shs in
           data_at sh_h t_fat
             (dst_copy, (Vlong (Int64.repr (fst span)), Vlong (Int64.repr (snd span)))) handle *
           data_at sh_src t_hdr
             (hdr_rep KEEL_GC_CORE_FORWARDED_Z
               (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) KEEL_HDR_SIZE_Z dst_copy)) src *
           data_at sh_dst t_hdr
             (hdr_rep KEEL_GC_CORE_OLD_Z
               (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) KEEL_HDR_SIZE_Z (os_head ost))) dst_copy *
           data_at sh_old t_oldlist
             (dst_copy, (Vlong (Int64.repr (os_count ost + 1)),
                         Vlong (Int64.repr (os_bytes ost + KEEL_HDR_SIZE_Z)))) old_list *
           data_at sh_wl t_worklist
             (wl_items ws, (Vlong (Int64.repr (wl_scan ws)),
             (Vlong (Int64.repr (wl_free ws + 1)), Vlong (Int64.repr (wl_cap ws))))) wl *
           data_at sh_items (tarray (tptr t_hdr) (wl_cap ws))
             (upd_Znth (wl_free ws) (wl_entries ws) dst_copy) (wl_items ws)).

(* ========================================================================= *)
(* Blocker 4a: Remembered-set write barrier (old -> young)                   *)
(* ========================================================================= *)

Definition write_barrier_record_spec : ident * funspec :=
  DECLARE _keel_gc_core_write_barrier
    WITH remset : val, owner : val, child : val,
         shs : (share * share * share * share),
         rs : RemsetState, om : HdrMeta, cm : HdrMeta
    PRE [ tptr t_remset, tptr t_hdr, tptr t_hdr ]
      PROP (let '(sh_rs, sh_entries, sh_owner, sh_child) := shs in
            writable_share sh_rs /\ writable_share sh_entries /\
            writable_share sh_owner /\ readable_share sh_child;
            isptr owner; isptr child;
            0 <= rs_count rs < rs_cap rs; rs_cap rs <= Ptrofs.max_unsigned; rs_cap rs <= Int64.max_unsigned;
            Zlength (rs_entries rs) = rs_cap rs;
            hdr_meta_valid om; hdr_meta_valid cm)
      PARAMS (remset; owner; child)
      SEP (let '(sh_rs, sh_entries, sh_owner, sh_child) := shs in
           data_at sh_rs t_remset
             (rs_entries_ptr rs, (Vlong (Int64.repr (rs_count rs)), Vlong (Int64.repr (rs_cap rs)))) remset *
           data_at sh_entries (tarray (tptr t_hdr) (rs_cap rs)) (rs_entries rs) (rs_entries_ptr rs) *
           data_at sh_owner t_hdr (hdr_rep KEEL_GC_CORE_OLD_Z om) owner *
           data_at sh_child t_hdr (hdr_rep 0 cm) child)
    POST [ tint ]
      PROP ()
      RETURN (Vint Int.one)
      SEP (let '(sh_rs, sh_entries, sh_owner, sh_child) := shs in
           data_at sh_rs t_remset
             (rs_entries_ptr rs, (Vlong (Int64.repr (rs_count rs + 1)), Vlong (Int64.repr (rs_cap rs)))) remset *
           data_at sh_entries (tarray (tptr t_hdr) (rs_cap rs))
             (upd_Znth (rs_count rs) (rs_entries rs) owner) (rs_entries_ptr rs) *
           data_at sh_owner t_hdr
             (hdr_rep (Z.lor KEEL_GC_CORE_OLD_Z KEEL_GC_CORE_REMEMBERED_Z) om) owner *
           data_at sh_child t_hdr (hdr_rep 0 cm) child).

(* ========================================================================= *)
(* Blocker 4b: Old-gen mark-sweep step (unlink unmarked / clear marked)      *)
(* ========================================================================= *)

Definition sweep_step_unlink_spec : ident * funspec :=
  DECLARE _keel_gc_core_sweep_step
    WITH cursor : val, cur : val, old_list : val, out_adv : val,
         shs : (share * share * share * share),
         m : HdrMeta, ost : OldState
    PRE [ tptr (tptr t_hdr), tptr t_oldlist, tptr tint ]
      PROP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
            writable_share sh_cp /\ writable_share sh_cur /\
            writable_share sh_old /\ writable_share sh_adv;
            isptr cur; hdr_meta_valid m;
            0 <= hm_size m <= os_bytes ost;
            os_bytes ost <= Int64.max_unsigned;
            1 <= os_count ost <= Int64.max_unsigned)
      PARAMS (cursor; old_list; out_adv)
      SEP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
           data_at sh_cp (tptr t_hdr) cur cursor *
           data_at sh_cur t_hdr (hdr_rep KEEL_GC_CORE_OLD_Z m) cur *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at_ sh_adv tint out_adv)
    POST [ tptr t_hdr ]
      PROP ()
      RETURN (cur)
      SEP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
           data_at sh_cp (tptr t_hdr) (hm_next m) cursor *
           data_at sh_cur t_hdr
             (hdr_rep KEEL_GC_CORE_OLD_Z
               (mkHdrMeta (hm_kind m) (hm_res m) (hm_res2 m) (hm_size m) nullval)) cur *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost - 1)),
                            Vlong (Int64.repr (os_bytes ost - hm_size m)))) old_list *
           data_at sh_adv tint (Vint Int.zero) out_adv).

Definition sweep_step_marked_spec : ident * funspec :=
  DECLARE _keel_gc_core_sweep_step
    WITH cursor : val, cur : val, old_list : val, out_adv : val,
         shs : (share * share * share * share),
         m : HdrMeta, ost : OldState
    PRE [ tptr (tptr t_hdr), tptr t_oldlist, tptr tint ]
      PROP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
            writable_share sh_cp /\ writable_share sh_cur /\
            readable_share sh_old /\ writable_share sh_adv;
            isptr cur; hdr_meta_valid m;
            0 <= os_bytes ost <= Int64.max_unsigned;
            0 <= os_count ost <= Int64.max_unsigned)
      PARAMS (cursor; old_list; out_adv)
      SEP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
           data_at sh_cp (tptr t_hdr) cur cursor *
           data_at sh_cur t_hdr
             (hdr_rep (Z.lor KEEL_GC_CORE_OLD_Z KEEL_GC_CORE_MARKED_Z) m) cur *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at_ sh_adv tint out_adv)
    POST [ tptr t_hdr ]
      PROP ()
      RETURN (nullval)
      SEP (let '(sh_cp, sh_cur, sh_old, sh_adv) := shs in
           data_at sh_cp (tptr t_hdr) cur cursor *
           data_at sh_cur t_hdr (hdr_rep KEEL_GC_CORE_OLD_Z m) cur *
           data_at sh_old t_oldlist
             (os_head ost, (Vlong (Int64.repr (os_count ost)), Vlong (Int64.repr (os_bytes ost)))) old_list *
           data_at sh_adv tint (Vint Int.one) out_adv).

(* ========================================================================= *)
(* Function Spec Tables & Proofs                                             *)
(* ========================================================================= *)

Definition Gprog_promote : funspecs :=
  ltac:(with_library prog
    [ cheney_next_spec;
      forward_slot_promote_spec;
      rewrite_fat_handle_promote_spec;
      write_barrier_record_spec;
      sweep_step_unlink_spec ]).

Definition Gprog_forwarded : funspecs :=
  ltac:(with_library prog
    [ forward_slot_forwarded_spec;
      sweep_step_marked_spec ]).

Ltac cbn_recs :=
  cbn [wl_items wl_entries wl_scan wl_free wl_cap
       hm_kind hm_res hm_res2 hm_size hm_next
       os_head os_count os_bytes
       rs_entries_ptr rs_entries rs_count rs_cap fst snd];
  repeat match goal with
  | H : ?T |- _ =>
      match type of T with
      | Prop => progress cbn [wl_items wl_entries wl_scan wl_free wl_cap
                              hm_kind hm_res hm_res2 hm_size hm_next
                              os_head os_count os_bytes
                              rs_entries_ptr rs_entries rs_count rs_cap fst snd] in H
      end
  end.

Lemma body_cheney_next :
  semax_body Vprog Gprog_promote f_keel_gc_core_cheney_next cheney_next_spec.
Proof.
  start_function.
  destruct ws as [items_ptr entries scan free_idx cap]; cbn_recs.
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
      cbn_recs.
      destruct (zlt scan free_idx); [| rep_lia].
      entailer!.
  - forward.
    cbn_recs.
    destruct (zlt scan free_idx); [rep_lia |].
    entailer!.
Qed.

Ltac unpack_pre :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : hdr_meta_valid _ |- _ => destruct H as [? [? [? [? ?]]]]
  end.

Ltac contra_branch :=
  exfalso;
  repeat match goal with
  | H : context [Int.and _ _] |- _ => vm_compute in H
  | H : context [Int64.ltu _ _] |- _ => unfold Int64.ltu in H
  end;
  try discriminate; try congruence; try rep_lia.

Lemma body_forward_slot_forwarded :
  semax_body Vprog Gprog_forwarded f_keel_gc_core_forward_slot forward_slot_forwarded_spec.
Proof.
  start_function.
  destruct m as [kind res res2 sz fwd].
  unpack_pre; unfold hdr_rep; cbn_recs.
  forward.
  forward_if (temp _t'1 (Vint Int.zero)).
  - subst. contradiction.
  - forward.
    forward.
    entailer!.
  - forward_if.
    + contra_branch.
    + forward.
      forward_if.
      * forward.
        forward.
        forward.
      * exfalso.
        repeat match goal with
        | H : context [Int.and (Int.repr _) (Int.repr _)] |- _ =>
            vm_compute in H; try discriminate; try congruence
        | H : _ |- _ => try discriminate H
        end.
Qed.

Lemma body_forward_slot_promote :
  semax_body Vprog Gprog_promote f_keel_gc_core_forward_slot forward_slot_promote_spec.
Proof.
  start_function.
  destruct shs as [[[[[sh_slot sh_src] sh_dst] sh_old] sh_wl] sh_items].
  destruct m as [kind res res2 sz src_next].
  destruct ost as [old_head old_count old_bytes].
  destruct ws as [items_ptr entries scan free_idx cap].
  unpack_pre; unfold hdr_rep; cbn_recs; Intros.
  subst sz.
  forward.
  forward_if (temp _t'1 (Vint Int.zero)).
  - subst. contradiction.
  - forward.
    forward.
    entailer!.
  - forward_if.
    + contra_branch.
    + forward.
      forward_if.
      * contra_branch.
      * forward_if (temp _t'2 (Vint Int.zero)).
        -- subst. contradiction.
        -- forward.
           forward.
           forward.
           entailer!.
           unfold Int64.cmpu, Int64.ltu.
           match goal with
           | |- context [zlt ?a ?b] =>
               destruct (zlt a b) as [Hlt | Hge];
               [reflexivity | exfalso; rewrite !Int64.unsigned_repr in Hge by rep_lia; lia]
           end.
        -- forward_if.
           ++ congruence.
           ++ forward.
              forward_if.
              ** contra_branch.
              ** forward. forward.
                 forward.
                 forward. forward.
                 forward. forward.
                 forward.
                 forward. forward.
                 forward_if True.
                 --- contra_branch.
                 --- forward. entailer!.
                 --- Intros.
                     forward.
                     forward. forward.
                     forward. forward.
                     forward. forward.
                     forward.
                     forward. forward. forward. forward.
                     forward.
                     forward.
                     entailer!.
Qed.

Lemma body_rewrite_fat_handle_promote :
  semax_body Vprog Gprog_promote f_keel_gc_core_rewrite_fat_handle rewrite_fat_handle_promote_spec.
Proof.
  start_function.
  destruct shs as [[[[[sh_h sh_src] sh_dst] sh_old] sh_wl] sh_items].
  destruct span as [off len]; unpack_pre; cbn_recs; Intros.
  assert_PROP (field_compatible t_fat [StructField _base_obj] handle) by entailer!.
  unfold_data_at (data_at sh_h t_fat _ handle).
  forward_call
    (field_address t_fat [StructField _base_obj] handle,
     src, dst_copy, old_list, wl,
     (sh_h, sh_src, sh_dst, sh_old, sh_wl, sh_items),
     m, ost, ws).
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
    forward.
    unfold_data_at (data_at sh_h t_fat _ handle).
    rewrite field_at_data_at.
    entailer!.
Qed.

Lemma body_write_barrier_record :
  semax_body Vprog Gprog_promote f_keel_gc_core_write_barrier write_barrier_record_spec.
Proof.
  start_function.
  destruct shs as [[[sh_rs sh_entries] sh_owner] sh_child].
  destruct rs as [entries_ptr entries count cap].
  destruct om as [okind ores ores2 osz onext].
  destruct cm as [ckind cres cres2 csz cnext].
  unpack_pre; unfold hdr_rep; cbn_recs; Intros.
  forward_if (temp _t'1 (Vint Int.zero)).
  - subst. contradiction.
  - forward.
    entailer!.
    destruct child; try contradiction; reflexivity.
  - forward_if (temp _t'2 (Vint Int.zero)).
    + contra_branch.
    + forward.
      forward.
      entailer!.
    + forward_if (temp _t'3 (Vint Int.zero)).
      * contra_branch.
      * forward.
        forward.
        entailer!.
      * forward_if (temp _t'4 (Vint Int.zero)).
        -- contra_branch.
        -- forward.
           forward.
           entailer!.
        -- forward_if.
           ++ contra_branch.
           ++ forward.
              forward.
              forward_if.
              ** contra_branch.
              ** forward.
                 forward.
                 forward.
                 forward.
                 forward.
                 forward.
                 forward.
                 entailer!; try (rewrite Int64.add_unsigned, !Int64.unsigned_repr by rep_lia; entailer!).
Qed.

Lemma body_sweep_step_unlink :
  semax_body Vprog Gprog_promote f_keel_gc_core_sweep_step sweep_step_unlink_spec.
Proof.
  start_function.
  destruct shs as [[[sh_cp sh_cur] sh_old] sh_adv].
  destruct m as [kind res res2 sz nxt].
  destruct ost as [old_head old_count old_bytes].
  unpack_pre; unfold hdr_rep; cbn_recs; Intros.
  forward.
  forward.
  forward_if.
  - subst. contradiction.
  - forward.
    forward_if.
    + contra_branch.
    + forward.
      forward.
      forward.
      forward.
      forward.
      forward.
      forward.
      forward.
      forward.
      entailer!.
Qed.

Lemma body_sweep_step_marked :
  semax_body Vprog Gprog_forwarded f_keel_gc_core_sweep_step sweep_step_marked_spec.
Proof.
  start_function.
  destruct shs as [[[sh_cp sh_cur] sh_old] sh_adv].
  destruct m as [kind res res2 sz nxt].
  destruct ost as [old_head old_count old_bytes].
  unpack_pre; unfold hdr_rep; cbn_recs; Intros.
  forward.
  forward.
  forward_if.
  - subst. contradiction.
  - forward.
    forward_if.
    + forward.
      forward.
      forward.
      forward.
      entailer!.
    + exfalso.
      repeat match goal with
      | H : context [Int.and (Int.repr _) (Int.repr _)] |- _ =>
          vm_compute in H; try discriminate; try congruence
      | H : _ |- _ => try discriminate H
      end.
Qed.
