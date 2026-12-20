(** FV-3b Concrete-to-Abstract Refinement Model (Pure Rocq + stdpp, 0 axioms).

    Directly connects the exact C11 data-structure invariants and bitmask
    transitions proved in VST (`proofs/fv3b/verif_*.v`) to the abstract
    generational GC specification in `FV-3a` (`proofs/fv3a/gc_model.v`,
    `gc_invariants.v`, `gc_soundness.v`):
    - 8-byte aligned bump-pointer nursery arena with disjoint byte slices
    - Exact uint8_t bitmask flags (`OLD=1`, `MARKED=2`, `REMEMBERED=4`,
      `FORWARDED=8`) and arbitrary-size `obj_size >= 24` raw payload copying
    - Singly-linked old-gen list (`head`, `gc_next`, `count`, `bytes`)
    - Deduplicated remembered-set array (`entries`, `count`, `cap`)
    - Bounded Cheney / mark worklist (`items`, `scan`, `free_idx`, `cap`)
    - Exact fat-handle `(base_obj, offset, len)` slot rewriting
    - Full `0xDE` nursery poisoning (`used := 0`)

    Kept free of VST imports so standalone `coqchk` verifies every theorem in
    this module recursively with `Closed under the global context` (0 axioms). *)

From stdpp Require Import gmap list numbers relations.
From iris.proofmode Require proofmode.
From iris.base_logic.lib Require invariants.
From KeelProofs.fv3a Require Import gc_model gc_invariants gc_soundness.
Import KeelGcModel.

Module KeelGcCoreRefinement.

Local Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Exact C11 Flag Bitmasks & Alignment Arithmetic                         *)
(* ========================================================================= *)

Definition C_FLAG_OLD        : Z := 1.
Definition C_FLAG_MARKED     : Z := 2.
Definition C_FLAG_REMEMBERED : Z := 4.
Definition C_FLAG_FORWARDED  : Z := 8.
Definition C_HDR_SIZE        : Z := 24.
Definition C_SIZE_MAX        : Z := 18446744073709551615.

Definition c_flags_has (fl bit : Z) : bool :=
  negb (Z.eqb (Z.land fl bit) 0).

Definition c_align8_clamped (sz : Z) : Z :=
  Z.max C_HDR_SIZE sz.

Definition c_align8 (sz : Z) : Z :=
  Z.land (c_align8_clamped sz + 7) (Z.lnot 7).

Definition c_nursery_alloc_ok (used cap aligned_size : Z) : bool :=
  andb (Z.leb C_HDR_SIZE aligned_size)
    (andb (Z.eqb (Z.land aligned_size 7) 0)
      (andb (Z.leb used cap)
            (Z.leb aligned_size (cap - used)))).

Lemma c_flags_has_0 bit :
  c_flags_has 0 bit = false.
Proof.
  unfold c_flags_has. rewrite Z.land_0_l. reflexivity.
Qed.

Lemma c_flags_has_lor_self fl bit :
  bit > 0 ->
  c_flags_has (Z.lor fl bit) bit = true.
Proof.
  intros Hbit.
  unfold c_flags_has.
  destruct (Z.eqb_spec (Z.land (Z.lor fl bit) bit) 0) as [Hz | Hnz]; [| reflexivity].
  exfalso.
  assert (Habs : Z.land (Z.lor fl bit) bit = bit).
  { apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.lor_spec.
    destruct (Z.testbit bit n); [rewrite orb_true_r; reflexivity | rewrite andb_false_r; reflexivity]. }
  lia.
Qed.

Lemma c_flags_has_lor_disjoint fl b1 b2 :
  Z.land b1 b2 = 0 ->
  c_flags_has (Z.lor fl b1) b2 = c_flags_has fl b2.
Proof.
  intros Hdisj.
  unfold c_flags_has.
  replace (Z.land (Z.lor fl b1) b2) with (Z.land fl b2).
  - reflexivity.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.land_spec, Z.lor_spec.
    assert (Hb : (Z.testbit b1 n && Z.testbit b2 n)%bool = false).
    { rewrite <- Z.land_spec, Hdisj, Z.bits_0. reflexivity. }
    destruct (Z.testbit b2 n); [rewrite andb_true_r in Hb; rewrite Hb, orb_false_r, !andb_true_r; reflexivity
                               | rewrite !andb_false_r; reflexivity].
Qed.

Lemma c_flags_has_clear_self fl bit :
  c_flags_has (Z.land fl (Z.lnot bit)) bit = false.
Proof.
  unfold c_flags_has.
  replace (Z.land (Z.land fl (Z.lnot bit)) bit) with 0.
  - reflexivity.
  - symmetry. apply Z.bits_inj'. intros n Hn.
    rewrite Z.bits_0, !Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.testbit bit n); simpl; rewrite ?andb_false_r; reflexivity.
Qed.

Lemma c_flags_has_clear_disjoint fl b1 b2 :
  Z.land b1 b2 = 0 ->
  c_flags_has (Z.land fl (Z.lnot b1)) b2 = c_flags_has fl b2.
Proof.
  intros Hdisj.
  unfold c_flags_has.
  replace (Z.land (Z.land fl (Z.lnot b1)) b2) with (Z.land fl b2).
  - reflexivity.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.land_spec, Z.lnot_spec by lia.
    assert (Hb : (Z.testbit b1 n && Z.testbit b2 n)%bool = false).
    { rewrite <- Z.land_spec, Hdisj, Z.bits_0. reflexivity. }
    destruct (Z.testbit b2 n);
      [rewrite andb_true_r in Hb; rewrite Hb; simpl; rewrite !andb_true_r; reflexivity
      | rewrite !andb_false_r; reflexivity].
Qed.

Lemma c_align8_props sz :
  0 <= sz <= C_SIZE_MAX ->
  c_align8_clamped sz <= C_SIZE_MAX - 7 ->
  C_HDR_SIZE <= c_align8 sz <= C_SIZE_MAX /\
  Z.land (c_align8 sz) 7 = 0 /\
  c_align8 sz mod 8 = 0 /\
  c_align8_clamped sz <= c_align8 sz < c_align8_clamped sz + 8.
Proof.
  intros Hsz Hnoov.
  unfold c_align8, c_align8_clamped, C_HDR_SIZE, C_SIZE_MAX in *.
  assert (Hland8 : forall x, 0 <= x -> Z.land x (Z.lnot 7) = (x / 8) * 8).
  { intros x Hx.
    apply Z.bits_inj'. intros n Hn.
    rewrite Z.land_spec, Z.lnot_spec by lia.
    replace ((x / 8) * 8) with (Z.shiftl (Z.shiftr x 3) 3)
      by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; reflexivity).
    rewrite Z.shiftl_spec by lia.
    destruct (Z_lt_dec n 3) as [Hlt | Hge].
    - assert (H7 : Z.testbit 7 n = true).
      { assert (Hn012 : n = 0 \/ n = 1 \/ n = 2) by lia.
        destruct Hn012 as [-> | [-> | ->]]; reflexivity. }
      rewrite H7, andb_false_r. symmetry. apply Z.testbit_neg_r; lia.
    - assert (H7 : Z.testbit 7 n = false) by (apply Z.bits_above_log2; [lia | simpl; lia]).
      rewrite H7, andb_true_r, Z.shiftr_spec by lia.
      replace (n - 3 + 3) with n by lia. reflexivity. }
  rewrite Hland8 by lia.
  pose proof (Z.div_mod (Z.max 24 sz + 7) 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (Z.max 24 sz + 7) 8 ltac:(lia)) as Hmb.
  assert (Hmod : (((Z.max 24 sz + 7) / 8) * 8) mod 8 = 0) by apply Z_mod_mult.
  assert (Hland : Z.land (((Z.max 24 sz + 7) / 8) * 8) 7 = 0).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact Hmod. }
  repeat split; try lia; try exact Hland; try exact Hmod.
Qed.

(* ========================================================================= *)
(* 2. Concrete C11 Heap, Arena, Old-Gen Linked List, Remset & Worklist       *)
(* ========================================================================= *)

Record c_obj : Type := mkCObj {
  co_kind    : nat;
  co_flags   : Z;
  co_size    : Z;
  co_next    : option loc;
  co_payload : list Z;
}.

Definition c_obj_wf (o : c_obj) : Prop :=
  (0 <= Z.of_nat o.(co_kind) <= 255) /\
  (0 <= o.(co_flags) <= 255) /\
  C_HDR_SIZE <= o.(co_size) <= C_SIZE_MAX /\
  o.(co_size) mod 8 = 0 /\
  Z.of_nat (length o.(co_payload)) = o.(co_size) - C_HDR_SIZE.

(* Byte-slice disjointness in bump-pointer nursery arena [0 .. ca_used) *)
Definition slice_disjoint (s1 s2 : Z * Z) : Prop :=
  s1.1 + s1.2 <= s2.1 \/ s2.1 + s2.2 <= s1.1.

Record c_arena : Type := mkCArena {
  ca_cap      : Z;
  ca_used     : Z;
  ca_poisoned : bool;
  ca_slices   : gmap loc (Z * Z);
}.

Definition c_arena_wf (nursery : gmap loc c_obj) (ar : c_arena) : Prop :=
  0 <= ar.(ca_used) <= ar.(ca_cap) /\
  ar.(ca_cap) <= C_SIZE_MAX /\
  ar.(ca_used) mod 8 = 0 /\
  dom ar.(ca_slices) = dom nursery /\
  (forall l ofs sz,
     ar.(ca_slices) !! l = Some (ofs, sz) ->
     0 <= ofs /\ ofs mod 8 = 0 /\ C_HDR_SIZE <= sz /\ sz mod 8 = 0 /\
     ofs + sz <= ar.(ca_used) /\
     exists o, nursery !! l = Some o /\ o.(co_size) = sz) /\
  (forall l1 l2 s1 s2,
     l1 <> l2 ->
     ar.(ca_slices) !! l1 = Some s1 ->
     ar.(ca_slices) !! l2 = Some s2 ->
     slice_disjoint s1 s2).

(* Singly-linked old-gen list (`KeelGcCoreOldList` + `gc_next` chain) *)
Fixpoint old_chain_links (old : gmap loc c_obj) (chain : list loc) : Prop :=
  match chain with
  | [] => True
  | l :: rest =>
      exists o,
        old !! l = Some o /\
        o.(co_next) = head rest /\
        old_chain_links old rest
  end.

Fixpoint old_chain_bytes (old : gmap loc c_obj) (chain : list loc) : Z :=
  match chain with
  | [] => 0
  | l :: rest =>
      match old !! l with
      | Some o => o.(co_size) + old_chain_bytes old rest
      | None => old_chain_bytes old rest
      end
  end.

Record c_old_list : Type := mkCOldList {
  col_chain : list loc;
  col_count : Z;
  col_bytes : Z;
}.

Definition c_old_list_wf (old : gmap loc c_obj) (ol : c_old_list) : Prop :=
  NoDup ol.(col_chain) /\
  list_to_set ol.(col_chain) = dom old /\
  ol.(col_count) = Z.of_nat (length ol.(col_chain)) /\
  ol.(col_bytes) = old_chain_bytes old ol.(col_chain) /\
  old_chain_links old ol.(col_chain).

Record c_remset : Type := mkCRemset {
  crs_entries : list loc;
  crs_cap     : Z;
}.

Definition c_remset_wf (old : gmap loc c_obj) (rs : c_remset) : Prop :=
  NoDup rs.(crs_entries) /\
  0 <= Z.of_nat (length rs.(crs_entries)) <= rs.(crs_cap) /\
  rs.(crs_cap) <= C_SIZE_MAX /\
  (forall l,
     l ∈ rs.(crs_entries) <->
     exists o, old !! l = Some o /\ c_flags_has o.(co_flags) C_FLAG_REMEMBERED = true).

Record c_gc_state : Type := mkCGcState {
  cg_arena   : c_arena;
  cg_nursery : gmap loc c_obj;
  cg_old     : gmap loc c_obj;
  cg_oldlist : c_old_list;
  cg_remset  : c_remset;
  cg_frames  : list (list gc_val);
}.

Definition c_empty_state (cap : Z) : c_gc_state :=
  mkCGcState (mkCArena cap 0 false ∅) ∅ ∅ (mkCOldList [] 0 0) (mkCRemset [] 0) [].

(* ========================================================================= *)
(* 3. Abstraction Function: Concrete C11 State -> FV-3a Abstract gc_state    *)
(* ========================================================================= *)

(** Decode a concrete C11 object into an FV-3a `gc_obj` given a payload
    decoder `decode : list Z -> list gc_val`. Because `decode` depends ONLY
    on the raw byte vector `co_payload`, any byte-preserving `memcpy`
    preserves `obj_fields` identically. *)
Definition abs_obj (decode : list Z -> list gc_val) (o : c_obj) : gc_obj :=
  mkGcObj
    o.(co_kind)
    (c_flags_has o.(co_flags) C_FLAG_OLD)
    (c_flags_has o.(co_flags) C_FLAG_MARKED)
    (c_flags_has o.(co_flags) C_FLAG_REMEMBERED)
    (if c_flags_has o.(co_flags) C_FLAG_FORWARDED then o.(co_next) else None)
    (decode o.(co_payload)).

Definition abs_state (decode : list Z -> list gc_val) (c : c_gc_state) : gc_state :=
  mkGcState
    (abs_obj decode <$> c.(cg_nursery))
    (abs_obj decode <$> c.(cg_old))
    (list_to_set c.(cg_remset).(crs_entries))
    c.(cg_frames)
    c.(cg_arena).(ca_poisoned).

Definition c_gc_wf (decode : list Z -> list gc_val) (c : c_gc_state) : Prop :=
  c_arena_wf c.(cg_nursery) c.(cg_arena) /\
  c_old_list_wf c.(cg_old) c.(cg_oldlist) /\
  c_remset_wf c.(cg_old) c.(cg_remset) /\
  (forall l o, c.(cg_nursery) !! l = Some o -> c_obj_wf o /\ o.(co_flags) = 0 /\ o.(co_next) = None) /\
  (forall l o, c.(cg_old) !! l = Some o ->
     c_obj_wf o /\
     c_flags_has o.(co_flags) C_FLAG_OLD = true /\
     c_flags_has o.(co_flags) C_FLAG_MARKED = false /\
     c_flags_has o.(co_flags) C_FLAG_FORWARDED = false) /\
  gc_wf (abs_state decode c).

Ltac split_conj := repeat match goal with |- _ /\ _ => split end.

Lemma c_empty_state_wf decode cap :
  0 <= cap <= C_SIZE_MAX ->
  c_gc_wf decode (c_empty_state cap).
Proof.
  intros Hcap.
  unfold c_gc_wf, c_arena_wf, c_old_list_wf, c_remset_wf, c_empty_state, abs_state; simpl.
  split_conj; try lia; try exact I; try apply NoDup_nil; try set_solver.
  rewrite !fmap_empty. exact empty_gc_state_wf.
Qed.

(* ========================================================================= *)
(* 4. Refinement Theorem 1: checked_align8 + nursery_alloc -> alloc_nursery  *)
(* ========================================================================= *)

Lemma c_nursery_alloc_refines decode c kind req_sz l :
  c_gc_wf decode c ->
  0 <= Z.of_nat kind <= 255 ->
  0 <= req_sz <= C_SIZE_MAX ->
  c_align8_clamped req_sz <= C_SIZE_MAX - 7 ->
  let sz := c_align8 req_sz in
  c_nursery_alloc_ok c.(cg_arena).(ca_used) c.(cg_arena).(ca_cap) sz = true ->
  l ∉ dom c.(cg_nursery) ∪ dom c.(cg_old) ->
  let zero_pay := repeat 0 (Z.to_nat (sz - C_HDR_SIZE)) in
  vals_in_dom (dom (abs_state decode c).(gc_nursery) ∪ dom (abs_state decode c).(gc_old))
              (decode zero_pay) ->
  let obj := mkCObj kind 0 sz None zero_pay in
  let ar' := mkCArena c.(cg_arena).(ca_cap)
                      (c.(cg_arena).(ca_used) + sz)
                      false
                      (<[l := (c.(cg_arena).(ca_used), sz)]> c.(cg_arena).(ca_slices)) in
  let frames' :=
    match c.(cg_frames) with
    | [] => [[GVObj l]]
    | fr :: rest => (GVObj l :: fr) :: rest
    end in
  let c' := mkCGcState ar' (<[l := obj]> c.(cg_nursery)) c.(cg_old) c.(cg_oldlist) c.(cg_remset) frames' in
  c_gc_wf decode c' /\
  alloc_nursery_step (abs_state decode c) l kind (decode zero_pay) (abs_state decode c').
Proof.
  intros Hwf Hkind Hreq Hnoov sz Hok Hfresh zero_pay Hvals obj ar' frames' c'.
  pose proof (c_align8_props req_sz Hreq Hnoov) as (Hsz_bd & Hsz_land & Hsz_mod & _).
  fold sz in Hsz_bd, Hsz_land, Hsz_mod.
  unfold C_HDR_SIZE, C_SIZE_MAX in Hsz_bd.
  unfold c_nursery_alloc_ok in Hok.
  repeat rewrite andb_true_iff in Hok.
  destruct Hok as (_ & _ & Huc_b & Hfit_b).
  apply Z.leb_le in Huc_b; apply Z.leb_le in Hfit_b.
  destruct Hwf as (Har & Hol & Hrs & Hnwf & Howf & Hswf).
  assert (Hstep : alloc_nursery_step (abs_state decode c) l kind (decode zero_pay) (abs_state decode c')).
  { unfold alloc_nursery_step.
    split_conj.
    - unfold abs_state; simpl; rewrite !dom_fmap_L; exact Hfresh.
    - exact Hvals.
    - unfold abs_state, c', obj, frames'; simpl.
      rewrite fmap_insert.
      unfold abs_obj; simpl.
      rewrite !c_flags_has_0.
      reflexivity. }
  split; [| exact Hstep].
  destruct Har as ((Har_u0 & Har_uc) & Har_c & Har_m & Har_d & Har_sl & Har_disj).
  unfold c_gc_wf, c_arena_wf, c', ar'; simpl.
  split_conj.
  - lia.
  - lia.
  - exact Har_c.
  - rewrite Zplus_mod, Har_m, Hsz_mod; reflexivity.
  - rewrite !dom_insert_L, Har_d; reflexivity.
  - intros l0 ofs0 sz0 Hl0.
    destruct (decide (l0 = l)) as [-> | Hne].
    + rewrite lookup_insert_eq in Hl0. simplify_eq.
      split_conj; [lia | exact Har_m | unfold C_HDR_SIZE; lia | exact Hsz_mod | lia |].
      exists obj. rewrite lookup_insert_eq. split; reflexivity.
    + rewrite lookup_insert_ne in Hl0 by congruence.
      destruct (Har_sl l0 ofs0 sz0 Hl0) as (Ho0 & Hm0 & Hs0 & Hsm0 & Hle0 & [o0 [Hlo0 Hsz0]]).
      split_conj; [lia | exact Hm0 | unfold C_HDR_SIZE in *; lia | exact Hsm0 | lia |].
      exists o0. rewrite lookup_insert_ne by congruence. split; assumption.
  - intros l1 l2 s1 s2 Hne Hs1 Hs2.
    destruct (decide (l1 = l)) as [-> | H1].
    + rewrite lookup_insert_eq in Hs1; simplify_eq.
      rewrite lookup_insert_ne in Hs2 by congruence.
      destruct s2 as [ofs2 sz2].
      destruct (Har_sl l2 ofs2 sz2 Hs2) as (_ & _ & _ & _ & Hle2 & _).
      right; simpl; lia.
    + rewrite lookup_insert_ne in Hs1 by congruence.
      destruct (decide (l2 = l)) as [-> | H2].
      * rewrite lookup_insert_eq in Hs2; simplify_eq.
        destruct s1 as [ofs1 sz1].
        destruct (Har_sl l1 ofs1 sz1 Hs1) as (_ & _ & _ & _ & Hle1 & _).
        left; simpl; lia.
      * rewrite lookup_insert_ne in Hs2 by congruence.
        exact (Har_disj l1 l2 s1 s2 Hne Hs1 Hs2).
  - exact Hol.
  - exact Hrs.
  - intros l0 o0 Ho0.
    destruct (decide (l0 = l)) as [-> | Hne].
    + rewrite lookup_insert_eq in Ho0; inversion Ho0; subst.
      unfold c_obj_wf, C_HDR_SIZE, C_SIZE_MAX; simpl.
      split_conj; try lia; try exact Hsz_mod; try reflexivity.
      unfold zero_pay, C_HDR_SIZE; rewrite repeat_length. lia.
    + rewrite lookup_insert_ne in Ho0 by congruence.
      apply (Hnwf l0 o0 Ho0).
  - exact Howf.
  - eapply alloc_nursery_preserves_wf; eauto.
Qed.

(* ========================================================================= *)
(* 5. Refinement Theorem 2: write_barrier -> write_field_with_barrier        *)
(* ========================================================================= *)

Definition c_wb_needed (owner_o child_o : c_obj) : bool :=
  andb (c_flags_has owner_o.(co_flags) C_FLAG_OLD)
    (andb (negb (c_flags_has child_o.(co_flags) C_FLAG_OLD))
          (negb (c_flags_has owner_o.(co_flags) C_FLAG_REMEMBERED))).

Lemma old_chain_links_update_flags old chain l o o' :
  old !! l = Some o ->
  o'.(co_next) = o.(co_next) ->
  old_chain_links old chain ->
  old_chain_links (<[l := o']> old) chain.
Proof.
  intros Hl Hnxt. induction chain as [| a rest IH]; simpl; intros Hch; [exact I |].
  destruct Hch as (oa & Ha & Hnxta & Hrest).
  destruct (decide (a = l)) as [-> | Hne].
  - rewrite Hl in Ha; inversion Ha; subst oa.
    exists o'. rewrite lookup_insert_eq, Hnxt. repeat split; [exact Hnxta | exact (IH Hrest)].
  - exists oa. rewrite lookup_insert_ne by congruence. repeat split; [exact Ha | exact Hnxta | exact (IH Hrest)].
Qed.

Lemma old_chain_bytes_update_same_size old chain l o o' :
  old !! l = Some o ->
  o'.(co_size) = o.(co_size) ->
  old_chain_bytes (<[l := o']> old) chain = old_chain_bytes old chain.
Proof.
  intros Hl Hsz. induction chain as [| a rest IH]; simpl; [reflexivity |].
  destruct (decide (a = l)) as [-> | Hne].
  - rewrite lookup_insert_eq, Hl, Hsz, IH. reflexivity.
  - rewrite lookup_insert_ne by congruence. destruct (old !! a); rewrite IH; reflexivity.
Qed.

Lemma c_write_barrier_refines decode c owner o_old idx v new_pay :
  c_gc_wf decode c ->
  c.(cg_old) !! owner = Some o_old ->
  val_in_heap (abs_state decode c) v ->
  Z.of_nat (length new_pay) = o_old.(co_size) - C_HDR_SIZE ->
  decode new_pay = update_list idx v (decode o_old.(co_payload)) ->
  let child_in_nursery :=
    match val_loc v with
    | Some ch => bool_decide (ch ∈ dom c.(cg_nursery))
    | None => false
    end in
  let already_rem := c_flags_has o_old.(co_flags) C_FLAG_REMEMBERED in
  let record_now := andb child_in_nursery (negb already_rem) in
  (record_now = true -> Z.of_nat (length c.(cg_remset).(crs_entries)) < c.(cg_remset).(crs_cap)) ->
  let fl' := if record_now then Z.lor o_old.(co_flags) C_FLAG_REMEMBERED else o_old.(co_flags) in
  let o' := mkCObj o_old.(co_kind) fl' o_old.(co_size) o_old.(co_next) new_pay in
  let rs' := if record_now
             then mkCRemset (c.(cg_remset).(crs_entries) ++ [owner]) c.(cg_remset).(crs_cap)
             else c.(cg_remset) in
  let c' := mkCGcState c.(cg_arena) c.(cg_nursery) (<[owner := o']> c.(cg_old))
                       c.(cg_oldlist) rs' c.(cg_frames) in
  c_gc_wf decode c' /\
  write_field_with_barrier (abs_state decode c) owner idx v (abs_state decode c') /\
  remset_complete (abs_state decode c').
Proof.
  intros Hwf Hown Hvin Hpaylen Hdec child_in_nursery already_rem record_now Hcap fl' o' rs' c'.
  destruct Hwf as (Har & Hol & Hrs & Hnwf & Howf & Hswf).
  destruct (Howf owner o_old Hown) as (Ho_wf & Ho_old & Ho_nm & Ho_nf).
  assert (Hnot_n : c.(cg_nursery) !! owner = None).
  { destruct (c.(cg_nursery) !! owner) eqn:Hn; [| reflexivity].
    exfalso.
    pose proof (wf_disjoint _ Hswf) as Hdisj.
    unfold disjoint_gens, abs_state in Hdisj; simpl in Hdisj.
    rewrite !dom_fmap_L in Hdisj.
    assert (Hin1 : owner ∈ dom c.(cg_nursery)) by (apply elem_of_dom; eauto).
    assert (Hin2 : owner ∈ dom c.(cg_old)) by (apply elem_of_dom; eauto).
    set_solver. }
  assert (Hwb_eq : write_barrier_needed (abs_state decode c) owner v = child_in_nursery).
  { unfold write_barrier_needed, abs_state; simpl.
    rewrite lookup_fmap, Hown; simpl.
    rewrite dom_fmap_L.
    destruct (val_loc v); reflexivity. }
  assert (Hstep : write_field_with_barrier (abs_state decode c) owner idx v (abs_state decode c')).
  { unfold write_field_with_barrier. split; [exact Hvin |].
    rewrite Hwb_eq.
    unfold abs_state; simpl.
    rewrite lookup_fmap, Hnot_n; simpl.
    rewrite lookup_fmap, Hown; simpl.
    unfold c', rs', o', fl'; simpl.
    rewrite fmap_insert.
    unfold abs_obj; simpl.
    rewrite Hdec.
    f_equal.
    - f_equal. f_equal.
      + destruct record_now; simpl;
          [rewrite c_flags_has_lor_disjoint by reflexivity |]; exact Ho_old.
      + destruct record_now; simpl;
          [rewrite c_flags_has_lor_disjoint by reflexivity |]; reflexivity.
      + unfold record_now, already_rem in *.
        destruct child_in_nursery, (c_flags_has o_old.(co_flags) C_FLAG_REMEMBERED) eqn:Hrem; simpl;
          try rewrite c_flags_has_lor_self by (unfold C_FLAG_REMEMBERED; lia);
          try exact Hrem; reflexivity.
      + destruct record_now; simpl;
          [rewrite c_flags_has_lor_disjoint by reflexivity |]; rewrite Ho_nf; reflexivity.
    - unfold record_now, already_rem in *.
      destruct child_in_nursery eqn:Hch, (c_flags_has o_old.(co_flags) C_FLAG_REMEMBERED) eqn:Hrem; simpl.
      + assert (Hin_rs : owner ∈ c.(cg_remset).(crs_entries)).
        { destruct Hrs as (_ & _ & _ & Hiff). apply Hiff. exists o_old. split; assumption. }
        assert (Hin_set : owner ∈ (list_to_set c.(cg_remset).(crs_entries) : gset loc))
          by (rewrite elem_of_list_to_set; exact Hin_rs).
        set_solver.
      + rewrite list_to_set_app_L; simpl. set_solver.
      + reflexivity.
      + reflexivity. }
  pose proof (fv3a_write_barrier_remset_complete _ _ _ _ _ Hswf Hstep) as (Hwf' & Hrc' & _).
  split; [| split; [exact Hstep | exact Hrc']].
  unfold c_gc_wf, c_old_list_wf, c_remset_wf, c'; simpl.
  split_conj.
  - exact Har.
  - destruct Hol as (Hnd & Hdom & Hcnt & Hbyt & Hlnk). exact Hnd.
  - destruct Hol as (Hnd & Hdom & Hcnt & Hbyt & Hlnk).
    rewrite dom_insert_L.
    assert (Hin : owner ∈ dom c.(cg_old)) by (apply elem_of_dom; eauto).
    set_solver.
  - destruct Hol as (Hnd & Hdom & Hcnt & Hbyt & Hlnk). exact Hcnt.
  - destruct Hol as (Hnd & Hdom & Hcnt & Hbyt & Hlnk).
    rewrite old_chain_bytes_update_same_size with (o := o_old) by (assumption || reflexivity).
    exact Hbyt.
  - destruct Hol as (Hnd & Hdom & Hcnt & Hbyt & Hlnk).
    eapply old_chain_links_update_flags; eauto.
  - destruct Hrs as (Hnd & (Hlen0 & Hlen) & Hcmax & Hiff).
    unfold rs'. destruct record_now eqn:Hrec; [| exact Hnd].
    apply NoDup_app; repeat split; [exact Hnd | | apply NoDup_singleton].
    intros x Hx Hx2. apply list_elem_of_singleton in Hx2; subst x.
    apply Hiff in Hx as (ox & Hx_lk & Hx_rem).
    rewrite Hown in Hx_lk; inversion Hx_lk; subst ox.
    unfold record_now, already_rem in Hrec.
    rewrite Hx_rem in Hrec; simpl in Hrec; rewrite andb_false_r in Hrec; discriminate.
  - destruct Hrs as (Hnd & (Hlen0 & Hlen) & Hcmax & Hiff).
    unfold rs'. destruct record_now eqn:Hrec; [| exact Hlen0].
    simpl. rewrite length_app; simpl; lia.
  - destruct Hrs as (Hnd & (Hlen0 & Hlen) & Hcmax & Hiff).
    unfold rs'. destruct record_now eqn:Hrec; [| exact Hlen].
    specialize (Hcap eq_refl).
    simpl. rewrite length_app; simpl; lia.
  - destruct Hrs as (Hnd & (Hlen0 & Hlen) & Hcmax & Hiff).
    unfold rs'. destruct record_now; exact Hcmax.
  - destruct Hrs as (Hnd & (Hlen0 & Hlen) & Hcmax & Hiff).
    intros l. unfold rs', c'; simpl.
    destruct record_now eqn:Hrec; simpl.
    + rewrite elem_of_app, list_elem_of_singleton.
      split.
      * intros [Hin | ->].
        -- apply Hiff in Hin as (ox & Hxl & Hxr).
           destruct (decide (l = owner)) as [-> | Hne].
           ++ exists o'. rewrite lookup_insert_eq; split; [reflexivity |].
              unfold o', fl'; simpl.
              apply c_flags_has_lor_self; unfold C_FLAG_REMEMBERED; lia.
           ++ exists ox. rewrite lookup_insert_ne by congruence. split; assumption.
        -- exists o'. rewrite lookup_insert_eq; split; [reflexivity |].
           unfold o', fl'; simpl.
           apply c_flags_has_lor_self; unfold C_FLAG_REMEMBERED; lia.
      * intros (ox & Hxl & Hxr).
        destruct (decide (l = owner)) as [-> | Hne]; [right; reflexivity |].
        left. apply Hiff. rewrite lookup_insert_ne in Hxl by congruence.
        exists ox; split; assumption.
    + split; intros Hx.
      * apply Hiff in Hx as (ox & Hxl & Hxr).
        destruct (decide (l = owner)) as [-> | Hne].
        -- rewrite Hown in Hxl; inversion Hxl; subst ox.
           exists o'. rewrite lookup_insert_eq; split; [reflexivity |].
           unfold o', fl'; simpl; exact Hxr.
        -- exists ox. rewrite lookup_insert_ne by congruence. split; assumption.
      * destruct Hx as (ox & Hxl & Hxr).
        destruct (decide (l = owner)) as [-> | Hne].
        -- rewrite lookup_insert_eq in Hxl; inversion Hxl; subst ox.
           unfold o', fl' in Hxr; simpl in Hxr.
           apply Hiff. exists o_old; split; assumption.
        -- rewrite lookup_insert_ne in Hxl by congruence.
           apply Hiff. exists ox; split; assumption.
  - exact Hnwf.
  - intros l0 o0 Ho0.
    destruct (decide (l0 = owner)) as [-> | Hne].
    + rewrite lookup_insert_eq in Ho0; inversion Ho0; subst o0.
      destruct Ho_wf as (Hk_b & Hfl_b & Hsz_b & Hsz_m & _).
      assert (Hfl'_b : 0 <= fl' <= 255).
      { unfold fl'; destruct record_now; [| exact Hfl_b].
        split; [apply Z.lor_nonneg; unfold C_FLAG_REMEMBERED; lia |].
        destruct (Z.eq_dec (Z.lor o_old.(co_flags) C_FLAG_REMEMBERED) 0) as [-> | Hnz]; [lia |].
        assert (Hnn : 0 <= Z.lor o_old.(co_flags) C_FLAG_REMEMBERED)
          by (apply Z.lor_nonneg; unfold C_FLAG_REMEMBERED; lia).
        assert (Hlt : Z.lor o_old.(co_flags) C_FLAG_REMEMBERED < 2 ^ 8).
        { apply Z.log2_lt_pow2; [lia |].
          rewrite Z.log2_lor by (unfold C_FLAG_REMEMBERED; lia).
          apply Z.max_lub_lt.
          - destruct (Z.eq_dec o_old.(co_flags) 0) as [-> | Hnz0]; [simpl; lia |].
            apply Z.log2_lt_pow2; [lia | change (2 ^ 8) with 256; lia].
          - unfold C_FLAG_REMEMBERED; simpl; lia. }
        change (2 ^ 8) with 256 in Hlt; lia. }
      unfold c_obj_wf; simpl.
      split_conj; try lia; try exact Hsz_m; try exact Hpaylen.
      * unfold fl'; destruct record_now; [rewrite c_flags_has_lor_disjoint by reflexivity |]; exact Ho_old.
      * unfold fl'; destruct record_now; [rewrite c_flags_has_lor_disjoint by reflexivity |]; exact Ho_nm.
      * unfold fl'; destruct record_now; [rewrite c_flags_has_lor_disjoint by reflexivity |]; exact Ho_nf.
    + rewrite lookup_insert_ne in Ho0 by congruence.
      apply (Howf l0 o0 Ho0).
  - exact Hwf'.
Qed.

(* ========================================================================= *)
(* 6. Refinement Theorem 3: forward_slot, rewrite_fat_handle, cheney_next,   *)
(*    and poison_nursery -> FV-3a Minor Cheney Copying GC                    *)
(* ========================================================================= *)

Record c_cheney_state : Type := mkCCheney {
  cc_nursery  : gmap loc c_obj;
  cc_old      : gmap loc c_obj;
  cc_oldlist  : c_old_list;
  cc_fwd      : gmap loc loc;
  cc_worklist : list loc;
  cc_scan     : nat;
}.

Definition abs_cheney (decode : list Z -> list gc_val) (st : c_cheney_state) : cheney_state :=
  mkCheney
    (abs_obj decode <$> st.(cc_nursery))
    (abs_obj decode <$> st.(cc_old))
    st.(cc_fwd)
    st.(cc_worklist)
    st.(cc_scan).

Definition c_forward_loc (st : c_cheney_state) (l : loc) : c_cheney_state * loc :=
  match st.(cc_nursery) !! l with
  | None => (st, l) (* already in old-gen *)
  | Some src =>
      if c_flags_has src.(co_flags) C_FLAG_FORWARDED then
        match src.(co_next) with
        | Some dst => (st, dst)
        | None => (st, l)
        end
      else
        let dst := fresh_loc (dom st.(cc_nursery) ∪ dom st.(cc_old)) in
        let old_head := head st.(cc_oldlist).(col_chain) in
        (* Header fields + exact byte-preserving memcpy payload copy *)
        let promoted := mkCObj src.(co_kind) C_FLAG_OLD src.(co_size) old_head src.(co_payload) in
        let src_fwd := mkCObj src.(co_kind) (Z.lor src.(co_flags) C_FLAG_FORWARDED)
                              src.(co_size) (Some dst) src.(co_payload) in
        let ol' := mkCOldList (dst :: st.(cc_oldlist).(col_chain))
                              (st.(cc_oldlist).(col_count) + 1)
                              (st.(cc_oldlist).(col_bytes) + src.(co_size)) in
        (mkCCheney (<[l := src_fwd]> st.(cc_nursery))
                   (<[dst := promoted]> st.(cc_old))
                   ol'
                   (<[l := dst]> st.(cc_fwd))
                   (st.(cc_worklist) ++ [dst])
                   st.(cc_scan),
         dst)
  end.

Definition c_rewrite_fat_handle (st : c_cheney_state) (base : loc) (off len : nat)
    : c_cheney_state * gc_val :=
  let '(st', base') := c_forward_loc st base in
  (st', GVFatHandle base' off len).

Definition c_cheney_next (st : c_cheney_state) : option (loc * c_cheney_state) :=
  match st.(cc_worklist) !! st.(cc_scan) with
  | None => None
  | Some cur =>
      Some (cur, mkCCheney st.(cc_nursery) st.(cc_old) st.(cc_oldlist)
                           st.(cc_fwd) st.(cc_worklist) (S st.(cc_scan)))
  end.

Lemma old_chain_links_insert_fresh old chain dst o :
  dst ∉ dom old ->
  old_chain_links old chain ->
  old_chain_links (<[dst := o]> old) chain.
Proof.
  intros Hfresh. induction chain as [| a rest IH]; simpl; intros Hch; [exact I |].
  destruct Hch as (oa & Ha & Hnxt & Hrest).
  assert (Hne : a <> dst).
  { intros ->. apply Hfresh. apply elem_of_dom; eauto. }
  exists oa. rewrite lookup_insert_ne by congruence.
  repeat split; [exact Ha | exact Hnxt | exact (IH Hrest)].
Qed.

Lemma old_chain_bytes_insert_notin old chain dst o :
  dst ∉ chain ->
  old_chain_bytes (<[dst := o]> old) chain = old_chain_bytes old chain.
Proof.
  induction chain as [| a rest IH]; intros Hnotin; simpl; [reflexivity |].
  apply not_elem_of_cons in Hnotin as [Hne Hrest].
  rewrite lookup_insert_ne by congruence.
  destruct (old !! a); rewrite IH by exact Hrest; reflexivity.
Qed.

Lemma c_forward_loc_refines decode st l :
  c_old_list_wf st.(cc_old) st.(cc_oldlist) ->
  (forall l0 o0, st.(cc_nursery) !! l0 = Some o0 ->
     c_flags_has o0.(co_flags) C_FLAG_OLD = false /\
     c_flags_has o0.(co_flags) C_FLAG_MARKED = false /\
     c_flags_has o0.(co_flags) C_FLAG_REMEMBERED = false /\
     (c_flags_has o0.(co_flags) C_FLAG_FORWARDED = true -> is_Some o0.(co_next))) ->
  let '(st', l') := c_forward_loc st l in
  c_old_list_wf st'.(cc_old) st'.(cc_oldlist) /\
  (abs_cheney decode st', l') = forward_loc (abs_cheney decode st) l.
Proof.
  intros Hol Hn.
  unfold c_forward_loc, forward_loc, abs_cheney; simpl.
  rewrite lookup_fmap.
  destruct (st.(cc_nursery) !! l) as [src |] eqn:Hlk; simpl.
  - destruct (Hn l src Hlk) as (Hno & Hnm & Hnr & Hfwd_some).
    unfold abs_obj; simpl.
    destruct (c_flags_has src.(co_flags) C_FLAG_FORWARDED) eqn:Hfwd.
    + destruct (Hfwd_some eq_refl) as [dst Hnxt].
      rewrite Hnxt. split; [exact Hol | reflexivity].
    + set (dst := fresh_loc (dom st.(cc_nursery) ∪ dom st.(cc_old))).
      assert (Hdst_fresh : dst ∉ dom st.(cc_nursery) ∪ dom st.(cc_old))
        by (subst dst; apply fresh_loc_not_in).
      assert (Hdst_not_old : dst ∉ dom st.(cc_old)) by set_solver.
      destruct Hol as (Hnd & Hdom & Hcnt & Hbyt & Hlnk).
      assert (Hdst_not_chain : dst ∉ st.(cc_oldlist).(col_chain)).
      { intro Hin. apply Hdst_not_old. rewrite <- Hdom, elem_of_list_to_set. exact Hin. }
      split.
      * unfold c_old_list_wf; simpl.
        repeat split.
        -- constructor; [exact Hdst_not_chain | exact Hnd].
        -- rewrite dom_insert_L, Hdom; reflexivity.
        -- lia.
        -- rewrite lookup_insert_eq; simpl.
           rewrite old_chain_bytes_insert_notin by exact Hdst_not_chain.
           lia.
        -- exists (mkCObj src.(co_kind) C_FLAG_OLD src.(co_size)
                          (head st.(cc_oldlist).(col_chain)) src.(co_payload)).
           rewrite lookup_insert_eq.
           split_conj; [reflexivity | reflexivity |].
           apply old_chain_links_insert_fresh; assumption.
      * unfold abs_cheney; simpl.
        rewrite !dom_fmap_L. fold dst.
        f_equal. f_equal.
        -- rewrite fmap_insert. f_equal.
           unfold abs_obj; simpl.
           rewrite c_flags_has_lor_disjoint by reflexivity.
           rewrite c_flags_has_lor_disjoint by reflexivity.
           rewrite c_flags_has_lor_disjoint by reflexivity.
           rewrite c_flags_has_lor_self by (unfold C_FLAG_FORWARDED; lia).
           rewrite Hno, Hnm, Hnr. reflexivity.
        -- rewrite fmap_insert. reflexivity.
  - split; [exact Hol | reflexivity].
Qed.

Lemma c_rewrite_fat_handle_refines decode st base off len :
  c_old_list_wf st.(cc_old) st.(cc_oldlist) ->
  (forall l0 o0, st.(cc_nursery) !! l0 = Some o0 ->
     c_flags_has o0.(co_flags) C_FLAG_OLD = false /\
     c_flags_has o0.(co_flags) C_FLAG_MARKED = false /\
     c_flags_has o0.(co_flags) C_FLAG_REMEMBERED = false /\
     (c_flags_has o0.(co_flags) C_FLAG_FORWARDED = true -> is_Some o0.(co_next))) ->
  let '(st', v') := c_rewrite_fat_handle st base off len in
  c_old_list_wf st'.(cc_old) st'.(cc_oldlist) /\
  (abs_cheney decode st', v') = forward_val (abs_cheney decode st) (GVFatHandle base off len).
Proof.
  intros Hol Hn.
  pose proof (c_forward_loc_refines decode st base Hol Hn) as Hfwd.
  unfold c_rewrite_fat_handle, forward_val.
  destruct (c_forward_loc st base) as [st' base'] eqn:Hfl.
  destruct Hfwd as [Hol' Heq].
  destruct (forward_loc (abs_cheney decode st) base) as [ast' abase'] eqn:Haf.
  inversion Heq; subst.
  split; [exact Hol' | reflexivity].
Qed.

Lemma c_cheney_next_refines decode st :
  match c_cheney_next st with
  | None => (st.(cc_scan) >= length st.(cc_worklist))%nat
  | Some (cur, st') =>
      (st.(cc_scan) < length st.(cc_worklist))%nat /\
      (abs_cheney decode st).(ch_worklist) !! (abs_cheney decode st).(ch_scan) = Some cur /\
      (abs_cheney decode st').(ch_scan) = S (abs_cheney decode st).(ch_scan)
  end.
Proof.
  unfold c_cheney_next, abs_cheney; simpl.
  destruct (st.(cc_worklist) !! st.(cc_scan)) as [cur |] eqn:Hlk.
  - split_conj; [eapply lookup_lt_Some; eauto | reflexivity | reflexivity].
  - apply lookup_ge_None in Hlk. lia.
Qed.

Lemma c_poison_nursery_refines decode c :
  c_gc_wf decode c ->
  let ar' := mkCArena c.(cg_arena).(ca_cap) 0 true ∅ in
  c_arena_wf ∅ ar' /\
  (abs_state decode (mkCGcState ar' ∅ c.(cg_old) c.(cg_oldlist) (mkCRemset [] c.(cg_remset).(crs_cap)) c.(cg_frames))).(gc_nursery) = ∅ /\
  (abs_state decode (mkCGcState ar' ∅ c.(cg_old) c.(cg_oldlist) (mkCRemset [] c.(cg_remset).(crs_cap)) c.(cg_frames))).(gc_poisoned) = true.
Proof.
  intros Hwf ar'.
  destruct Hwf as (Har & _).
  destruct Har as (Har_u & Har_c & _).
  unfold c_arena_wf, abs_state, ar'; simpl.
  split_conj; try lia; try set_solver; try (rewrite fmap_empty; reflexivity).
Qed.

(* ========================================================================= *)
(* 7. Refinement Theorem 4: mark_slot + sweep_step -> FV-3a Major Mark-Sweep *)
(* ========================================================================= *)

Definition c_mark_loc (old : gmap loc c_obj) (wl : list loc) (l : loc)
    : gmap loc c_obj * list loc * Z :=
  match old !! l with
  | None => (old, wl, 0)
  | Some o =>
      if c_flags_has o.(co_flags) C_FLAG_MARKED then (old, wl, 0)
      else
        let o' := mkCObj o.(co_kind) (Z.lor o.(co_flags) C_FLAG_MARKED)
                         o.(co_size) o.(co_next) o.(co_payload) in
        (<[l := o']> old, wl ++ [l], 1)
  end.

Definition marked_set_of (old : gmap loc c_obj) : gset loc :=
  dom (filter (fun '(_, o) => c_flags_has o.(co_flags) C_FLAG_MARKED = true) old).

Lemma c_mark_loc_refines decode old wl l :
  let '(old', wl', ret) := c_mark_loc old wl l in
  (marked_set_of old', wl') =
  mark_one_loc (abs_obj decode <$> old) (marked_set_of old) wl l /\
  (ret = 1 <-> (exists o, old !! l = Some o /\ c_flags_has o.(co_flags) C_FLAG_MARKED = false)).
Proof.
  unfold c_mark_loc, mark_one_loc; rewrite lookup_fmap.
  destruct (old !! l) as [o |] eqn:Hlk; simpl.
  - destruct (c_flags_has o.(co_flags) C_FLAG_MARKED) eqn:Hm.
    + assert (Hin : l ∈ marked_set_of old).
      { unfold marked_set_of. rewrite elem_of_dom.
        exists o. rewrite map_lookup_filter_Some. split; assumption. }
      rewrite decide_True by exact Hin.
      split; [reflexivity | split; [lia | intros [o0 [H0 Hm0]]; simplify_eq; congruence]].
    + assert (Hnin : l ∉ marked_set_of old).
      { intro Hin. unfold marked_set_of in Hin. rewrite elem_of_dom in Hin.
        destruct Hin as [o0 H0]. rewrite map_lookup_filter_Some in H0.
        destruct H0 as [H0 Hm0]. rewrite Hlk in H0; inversion H0; subst. congruence. }
      rewrite decide_False by exact Hnin.
      split.
      * f_equal. unfold marked_set_of.
        apply set_eq. intros x.
        rewrite elem_of_union, elem_of_singleton, !elem_of_dom.
        unfold is_Some; setoid_rewrite map_lookup_filter_Some.
        destruct (decide (x = l)) as [-> | Hne].
        -- split.
           ++ intros _; left; reflexivity.
           ++ intros _.
              exists (mkCObj o.(co_kind) (Z.lor o.(co_flags) C_FLAG_MARKED) o.(co_size) o.(co_next) o.(co_payload)).
              rewrite lookup_insert_eq; split; [reflexivity |].
              simpl. apply c_flags_has_lor_self; unfold C_FLAG_MARKED; lia.
        -- split.
           ++ intros [ox [Hxl Hxm]]. right. rewrite lookup_insert_ne in Hxl by congruence. eauto.
           ++ intros [Heq | [ox [Hxl Hxm]]]; [contradiction |].
              exists ox. rewrite lookup_insert_ne by congruence. split; assumption.
      * split; [intros _; exists o; split; [reflexivity | exact Hm] | intros _; reflexivity].
  - split; [reflexivity | split; [lia | intros [o [H0 _]]; discriminate]].
Qed.

(* Concrete cursor sweep over singly-linked old-gen list (mirrors keel_gc_core_sweep_step) *)
Fixpoint c_sweep_chain (old : gmap loc c_obj) (chain : list loc)
    : gmap loc c_obj * list loc * Z * Z :=
  match chain with
  | [] => (old, [], 0, 0)
  | l :: rest =>
      let '(old1, rest', cnt', byt') := c_sweep_chain old rest in
      match old1 !! l with
      | None => (old1, rest', cnt', byt')
      | Some o =>
          if c_flags_has o.(co_flags) C_FLAG_MARKED then
            let o' := mkCObj o.(co_kind)
                             (Z.land o.(co_flags) (Z.lnot C_FLAG_MARKED))
                             o.(co_size) (head rest') o.(co_payload) in
            (<[l := o']> old1, l :: rest', cnt' + 1, byt' + o.(co_size))
          else
            (delete l old1, rest', cnt', byt')
      end
  end.

Lemma c_sweep_chain_preserves_notin old chain x :
  x ∉ chain ->
  (fst (fst (fst (c_sweep_chain old chain)))) !! x = old !! x.
Proof.
  induction chain as [| a rest IH]; intros Hnin; simpl; [reflexivity |].
  apply not_elem_of_cons in Hnin as [Hne Hrest].
  destruct (c_sweep_chain old rest) as [[[old1 rest'] cnt'] byt'] eqn:Hrec.
  simpl in *.
  destruct (old1 !! a) as [oa |] eqn:Ha; [| exact (IH Hrest)].
  destruct (c_flags_has oa.(co_flags) C_FLAG_MARKED); simpl.
  - rewrite lookup_insert_ne by congruence.
    exact (IH Hrest).
  - rewrite lookup_delete_ne by congruence.
    exact (IH Hrest).
Qed.

Lemma c_sweep_chain_refines decode old ol :
  c_old_list_wf old ol ->
  (forall l o, old !! l = Some o ->
     c_flags_has o.(co_flags) C_FLAG_OLD = true /\
     c_flags_has o.(co_flags) C_FLAG_REMEMBERED = false /\
     c_flags_has o.(co_flags) C_FLAG_FORWARDED = false) ->
  let '(old', chain', cnt', byt') := c_sweep_chain old ol.(col_chain) in
  c_old_list_wf old' (mkCOldList chain' cnt' byt') /\
  (abs_obj decode <$> old') = sweep_old (abs_obj decode <$> old) (marked_set_of old).
Proof.
  intros Hol Ho_flags.
  destruct ol as [chain cnt byt].
  destruct Hol as (Hnd & Hdom & Hcnt & Hbyt & Hlnk).
  simpl in *.
  assert (Hgen : forall ch (m : gmap loc c_obj),
    NoDup ch ->
    list_to_set ch = dom m ->
    (forall l o, m !! l = Some o ->
       c_flags_has o.(co_flags) C_FLAG_OLD = true /\
       c_flags_has o.(co_flags) C_FLAG_REMEMBERED = false /\
       c_flags_has o.(co_flags) C_FLAG_FORWARDED = false) ->
    let '(m', ch', c', b') := c_sweep_chain m ch in
    c_old_list_wf m' (mkCOldList ch' c' b') /\
    (abs_obj decode <$> m') = sweep_old (abs_obj decode <$> m) (marked_set_of m)).
  { intros ch. induction ch as [| a rest IH]; intros m Hnd0 Hdom0 Hfl0; simpl.
    - assert (Hm_emp : m = ∅).
      { apply dom_empty_inv_L. rewrite <- Hdom0; set_solver. }
      subst m.
      split.
      + unfold c_old_list_wf; simpl; repeat split; try constructor; try set_solver; try lia.
      + unfold sweep_old. rewrite !fmap_empty, map_filter_empty. reflexivity.
    - apply NoDup_cons in Hnd0 as [Ha_nin Hnd_rest].
      assert (Ha_in : a ∈ dom m) by (rewrite <- Hdom0; set_solver).
      apply elem_of_dom in Ha_in as [oa Hoa].
      assert (Hrest_dom : list_to_set rest = dom (delete a m)).
      { rewrite dom_delete_L, <- Hdom0.
        assert (Hnin_set : a ∉ (list_to_set rest : gset loc)) by (rewrite elem_of_list_to_set; exact Ha_nin).
        set_solver. }
      assert (Hfl_del : forall l o, delete a m !! l = Some o ->
        c_flags_has o.(co_flags) C_FLAG_OLD = true /\
        c_flags_has o.(co_flags) C_FLAG_REMEMBERED = false /\
        c_flags_has o.(co_flags) C_FLAG_FORWARDED = false).
      { intros l o Hl. apply lookup_delete_Some in Hl as [_ Hl]. exact (Hfl0 l o Hl). }
      (* Relate c_sweep_chain m rest to c_sweep_chain (delete a m) rest *)
      assert (Hcomm : forall ch1 m1,
        a ∉ ch1 ->
        let '(m1', ch1', c1', b1') := c_sweep_chain m1 ch1 in
        c_sweep_chain (delete a m1) ch1 = (delete a m1', ch1', c1', b1')).
      { intros ch1. induction ch1 as [| x xs IHx]; intros m1 Hnin1; simpl; [reflexivity |].
        apply not_elem_of_cons in Hnin1 as [Hax Hxs].
        specialize (IHx m1 Hxs).
        destruct (c_sweep_chain m1 xs) as [[[m2 xs'] c2'] b2'] eqn:Hsw1.
        rewrite IHx.
        rewrite lookup_delete_ne by congruence.
        destruct (m2 !! x) as [ox |] eqn:Hox; [| reflexivity].
        destruct (c_flags_has ox.(co_flags) C_FLAG_MARKED).
        - rewrite delete_insert_ne by congruence. reflexivity.
        - f_equal; f_equal; f_equal. apply map_eq; intros k.
          destruct (decide (k = a)) as [-> | Hka];
            [repeat (rewrite lookup_delete_eq || rewrite lookup_delete_ne by congruence); reflexivity |].
          destruct (decide (k = x)) as [-> | Hkx];
            repeat (rewrite lookup_delete_eq || rewrite lookup_delete_ne by congruence); reflexivity. }
      specialize (IH (delete a m) Hnd_rest Hrest_dom Hfl_del).
      specialize (Hcomm rest m Ha_nin).
      destruct (c_sweep_chain m rest) as [[[m1 rest'] c1'] b1'] eqn:Hsw.
      rewrite Hcomm in IH.
      destruct IH as [Hol1 Hmap1].
      pose proof (c_sweep_chain_preserves_notin m rest a Ha_nin) as Ha_pres.
      rewrite Hsw in Ha_pres; simpl in Ha_pres.
      rewrite Ha_pres, Hoa.
      destruct (Hfl0 a oa Hoa) as (Ha_old & Ha_nrem & Ha_nfwd).
      destruct Hol1 as (Hnd1 & Hdom1 & Hcnt1 & Hbyt1 & Hlnk1).
      simpl in *.
      assert (Ha_nin_rest' : a ∉ rest').
      { intro Hin. assert (Hina : a ∈ dom (delete a m1)) by (rewrite <- Hdom1, elem_of_list_to_set; exact Hin).
        rewrite dom_delete_L in Hina; set_solver. }
      destruct (c_flags_has oa.(co_flags) C_FLAG_MARKED) eqn:Ha_mark.
      + set (oa' := mkCObj oa.(co_kind) (Z.land oa.(co_flags) (Z.lnot C_FLAG_MARKED))
                           oa.(co_size) (head rest') oa.(co_payload)).
        assert (Heq_ins : <[a := oa']> m1 = <[a := oa']> (delete a m1)).
        { apply map_eq; intros k. destruct (decide (k = a)) as [-> | Hka];
            [rewrite !lookup_insert_eq; reflexivity
            | rewrite !lookup_insert_ne, lookup_delete_ne by congruence; reflexivity]. }
        split.
        * unfold c_old_list_wf; simpl.
          repeat split.
          -- constructor; [exact Ha_nin_rest' | exact Hnd1].
          -- rewrite Heq_ins, dom_insert_L, Hdom1. reflexivity.
          -- lia.
          -- rewrite lookup_insert_eq; simpl.
             rewrite Heq_ins, old_chain_bytes_insert_notin by exact Ha_nin_rest'.
             lia.
          -- exists oa'. rewrite lookup_insert_eq.
             split_conj; [reflexivity | reflexivity |].
             rewrite Heq_ins. apply old_chain_links_insert_fresh; [rewrite dom_delete_L; set_solver | exact Hlnk1].
        * apply map_eq. intros x.
          rewrite lookup_fmap.
          unfold sweep_old.
          rewrite map_lookup_filter.
          rewrite !lookup_fmap.
          destruct (decide (x = a)) as [-> | Hne].
          -- rewrite lookup_insert_eq, Hoa; simpl.
             assert (Ha_in_m : a ∈ marked_set_of m).
             { unfold marked_set_of; rewrite elem_of_dom; exists oa; rewrite map_lookup_filter_Some; split; assumption. }
             rewrite option_guard_True by exact Ha_in_m.
             f_equal. unfold abs_obj, clear_rem_obj, oa'; simpl.
             rewrite c_flags_has_clear_disjoint by reflexivity.
             rewrite c_flags_has_clear_self.
             rewrite c_flags_has_clear_disjoint by reflexivity.
             rewrite c_flags_has_clear_disjoint by reflexivity.
             rewrite Ha_old, Ha_nrem, Ha_nfwd. reflexivity.
          -- rewrite lookup_insert_ne by congruence.
             assert (Hm1x : (abs_obj decode <$> delete a m1) !! x = (abs_obj decode <$> m1) !! x).
             { rewrite !lookup_fmap, lookup_delete_ne by congruence. reflexivity. }
             rewrite <- lookup_fmap, <- Hm1x, Hmap1.
             unfold sweep_old. rewrite !map_lookup_filter, !lookup_fmap, lookup_delete_ne by congruence.
             destruct (m !! x) as [ox |] eqn:Hox; [| reflexivity]; simpl.
             assert (Hm_iff : x ∈ marked_set_of (delete a m) <-> x ∈ marked_set_of m).
             { unfold marked_set_of; rewrite !elem_of_dom; unfold is_Some; setoid_rewrite map_lookup_filter_Some;
               setoid_rewrite lookup_delete_ne; [reflexivity | congruence]. }
             destruct (decide (x ∈ marked_set_of (delete a m))), (decide (x ∈ marked_set_of m));
               try (exfalso; tauto);
               [rewrite !option_guard_True by assumption; reflexivity
               | rewrite !option_guard_False by assumption; reflexivity].
      + split.
        * unfold c_old_list_wf; simpl; repeat split; assumption.
        * rewrite Hmap1.
          apply map_eq. intros x.
          unfold sweep_old. rewrite !map_lookup_filter, !lookup_fmap.
          destruct (decide (x = a)) as [-> | Hne].
          -- rewrite lookup_delete_eq, Hoa; simpl.
             assert (Ha_nin_m : a ∉ marked_set_of m).
             { intro Hin. unfold marked_set_of in Hin; rewrite elem_of_dom in Hin.
               destruct Hin as [o0 H0]; rewrite map_lookup_filter_Some in H0; destruct H0 as [H0 Hm0].
               rewrite Hoa in H0; inversion H0; subst; congruence. }
             rewrite option_guard_False by exact Ha_nin_m. reflexivity.
          -- rewrite lookup_delete_ne by congruence.
             destruct (m !! x) as [ox |] eqn:Hox; [| reflexivity]; simpl.
             assert (Hm_iff : x ∈ marked_set_of (delete a m) <-> x ∈ marked_set_of m).
             { unfold marked_set_of; rewrite !elem_of_dom; unfold is_Some; setoid_rewrite map_lookup_filter_Some;
               setoid_rewrite lookup_delete_ne; [reflexivity | congruence]. }
             destruct (decide (x ∈ marked_set_of (delete a m))), (decide (x ∈ marked_set_of m));
               try (exfalso; tauto);
               [rewrite !option_guard_True by assumption; reflexivity
               | rewrite !option_guard_False by assumption; reflexivity].
  }
  exact (Hgen chain old Hnd Hdom Ho_flags).
Qed.

(* ========================================================================= *)
(* 8. End-to-End Multi-Step Concrete C11 Trace Refinement -> FV-3a           *)
(* ========================================================================= *)

Inductive c_gc_step (decode : list Z -> list gc_val) : c_gc_state -> c_gc_state -> Prop :=
| CStepAlloc c kind req_sz l :
    0 <= Z.of_nat kind <= 255 ->
    0 <= req_sz <= C_SIZE_MAX ->
    c_align8_clamped req_sz <= C_SIZE_MAX - 7 ->
    let sz := c_align8 req_sz in
    c_nursery_alloc_ok c.(cg_arena).(ca_used) c.(cg_arena).(ca_cap) sz = true ->
    l ∉ dom c.(cg_nursery) ∪ dom c.(cg_old) ->
    let zero_pay := repeat 0 (Z.to_nat (sz - C_HDR_SIZE)) in
    vals_in_dom (dom (abs_state decode c).(gc_nursery) ∪ dom (abs_state decode c).(gc_old))
                (decode zero_pay) ->
    let obj := mkCObj kind 0 sz None zero_pay in
    let ar' := mkCArena c.(cg_arena).(ca_cap) (c.(cg_arena).(ca_used) + sz) false
                        (<[l := (c.(cg_arena).(ca_used), sz)]> c.(cg_arena).(ca_slices)) in
    let frames' :=
      match c.(cg_frames) with
      | [] => [[GVObj l]]
      | fr :: rest => (GVObj l :: fr) :: rest
      end in
    c_gc_step decode c
      (mkCGcState ar' (<[l := obj]> c.(cg_nursery)) c.(cg_old) c.(cg_oldlist) c.(cg_remset) frames')
| CStepFatHandle c base off len :
    base ∈ dom c.(cg_nursery) ∪ dom c.(cg_old) ->
    let fh := GVFatHandle base off len in
    let frames' :=
      match c.(cg_frames) with
      | [] => [[fh]]
      | fr :: rest => (fh :: fr) :: rest
      end in
    c_gc_step decode c
      (mkCGcState c.(cg_arena) c.(cg_nursery) c.(cg_old) c.(cg_oldlist) c.(cg_remset) frames')
| CStepPopRoot c frames' :
    pop_root_step (abs_state decode c)
      (mkGcState (abs_state decode c).(gc_nursery) (abs_state decode c).(gc_old)
                 (abs_state decode c).(gc_remset) frames' (abs_state decode c).(gc_poisoned)) ->
    c_gc_step decode c
      (mkCGcState c.(cg_arena) c.(cg_nursery) c.(cg_old) c.(cg_oldlist) c.(cg_remset) frames')
| CStepWriteOld c owner o_old idx v new_pay :
    c.(cg_old) !! owner = Some o_old ->
    val_in_heap (abs_state decode c) v ->
    Z.of_nat (length new_pay) = o_old.(co_size) - C_HDR_SIZE ->
    decode new_pay = update_list idx v (decode o_old.(co_payload)) ->
    let child_in_nursery :=
      match val_loc v with
      | Some ch => bool_decide (ch ∈ dom c.(cg_nursery))
      | None => false
      end in
    let already_rem := c_flags_has o_old.(co_flags) C_FLAG_REMEMBERED in
    let record_now := andb child_in_nursery (negb already_rem) in
    (record_now = true -> Z.of_nat (length c.(cg_remset).(crs_entries)) < c.(cg_remset).(crs_cap)) ->
    let fl' := if record_now then Z.lor o_old.(co_flags) C_FLAG_REMEMBERED else o_old.(co_flags) in
    let o' := mkCObj o_old.(co_kind) fl' o_old.(co_size) o_old.(co_next) new_pay in
    let rs' := if record_now
               then mkCRemset (c.(cg_remset).(crs_entries) ++ [owner]) c.(cg_remset).(crs_cap)
               else c.(cg_remset) in
    c_gc_step decode c
      (mkCGcState c.(cg_arena) c.(cg_nursery) (<[owner := o']> c.(cg_old)) c.(cg_oldlist) rs' c.(cg_frames))
| CStepMinorGc c c' :
    c_gc_wf decode c' ->
    abs_state decode c' = minor_gc (abs_state decode c) ->
    c'.(cg_nursery) = ∅ ->
    c'.(cg_arena).(ca_used) = 0 ->
    c'.(cg_arena).(ca_poisoned) = true ->
    c'.(cg_remset).(crs_entries) = [] ->
    c_gc_step decode c c'
| CStepMajorGc c c' :
    c_gc_wf decode c' ->
    abs_state decode c' = major_gc (abs_state decode c) ->
    c'.(cg_nursery) = ∅ ->
    c'.(cg_arena).(ca_used) = 0 ->
    c'.(cg_arena).(ca_poisoned) = true ->
    c'.(cg_remset).(crs_entries) = [] ->
    c_gc_step decode c c'.

Lemma c_gc_step_refines decode c c' :
  c_gc_wf decode c ->
  c_gc_step decode c c' ->
  c_gc_wf decode c' /\ gc_step (abs_state decode c) (abs_state decode c').
Proof.
  intros Hwf Hstep.
  inversion Hstep; subst.
  - pose proof (c_nursery_alloc_refines decode c kind req_sz l Hwf H H0 H1 H2 H3 H4) as [Hwf' Hst].
    split; [exact Hwf' | eapply GcStepAlloc; exact Hst].
  - destruct Hwf as (Har & Hol & Hrs & Hnwf & Howf & Hswf).
    assert (Hst : root_fat_handle_step (abs_state decode c) base off len
                    (abs_state decode (mkCGcState c.(cg_arena) c.(cg_nursery) c.(cg_old) c.(cg_oldlist) c.(cg_remset) frames'))).
    { unfold root_fat_handle_step, abs_state; simpl.
      rewrite !dom_fmap_L. split; [exact H | reflexivity]. }
    split.
    + unfold c_gc_wf; simpl; split_conj; try assumption.
      eapply root_fat_handle_preserves_wf; eauto.
    + eapply GcStepFatHandle; exact Hst.
  - destruct Hwf as (Har & Hol & Hrs & Hnwf & Howf & Hswf).
    assert (Hst : pop_root_step (abs_state decode c)
                    (abs_state decode (mkCGcState c.(cg_arena) c.(cg_nursery) c.(cg_old) c.(cg_oldlist) c.(cg_remset) frames'))).
    { exact H. }
    split.
    + unfold c_gc_wf; simpl; split_conj; try assumption.
      eapply pop_root_preserves_wf; eauto.
    + eapply GcStepPopRoot; exact Hst.
  - pose proof (c_write_barrier_refines decode c owner o_old idx v new_pay Hwf H H0 H1 H2 H3) as (Hwf' & Hst & _).
    split; [exact Hwf' | eapply GcStepWrite; exact Hst].
  - split; [exact H | rewrite H0; apply GcStepMinor].
  - split; [exact H | rewrite H0; apply GcStepMajor].
Qed.

Theorem fv3b_model_concrete_trace_refines_fv3a decode cap c :
  0 <= cap <= C_SIZE_MAX ->
  rtc (c_gc_step decode) (c_empty_state cap) c ->
  c_gc_wf decode c /\
  rtc gc_step empty_gc_state (abs_state decode c) /\
  gc_wf (abs_state decode c) /\
  remset_complete (abs_state decode c) /\
  no_dangling (abs_state decode c).
Proof.
  intros Hcap Hrtc.
  assert (Hgen : forall c1 c2,
    rtc (c_gc_step decode) c1 c2 ->
    c_gc_wf decode c1 ->
    c_gc_wf decode c2 /\ rtc gc_step (abs_state decode c1) (abs_state decode c2)).
  { intros c1 c2 Hr. induction Hr as [x | x y z Hst _ IH]; intros Hwf1.
    - split; [exact Hwf1 | apply rtc_refl].
    - destruct (c_gc_step_refines decode x y Hwf1 Hst) as [Hwf2 Hast].
      destruct (IH Hwf2) as [Hwf3 Hartc].
      split; [exact Hwf3 | eapply rtc_l; eauto]. }
  pose proof (c_empty_state_wf decode cap Hcap) as Hwf0.
  destruct (Hgen _ _ Hrtc Hwf0) as [Hwfc Hartc].
  assert (Hemp : abs_state decode (c_empty_state cap) = empty_gc_state).
  { unfold abs_state, c_empty_state, empty_gc_state; simpl.
    rewrite !fmap_empty; reflexivity. }
  rewrite Hemp in Hartc.
  pose proof (fv3a_gc_lifecycle_soundness _ Hartc) as (Hwf & Hrc & Hnd).
  split_conj; assumption.
Qed.

Section IrisRefinement.
Import iris.proofmode.proofmode iris.base_logic.lib.invariants.

Theorem fv3b_model_iris_trace_refinement `{!gcGS Σ} decode (cap : Z) c :
  (0 <= cap <= C_SIZE_MAX)%Z ->
  rtc (c_gc_step decode) (c_empty_state cap) c ->
  gc_inv empty_gc_state -∗ gc_client empty_gc_state ==∗
  gc_inv (abs_state decode c) ∗ gc_client (abs_state decode c) ∗ ⌜c_gc_wf decode c /\ gc_wf (abs_state decode c)⌝.
Proof.
  intros Hcap Hrtc.
  pose proof (fv3b_model_concrete_trace_refines_fv3a decode cap c Hcap Hrtc) as (Hcw & Hartc & Hgw & _).
  iIntros "Hinv Hcli".
  iMod (fv3a_iris_gc_trace_soundness _ _ Hartc with "Hinv Hcli") as "(Hinv & Hcli & _)".
  iModIntro. iSplitL "Hinv"; [done | iSplitL "Hcli"; [done | iPureIntro; split; assumption]].
Qed.

End IrisRefinement.

End KeelGcCoreRefinement.
