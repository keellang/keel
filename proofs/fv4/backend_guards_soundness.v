(** FV-4 Wave 7.1: Mechanized 64-Bit Integer & Bit-Vector Soundness for
    Wave 6.5 Native LLVM Fast-Path Guards.

    Proves two closed, 0-axiom theorems (`Closed under the global context`)
    matching the exact LLVM IR emitted by:
    1. `compiler/llvm/llvm_inline.keel` (`guard_header`, `LoopGuard` v2):
       `w71_loop_guard_v2_bounds_and_nsw_sound` covering single-counter
       unit-stride loops, positive-stride loops, `extra_bounds` secondary
       counters, and 2-counter `MergeLoop` with optional `dst_counter`.
    2. `compiler/llvm/llvm_emit.keel` (`try_emit_push_byte_batch`):
       `w71_push_byte_batch_or_guard_sound` proving exact `<->` soundness of
       the batched unsigned capacity check and 64-bit bitwise-OR byte-range
       check, plus non-wrapping index arithmetic and lossless `trunc i64->i8`. *)

From Stdlib Require Import Bool List Arith ZArith Lia Utf8.
Import ListNotations.
Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* Exact 64-Bit Two's-Complement & Unsigned Modular Arithmetic Model          *)
(* -------------------------------------------------------------------------- *)

Definition I64_MIN : Z := -(2 ^ 63).
Definition I64_MAX : Z := 2 ^ 63 - 1.
Definition U64_MOD : Z := 2 ^ 64.
Definition U32_MOD : Z := 2 ^ 32.

Definition i64_in_range (x : Z) : Prop := I64_MIN <= x <= I64_MAX.

Definition u64_of_i64 (x : Z) : Z := x mod U64_MOD.
Definition u64_sub (a b : Z) : Z := (a - b) mod U64_MOD.
Definition u64_add (a b : Z) : Z := (a + b) mod U64_MOD.

(* Exact LLVM icmp predicates on 64-bit values *)
Definition icmp_sge (a b : Z) : Prop := b <= a.
Definition icmp_sgt (a b : Z) : Prop := b < a.
Definition icmp_sle (a b : Z) : Prop := a <= b.
Definition icmp_slt (a b : Z) : Prop := a < b.
Definition icmp_ule_u64 (a b : Z) : Prop := u64_of_i64 a <= u64_of_i64 b.
Definition icmp_ult_u64 (a b : Z) : Prop := u64_of_i64 a < u64_of_i64 b.

Lemma U64_bounds :
  I64_MIN = -9223372036854775808 ∧
  I64_MAX = 9223372036854775807 ∧
  U64_MOD = 18446744073709551616 ∧
  U32_MOD = 4294967296.
Proof.
  unfold I64_MIN, I64_MAX, U64_MOD, U32_MOD. repeat split; reflexivity.
Qed.

Lemma u64_of_i64_nonneg (x : Z) :
  0 <= x < U64_MOD -> u64_of_i64 x = x.
Proof.
  intros H. unfold u64_of_i64. apply Z.mod_small; exact H.
Qed.

Lemma u64_of_i64_neg (x : Z) :
  I64_MIN <= x < 0 -> u64_of_i64 x = x + U64_MOD.
Proof.
  intros H. destruct U64_bounds as (Hmin & _ & Hmod & _).
  unfold u64_of_i64.
  rewrite <- (Z.mod_add x 1 U64_MOD) by lia.
  rewrite Z.mul_1_l.
  apply Z.mod_small; lia.
Qed.

Lemma u64_of_i64_range (x : Z) :
  0 <= u64_of_i64 x < U64_MOD.
Proof.
  unfold u64_of_i64. destruct U64_bounds as (_ & _ & Hmod & _).
  apply Z.mod_pos_bound; lia.
Qed.

Lemma u64_of_i64_le_255_iff (x : Z) :
  i64_in_range x -> (u64_of_i64 x <= 255 <-> 0 <= x <= 255).
Proof.
  intros Hx. unfold i64_in_range in Hx.
  destruct U64_bounds as (Hmin & Hmax & Hmod & _).
  destruct (Z_le_gt_dec 0 x) as [Hnn | Hneg].
  - rewrite u64_of_i64_nonneg by lia. lia.
  - rewrite u64_of_i64_neg by lia. lia.
Qed.

Lemma u64_sub_nonneg (a b : Z) :
  0 <= b <= a -> a < U64_MOD -> u64_sub a b = a - b.
Proof.
  intros H1 H2. unfold u64_sub. apply Z.mod_small; lia.
Qed.

Lemma u64_add_nonneg (a b : Z) :
  0 <= a -> 0 <= b -> a + b < U64_MOD -> u64_add a b = a + b.
Proof.
  intros H1 H2 H3. unfold u64_add. apply Z.mod_small; lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* Part 1: LoopGuard v2 Bounds & Signed `i64` No-Overflow (`nsw`) Soundness   *)
(* -------------------------------------------------------------------------- *)

Definition lg_emit_np_u64 (st bd : Z) (inc : bool) : Z :=
  let diff := u64_sub bd st in
  if inc then u64_add diff 1 else diff.

Definition lg_pos_guard (st bd : Z) (inc : bool) : Prop :=
  if inc then icmp_sle st bd else icmp_slt st bd.

Definition lg_fit_guard (bd len : Z) (inc : bool) : Prop :=
  if inc then icmp_ult_u64 bd len else icmp_ule_u64 bd len.

Definition lg_extra_guard (np es len : Z) : Prop :=
  icmp_sge es 0 ∧
  icmp_ule_u64 es len ∧
  icmp_ule_u64 np (u64_sub len es).

Definition lg_dst_guard (np nq ds len : Z) : Prop :=
  icmp_sge ds 0 ∧
  icmp_ule_u64 ds len ∧
  let dr0 := u64_sub len ds in
  icmp_ule_u64 np dr0 ∧
  let dr1 := u64_sub dr0 np in
  icmp_ule_u64 nq dr1.

Lemma lg_primary_counter_core (st bd : Z) (inc : bool) (lens : list Z) :
  i64_in_range st ->
  i64_in_range bd ->
  Forall (fun len => 0 <= len <= I64_MAX) lens ->
  (inc = true -> lens <> []) ->
  icmp_sge st 0 ->
  lg_pos_guard st bd inc ->
  Forall (fun len => lg_fit_guard bd len inc) lens ->
  let np_math := if inc then bd - st + 1 else bd - st in
  1 <= np_math <= I64_MAX ∧
  lg_emit_np_u64 st bd inc = np_math ∧
  Forall (fun len => 1 <= len) lens ∧
  (forall k, 0 <= k < np_math ->
     let i := st + k in
     i64_in_range i ∧
     i64_in_range (i + 1) ∧
     Forall (fun len => 0 <= i < len) lens).
Proof.
  intros Hst Hbd Hlens Hinc_ne Hnn Hpos Hfits.
  unfold i64_in_range, icmp_sge, lg_pos_guard, icmp_sle, icmp_slt in *.
  destruct U64_bounds as (Hmin & Hmax & Hmod & _).
  assert (Hbd_upper : if inc then bd <= I64_MAX - 1 else bd <= I64_MAX).
  { destruct inc; [|lia].
    specialize (Hinc_ne eq_refl).
    destruct lens as [|l0 ls]; [contradiction|].
    inversion Hlens; subst. inversion Hfits; subst.
    unfold lg_fit_guard, icmp_ult_u64 in H3.
    rewrite !u64_of_i64_nonneg in H3 by lia. lia. }
  assert (Hnp_range : 1 <= (if inc then bd - st + 1 else bd - st) <= I64_MAX).
  { destruct inc; lia. }
  assert (Hnp_eq : lg_emit_np_u64 st bd inc = (if inc then bd - st + 1 else bd - st)).
  { unfold lg_emit_np_u64. destruct inc.
    - rewrite u64_sub_nonneg by lia. rewrite u64_add_nonneg by lia. reflexivity.
    - rewrite u64_sub_nonneg by lia. reflexivity. }
  assert (Hlen_ge1 : Forall (fun len => 1 <= len) lens).
  { apply Forall_forall. intros len Hin.
    rewrite Forall_forall in Hlens, Hfits.
    pose proof (Hlens len Hin) as Hl. pose proof (Hfits len Hin) as Hf.
    unfold lg_fit_guard, icmp_ult_u64, icmp_ule_u64 in Hf.
    destruct inc; rewrite !u64_of_i64_nonneg in Hf by lia; lia. }
  split; [exact Hnp_range|].
  split; [exact Hnp_eq|].
  split; [exact Hlen_ge1|].
  intros k Hk.
  split; [destruct inc; lia|].
  split; [destruct inc; lia|].
  apply Forall_forall. intros len Hin.
  rewrite Forall_forall in Hlens, Hfits.
  pose proof (Hlens len Hin) as Hl. pose proof (Hfits len Hin) as Hf.
  unfold lg_fit_guard, icmp_ult_u64, icmp_ule_u64 in Hf.
  destruct inc; rewrite !u64_of_i64_nonneg in Hf by lia; lia.
Qed.

Lemma lg_extra_bound_step (np es len : Z) :
  1 <= np <= I64_MAX ->
  i64_in_range es ->
  0 <= len <= I64_MAX ->
  lg_extra_guard np es len ->
  1 <= len ∧
  es + np <= len ∧
  (forall k, 0 <= k < np ->
     let ec := es + k in
     i64_in_range ec ∧ i64_in_range (ec + 1) ∧ 0 <= ec < len).
Proof.
  intros Hnp Hes Hlen (Henn & Hele & Hefit).
  unfold i64_in_range, icmp_sge, icmp_ule_u64 in *.
  destruct U64_bounds as (Hmin & Hmax & Hmod & _).
  rewrite !u64_of_i64_nonneg in Hele by lia.
  rewrite u64_sub_nonneg in Hefit by lia.
  rewrite !u64_of_i64_nonneg in Hefit by lia.
  split; [lia|].
  split; [lia|].
  intros k Hk. split; [lia | split; lia].
Qed.

Lemma lg_dst_bound_step (np nq ds len : Z) :
  1 <= np <= I64_MAX ->
  1 <= nq <= I64_MAX ->
  i64_in_range ds ->
  0 <= len <= I64_MAX ->
  lg_dst_guard np nq ds len ->
  2 <= len ∧
  ds + np + nq <= len ∧
  (forall kp kq dp dq,
     0 <= kp < np -> 0 <= kq < nq ->
     0 <= dp <= 1 -> 0 <= dq <= 1 -> dp + dq <= 1 ->
     let d := ds + (kp + kq) in
     let dd := dp + dq in
     i64_in_range d ∧ i64_in_range (d + dd) ∧ 0 <= d < len).
Proof.
  intros Hnp Hnq Hds Hlen (Hdnn & Hdle & Hdfp & Hdfq).
  unfold i64_in_range, icmp_sge, icmp_ule_u64 in *.
  destruct U64_bounds as (Hmin & Hmax & Hmod & _).
  rewrite !u64_of_i64_nonneg in Hdle by lia.
  rewrite (u64_sub_nonneg len ds) in Hdfp, Hdfq by lia.
  rewrite !u64_of_i64_nonneg in Hdfp by lia.
  rewrite (u64_sub_nonneg (len - ds) np) in Hdfq by lia.
  rewrite !u64_of_i64_nonneg in Hdfq by lia.
  split; [lia|].
  split; [lia|].
  intros kp kq dp dq Hkp Hkq Hdp Hdq Hsum.
  split; [lia | split; lia].
Qed.

(** Top-level Wave 7.1 LoopGuard v2 Soundness Theorem covering all three
    hoisted mutable-loop guard classes in `compiler/llvm/llvm_inline.keel`:
    1. Single-counter unit-stride loops + `extra_bounds` secondary counters
       (`len >= 1`, all indices in `[0, len)`, zero signed `i64` overflow).
    2. Single-counter positive-stride loops (`stride >s 0`, `len >= 1`, every
       in-loop counter value in `[0, len)`).
    3. 2-counter `MergeLoop` with optional `dst_counter` (`len >= 1` for all
       lists, all `p`/`q`/`dst` indices in `[0, len)`, zero signed `i64`
       overflow on all unit increments). *)
Theorem fv4_loop_guard_v2_bounds_and_nsw_sound :
  (* (A) Single-counter unit-stride + extra_bounds *)
  (forall st bd inc counter_lens extra_pairs,
     i64_in_range st -> i64_in_range bd ->
     Forall (fun len => 0 <= len <= I64_MAX) counter_lens ->
     Forall (fun p => i64_in_range (fst p) ∧ 0 <= snd p <= I64_MAX) extra_pairs ->
     (inc = true -> counter_lens <> []) ->
     icmp_sge st 0 ->
     lg_pos_guard st bd inc ->
     Forall (fun len => lg_fit_guard bd len inc) counter_lens ->
     Forall (fun p => lg_extra_guard (lg_emit_np_u64 st bd inc) (fst p) (snd p)) extra_pairs ->
     let np := if inc then bd - st + 1 else bd - st in
     1 <= np <= I64_MAX ∧
     lg_emit_np_u64 st bd inc = np ∧
     Forall (fun len => 1 <= len) counter_lens ∧
     Forall (fun p => 1 <= snd p) extra_pairs ∧
     (forall k, 0 <= k < np ->
        i64_in_range (st + k) ∧ i64_in_range (st + k + 1) ∧
        Forall (fun len => 0 <= st + k < len) counter_lens ∧
        Forall (fun p => i64_in_range (fst p + k) ∧
                         i64_in_range (fst p + k + 1) ∧
                         0 <= fst p + k < snd p) extra_pairs)) ∧
  (* (B) Single-counter positive stride *)
  (forall st bd stride inc counter_lens,
     i64_in_range st -> i64_in_range bd -> i64_in_range stride ->
     Forall (fun len => 0 <= len <= I64_MAX) counter_lens ->
     icmp_sge st 0 ->
     lg_pos_guard st bd inc ->
     icmp_sgt stride 0 ->
     Forall (fun len => lg_fit_guard bd len inc) counter_lens ->
     Forall (fun len => 1 <= len) counter_lens ∧
     (forall k, 0 <= k ->
        let i := st + k * stride in
        (if inc then i <= bd else i < bd) ->
        i64_in_range i ∧
        Forall (fun len => 0 <= i < len) counter_lens)) ∧
  (* (C) 2-counter MergeLoop with dst_counter (matching `lg_merge_candidate`:
         `p_inc -> p_lens <> []`, `q_inc -> q_lens <> []`, `dst_counter -> dst_lens <> []`) *)
  (forall ps pb p_inc qs qb q_inc ds p_lens q_lens dst_lens,
     i64_in_range ps -> i64_in_range pb ->
     i64_in_range qs -> i64_in_range qb ->
     i64_in_range ds ->
     Forall (fun len => 0 <= len <= I64_MAX) p_lens ->
     Forall (fun len => 0 <= len <= I64_MAX) q_lens ->
     Forall (fun len => 0 <= len <= I64_MAX) dst_lens ->
     (p_inc = true -> p_lens <> []) ->
     (q_inc = true -> q_lens <> []) ->
     dst_lens <> [] ->
     icmp_sge ps 0 -> lg_pos_guard ps pb p_inc ->
     Forall (fun len => lg_fit_guard pb len p_inc) p_lens ->
     icmp_sge qs 0 -> lg_pos_guard qs qb q_inc ->
     Forall (fun len => lg_fit_guard qb len q_inc) q_lens ->
     Forall (fun len => lg_dst_guard (lg_emit_np_u64 ps pb p_inc)
                                     (lg_emit_np_u64 qs qb q_inc) ds len) dst_lens ->
     let np := if p_inc then pb - ps + 1 else pb - ps in
     let nq := if q_inc then qb - qs + 1 else qb - qs in
     1 <= np <= I64_MAX ∧ 1 <= nq <= I64_MAX ∧
     Forall (fun len => 1 <= len) p_lens ∧
     Forall (fun len => 1 <= len) q_lens ∧
     Forall (fun len => 1 <= len) dst_lens ∧
     (forall kp kq dp dq,
        0 <= kp < np -> 0 <= kq < nq ->
        0 <= dp <= 1 -> 0 <= dq <= 1 -> dp + dq <= 1 ->
        let p := ps + kp in
        let q := qs + kq in
        let d := ds + (kp + kq) in
        i64_in_range p ∧ i64_in_range (p + dp) ∧ Forall (fun len => 0 <= p < len) p_lens ∧
        i64_in_range q ∧ i64_in_range (q + dq) ∧ Forall (fun len => 0 <= q < len) q_lens ∧
        i64_in_range d ∧ i64_in_range (d + (dp + dq)) ∧ Forall (fun len => 0 <= d < len) dst_lens)).
Proof.
  split; [|split].
  - intros st bd inc counter_lens extra_pairs Hst Hbd Hcl Hext Hinc Hnn Hpos Hfits Hextg.
    destruct (lg_primary_counter_core st bd inc counter_lens Hst Hbd Hcl Hinc Hnn Hpos Hfits)
      as (Hnp_r & Hnp_eq & Hlen_ge1 & Hiter).
    set (np := if inc then bd - st + 1 else bd - st) in *.
    rewrite Hnp_eq in Hextg.
    split; [exact Hnp_r|].
    split; [exact Hnp_eq|].
    split; [exact Hlen_ge1|].
    split.
    + apply Forall_forall. intros [es len] Hin.
      rewrite Forall_forall in Hext, Hextg.
      destruct (Hext (es, len) Hin) as [Hes Hlen].
      pose proof (Hextg (es, len) Hin) as Hg.
      destruct (lg_extra_bound_step np es len Hnp_r Hes Hlen Hg) as (H1 & _ & _). exact H1.
    + intros k Hk.
      destruct (Hiter k Hk) as (Hi1 & Hi2 & Hilen).
      split; [exact Hi1|].
      split; [exact Hi2|].
      split; [exact Hilen|].
      apply Forall_forall. intros [es len] Hin.
      rewrite Forall_forall in Hext, Hextg.
      destruct (Hext (es, len) Hin) as [Hes Hlen].
      pose proof (Hextg (es, len) Hin) as Hg.
      destruct (lg_extra_bound_step np es len Hnp_r Hes Hlen Hg) as (_ & _ & Hkstep).
      exact (Hkstep k Hk).
  - intros st bd stride inc counter_lens Hst Hbd Hstr Hcl Hnn Hpos Hgt Hfits.
    unfold i64_in_range, icmp_sge, icmp_sgt, lg_pos_guard, icmp_sle, icmp_slt in *.
    destruct U64_bounds as (Hmin & Hmax & Hmod & _).
    split.
    + apply Forall_forall. intros len Hin.
      rewrite Forall_forall in Hcl, Hfits.
      pose proof (Hcl len Hin) as Hl. pose proof (Hfits len Hin) as Hf.
      unfold lg_fit_guard, icmp_ult_u64, icmp_ule_u64 in Hf.
      destruct inc; rewrite !u64_of_i64_nonneg in Hf by lia; lia.
    + intros k Hk. cbv zeta. intros Hcond.
      assert (Hmul : 0 <= k * stride) by nia.
      split; [destruct inc; lia|].
      apply Forall_forall. intros len Hin.
      rewrite Forall_forall in Hcl, Hfits.
      pose proof (Hcl len Hin) as Hl. pose proof (Hfits len Hin) as Hf.
      unfold lg_fit_guard, icmp_ult_u64, icmp_ule_u64 in Hf.
      destruct inc; rewrite !u64_of_i64_nonneg in Hf by lia; lia.
  - intros ps pb p_inc qs qb q_inc ds p_lens q_lens dst_lens
           Hps Hpb Hqs Hqb Hds Hpl Hql Hdl Hpne Hqne Hdne Hpnn Hppos Hpf Hqnn Hqpos Hqf Hdf.
    destruct (lg_primary_counter_core ps pb p_inc p_lens Hps Hpb Hpl Hpne Hpnn Hppos Hpf)
      as (Hnp_r & Hnp_eq & Hpl1 & Hpiter).
    destruct (lg_primary_counter_core qs qb q_inc q_lens Hqs Hqb Hql Hqne Hqnn Hqpos Hqf)
      as (Hnq_r & Hnq_eq & Hql1 & Hqiter).
    set (np := if p_inc then pb - ps + 1 else pb - ps) in *.
    set (nq := if q_inc then qb - qs + 1 else qb - qs) in *.
    rewrite Hnp_eq, Hnq_eq in Hdf.
    split; [exact Hnp_r|].
    split; [exact Hnq_r|].
    split; [exact Hpl1|].
    split; [exact Hql1|].
    split.
    + apply Forall_forall. intros len Hin.
      rewrite Forall_forall in Hdl, Hdf.
      destruct (lg_dst_bound_step np nq ds len Hnp_r Hnq_r Hds (Hdl len Hin) (Hdf len Hin))
        as (H2 & _ & _). lia.
    + intros kp kq dp dq Hkp Hkq Hdp Hdq Hsum.
      destruct (Hpiter kp Hkp) as (Hp1 & Hp2 & Hplen).
      destruct (Hqiter kq Hkq) as (Hq1 & Hq2 & Hqlen).
      unfold i64_in_range in *.
      assert (Hdp_r : I64_MIN <= ps + kp + dp <= I64_MAX) by lia.
      assert (Hdq_r : I64_MIN <= qs + kq + dq <= I64_MAX) by lia.
      destruct dst_lens as [|d0 drest]; [contradiction|].
      inversion Hdl as [|? ? Hd0 _]; subst.
      inversion Hdf as [|? ? Hdf0 _]; subst.
      destruct (lg_dst_bound_step np nq ds d0 Hnp_r Hnq_r Hds Hd0 Hdf0)
        as (_ & _ & Hstep0).
      destruct (Hstep0 kp kq dp dq Hkp Hkq Hdp Hdq Hsum) as (Hd1 & Hd2 & _).
      assert (Hdlen : Forall (fun len => 0 <= ds + (kp + kq) < len) (d0 :: drest)).
      { apply Forall_forall. intros len Hin.
        rewrite Forall_forall in Hdl, Hdf.
        destruct (lg_dst_bound_step np nq ds len Hnp_r Hnq_r Hds (Hdl len Hin) (Hdf len Hin))
          as (_ & _ & Hstepl).
        exact (proj2 (proj2 (Hstepl kp kq dp dq Hkp Hkq Hdp Hdq Hsum))). }
      split; [exact Hp1|].
      split; [exact Hdp_r|].
      split; [exact Hplen|].
      split; [exact Hq1|].
      split; [exact Hdq_r|].
      split; [exact Hqlen|].
      split; [exact Hd1|].
      split; [exact Hd2|].
      exact Hdlen.
Qed.

(* -------------------------------------------------------------------------- *)
(* Part 2: `try_emit_push_byte_batch` Capacity & 64-Bit OR-Guard Soundness    *)
(* -------------------------------------------------------------------------- *)

Definition or_fold_u64 (vs : list Z) : Z :=
  fold_right (fun v acc => Z.lor (u64_of_i64 v) acc) 0 vs.

Lemma nonneg_le_255_iff_shiftr8 (x : Z) :
  0 <= x -> (x <= 255 <-> Z.shiftr x 8 = 0).
Proof.
  intros Hx. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 8) with 256.
  split; intros H.
  - apply Z.div_small; lia.
  - pose proof (Z.div_mod x 256 ltac:(lia)).
    pose proof (Z.mod_pos_bound x 256 ltac:(lia)).
    lia.
Qed.

Lemma lor_le_255_iff (a b : Z) :
  0 <= a -> 0 <= b -> (Z.lor a b <= 255 <-> a <= 255 ∧ b <= 255).
Proof.
  intros Ha Hb.
  assert (Hab : 0 <= Z.lor a b) by (apply Z.lor_nonneg; auto).
  rewrite !nonneg_le_255_iff_shiftr8 by assumption.
  rewrite Z.shiftr_lor.
  apply Z.lor_eq_0_iff.
Qed.

Lemma or_fold_u64_nonneg (vs : list Z) :
  0 <= or_fold_u64 vs.
Proof.
  induction vs as [|v rest IH]; simpl; [lia|].
  apply Z.lor_nonneg. split; [apply u64_of_i64_range | exact IH].
Qed.

Lemma or_fold_u64_le_255_iff (vs : list Z) :
  Forall i64_in_range vs ->
  (or_fold_u64 vs <= 255 <-> Forall (fun v => 0 <= v <= 255) vs).
Proof.
  induction vs as [|v rest IH]; intros Hrng; simpl.
  - split; [intros _; constructor | intros _; lia].
  - inversion Hrng as [|? ? Hv Hrest]; subst.
    rewrite lor_le_255_iff by (try apply u64_of_i64_range; apply or_fold_u64_nonneg).
    rewrite u64_of_i64_le_255_iff by exact Hv.
    rewrite IH by exact Hrest.
    split.
    + intros [H1 H2]; constructor; assumption.
    + intros H; inversion H; auto.
Qed.

Lemma nth_error_last_some {A : Type} (xs : list A) :
  (1 <= length xs)%nat ->
  exists x, nth_error xs (length xs - 1)%nat = Some x.
Proof.
  intros Hlen.
  destruct (nth_error xs (length xs - 1)%nat) as [x|] eqn:Heq.
  - exists x; reflexivity.
  - apply nth_error_None in Heq. lia.
Qed.

(** Top-level Wave 7.1 `try_emit_push_byte_batch` Soundness Theorem:
    Proves that for any word modulus `sz_mod > 0` (covering both 64-bit native
    `U64_MOD = 2^64` and 32-bit WASI `U32_MOD = 2^32`), non-empty batch `vs`
    of length `K >= 1` (`Forall i64_in_range vs`), and unsigned `used, cap < sz_mod`:
    1. The emitted fast-path guard
         `used <=u cap /\ (cap - used) >=u K /\ (v_0 | ... | v_{K-1}) <=u 255`
       holds IF AND ONLY IF every byte `v_m` satisfies `0 <=s v_m <=s 255` AND
       every target slot `used + m <u cap`.
    2. Whenever the guard holds, every stored index `used + m` and the updated
       cursor `used + K` are non-wrapping modulo `sz_mod`, `used + K <= cap`,
       and `trunc i64 v_m to i8` (`v_m mod 256 = v_m`) is lossless. *)
Theorem fv4_push_byte_batch_or_guard_sound
    (sz_mod used cap : Z) (vs : list Z) :
  0 < sz_mod ->
  0 <= used < sz_mod ->
  0 <= cap < sz_mod ->
  1 <= Z.of_nat (length vs) < sz_mod ->
  Forall i64_in_range vs ->
  let K := Z.of_nat (length vs) in
  ((used <= cap ∧ K <= (cap - used) mod sz_mod ∧ or_fold_u64 vs <= 255)
   <->
   (forall m v, nth_error vs m = Some v ->
      0 <= v <= 255 ∧ used + Z.of_nat m < cap)) ∧
  ((used <= cap ∧ K <= (cap - used) mod sz_mod ∧ or_fold_u64 vs <= 255) ->
   (used + K) mod sz_mod = used + K ∧
   used + K <= cap ∧
   (forall m v, nth_error vs m = Some v ->
      (used + Z.of_nat m) mod sz_mod = used + Z.of_nat m ∧
      0 <= used + Z.of_nat m < cap ∧
      v mod 256 = v)).
Proof.
  intros Hmod Hused Hcap Hlen Hrng.
  set (K := Z.of_nat (length vs)) in *.
  assert (Hiff : (used <= cap ∧ K <= (cap - used) mod sz_mod ∧ or_fold_u64 vs <= 255)
                 <->
                 (forall m v, nth_error vs m = Some v ->
                    0 <= v <= 255 ∧ used + Z.of_nat m < cap)).
  { split.
    - intros (Hle & Hrem & Hor) m v Hnth.
      rewrite Z.mod_small in Hrem by lia.
      assert (Hm_lt : (m < length vs)%nat) by (apply nth_error_Some; congruence).
      apply or_fold_u64_le_255_iff in Hor; [|exact Hrng].
      rewrite Forall_forall in Hor.
      assert (Hv_in : In v vs) by (eapply nth_error_In; exact Hnth).
      split; [exact (Hor v Hv_in) | lia].
    - intros Hall.
      assert (Hlen_nat : (1 <= length vs)%nat) by lia.
      destruct (nth_error_last_some vs Hlen_nat) as [vlast Hlast].
      destruct (Hall (length vs - 1)%nat vlast Hlast) as (_ & Hlast_lt).
      assert (Hle : used <= cap) by lia.
      assert (Hrem : K <= (cap - used) mod sz_mod).
      { rewrite Z.mod_small by lia. lia. }
      assert (Hor : or_fold_u64 vs <= 255).
      { apply or_fold_u64_le_255_iff; [exact Hrng|].
        apply Forall_forall. intros v Hv.
        apply In_nth_error in Hv as [m Hm].
        exact (proj1 (Hall m v Hm)). }
      repeat split; assumption. }
  split; [exact Hiff|].
  intros Hguard.
  pose proof (proj1 Hiff Hguard) as Hall.
  destruct Hguard as (Hle & Hrem & _).
  rewrite Z.mod_small in Hrem by lia.
  split; [apply Z.mod_small; lia|].
  split; [lia|].
  intros m v Hnth.
  destruct (Hall m v Hnth) as (Hv_rng & Hidx_lt).
  split; [apply Z.mod_small; lia|].
  split; [lia|].
  apply Z.mod_small; lia.
Qed.
