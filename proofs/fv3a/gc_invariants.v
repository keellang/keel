(** FV-3a: Generational GC Invariants, Cheney Evacuation Proofs, Mark-Sweep
    Proofs, and Iris 4.5.0 Ghost-State Lifting.

    Establishes:
    - Fresh-location generator soundness (`fresh_loc_not_in`)
    - Mutator invariants: nursery alloc, fat-handle rooting, and write-barrier
      remembered-set completeness (`write_field_preserves_wf`)
    - Complete Cheney minor GC invariant, termination (`ch_scan = length ch_worklist`),
      zero dangling/nursery pointers, and reachable heap graph isomorphism
      (`minor_gc_wf_and_iso`)
    - Complete old-gen mark-sweep invariant, termination, zero dangling pointers,
      reclamation of unreachable objects only, and identity isomorphism
      (`major_gc_on_old_wf_and_iso`, `major_gc_wf_and_iso`)
    - Iris 4.5.0 separation-logic ghost state (`gcGS Σ`) and frame-preserving
      update laws connecting abstract GC steps to live fat-handle capabilities. *)

From stdpp Require Import gmap list numbers.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants ghost_map ghost_var.
From KeelProofs.fv3a Require Import gc_model.
Import KeelGcModel.

Ltac split_conj := repeat match goal with |- _ /\ _ => split end.

(* -------------------------------------------------------------------------- *)
(* Fresh Location Generator                                                   *)
(* -------------------------------------------------------------------------- *)

Lemma foldr_pos_max_ge (ls : list loc) (acc : loc) :
  (acc <= foldr Pos.max acc ls)%positive.
Proof.
  induction ls as [|y ys IH]; simpl; lia.
Qed.

Lemma foldr_pos_max_mem (ls : list loc) (acc x : loc) :
  x ∈ ls -> (x <= foldr Pos.max acc ls)%positive.
Proof.
  induction ls as [|y ys IH]; intros Hin; simpl.
  - inversion Hin.
  - apply elem_of_cons in Hin as [-> | Hrest]; [lia | specialize (IH Hrest); lia].
Qed.

Lemma fresh_loc_not_in (D : gset loc) : fresh_loc D ∉ D.
Proof.
  intros Hin. unfold fresh_loc in Hin.
  apply elem_of_elements in Hin.
  pose proof (foldr_pos_max_mem (elements D) 1%positive _ Hin) as Hle.
  unfold loc in *. lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* Basic Domain & Lookup Helpers                                              *)
(* -------------------------------------------------------------------------- *)

Lemma val_in_dom_mono D1 D2 v :
  D1 ⊆ D2 -> val_in_dom D1 v -> val_in_dom D2 v.
Proof.
  intros Hsub Hv. unfold val_in_dom in *. destruct (val_loc v); set_solver.
Qed.

Lemma vals_in_dom_mono D1 D2 vs :
  D1 ⊆ D2 -> vals_in_dom D1 vs -> vals_in_dom D2 vs.
Proof.
  intros Hsub Hvs. eapply Forall_impl; [exact Hvs|]. intros v. apply val_in_dom_mono; done.
Qed.

Lemma frames_in_dom_mono D1 D2 fs :
  D1 ⊆ D2 -> frames_in_dom D1 fs -> frames_in_dom D2 fs.
Proof.
  intros Hsub Hfs. eapply Forall_impl; [exact Hfs|]. intros fr. apply vals_in_dom_mono; done.
Qed.

Lemma vals_in_dom_elem D vs v :
  vals_in_dom D vs -> v ∈ vs -> val_in_dom D v.
Proof.
  intros Hvs Hin. unfold vals_in_dom in Hvs. rewrite Forall_forall in Hvs. apply Hvs; done.
Qed.

Lemma vals_in_dom_insert D idx v vs :
  vals_in_dom D vs -> val_in_dom D v -> vals_in_dom D (update_list idx v vs).
Proof.
  unfold update_list. revert idx.
  induction vs as [|x xs IH]; intros [|idx] Hvs Hv; simpl; try done.
  - inversion Hvs; subst. constructor; done.
  - inversion Hvs; subst. constructor; [done | apply IH; done].
Qed.

Lemma all_heap_lookup_nursery s l o :
  s.(gc_nursery) !! l = Some o -> (all_heap s) !! l = Some o.
Proof.
  intros H. unfold all_heap. rewrite lookup_union_l' //.
Qed.

Lemma all_heap_lookup_old s l o :
  disjoint_gens s ->
  s.(gc_old) !! l = Some o -> (all_heap s) !! l = Some o.
Proof.
  intros Hdisj H. unfold all_heap.
  assert (s.(gc_nursery) !! l = None) as Hnone.
  { apply not_elem_of_dom. intros Hin.
    assert (l ∈ dom s.(gc_old)) by (apply elem_of_dom; eauto).
    set_solver. }
  rewrite lookup_union_r //.
Qed.

(* -------------------------------------------------------------------------- *)
(* Mutator Step Soundness: Alloc, Fat-Handle Root, Write Barrier              *)
(* -------------------------------------------------------------------------- *)

Lemma empty_gc_state_wf : gc_wf empty_gc_state.
Proof.
  constructor; unfold empty_gc_state, disjoint_gens, nursery_flags_wf, old_flags_wf,
    remset_subset_old, remset_complete, no_dangling;
    cbn [gc_nursery gc_old gc_remset gc_frames gc_poisoned].
  - set_solver.
  - intros l o H. rewrite lookup_empty in H. discriminate.
  - intros l o H. rewrite lookup_empty in H. discriminate.
  - set_solver.
  - intros l o v c H. rewrite lookup_empty in H. discriminate.
  - split_conj; [constructor | intros l o H; rewrite lookup_empty in H; discriminate
                | intros l o H; rewrite lookup_empty in H; discriminate].
Qed.

Lemma alloc_nursery_preserves_wf s l kind fields s' :
  gc_wf s ->
  alloc_nursery_step s l kind fields s' ->
  gc_wf s'.
Proof.
  intros Hwf (Hfresh & Hfields & ->).
  destruct Hwf as [Hdisj Hnwf Howf Hrsub Hrcomp (Hfr & Hnd & Hod)].
  assert (HDsub : dom s.(gc_nursery) ∪ dom s.(gc_old) ⊆
                  dom (<[l := mkGcObj kind false false false None fields]> s.(gc_nursery)) ∪ dom s.(gc_old)).
  { rewrite dom_insert_L. set_solver. }
  constructor; unfold disjoint_gens, nursery_flags_wf, old_flags_wf,
    remset_subset_old, remset_complete, no_dangling;
    cbn [gc_nursery gc_old gc_remset gc_frames gc_poisoned].
  - rewrite dom_insert_L. set_solver.
  - intros k o Hlk. destruct (decide (k = l)) as [->|Hne].
    + rewrite lookup_insert_eq in Hlk. injection Hlk as <-. auto.
    + rewrite lookup_insert_ne in Hlk; [|done]. eapply Hnwf; done.
  - exact Howf.
  - exact Hrsub.
  - intros k o v c Hlk Hv Hloc Hc.
    rewrite dom_insert_L in Hc. apply elem_of_union in Hc as [Hc|Hc].
    + apply elem_of_singleton in Hc as ->.
      exfalso. specialize (Hod k o Hlk).
      pose proof (vals_in_dom_elem _ _ _ Hod Hv) as Hvd.
      unfold val_in_dom in Hvd. rewrite Hloc in Hvd. contradiction.
    + eapply Hrcomp; eauto.
  - split_conj.
    + destruct s.(gc_frames) as [|fr rest] eqn:Hfs.
      * constructor; [constructor; [unfold val_in_dom; simpl; rewrite dom_insert_L; set_solver | constructor] | constructor].
      * inversion Hfr; subst. constructor.
        -- constructor; [unfold val_in_dom; simpl; rewrite dom_insert_L; set_solver
                        | eapply vals_in_dom_mono; [exact HDsub | done]].
        -- eapply frames_in_dom_mono; [exact HDsub | done].
    + intros k o Hlk. destruct (decide (k = l)) as [->|Hne].
      * rewrite lookup_insert_eq in Hlk. injection Hlk as <-. simpl.
        eapply vals_in_dom_mono; [exact HDsub | done].
      * rewrite lookup_insert_ne in Hlk; [|done].
        eapply vals_in_dom_mono; [exact HDsub | eapply Hnd; done].
    + intros k o Hlk. eapply vals_in_dom_mono; [exact HDsub | eapply Hod; done].
Qed.

Lemma root_fat_handle_preserves_wf s base off len s' :
  gc_wf s ->
  root_fat_handle_step s base off len s' ->
  gc_wf s'.
Proof.
  intros Hwf (Hlive & ->).
  destruct Hwf as [Hdisj Hnwf Howf Hrsub Hrcomp (Hfr & Hnd & Hod)].
  constructor; simpl; try done.
  unfold no_dangling; simpl. split_conj; try done.
  destruct s.(gc_frames) as [|fr rest].
  - constructor; [constructor; [unfold val_in_dom; simpl; done | constructor] | constructor].
  - inversion Hfr; subst. constructor; [constructor; [unfold val_in_dom; simpl; done | done] | done].
Qed.

Lemma pop_root_preserves_wf s s' :
  gc_wf s ->
  pop_root_step s s' ->
  gc_wf s'.
Proof.
  intros Hwf Hpop.
  destruct Hwf as [Hdisj Hnwf Howf Hrsub Hrcomp (Hfr & Hnd & Hod)].
  unfold pop_root_step in Hpop.
  destruct s.(gc_frames) as [|[|v fr_tail] rest]; [contradiction | subst s' | subst s'].
  - constructor; simpl; try done.
    unfold no_dangling; simpl. split_conj; try done.
    inversion Hfr; subst; done.
  - constructor; simpl; try done.
    unfold no_dangling; simpl. split_conj; try done.
    inversion Hfr as [|? ? Hhead Hrest]; subst.
    inversion Hhead; subst. constructor; done.
Qed.

Lemma write_field_preserves_wf s owner idx v s' :
  gc_wf s ->
  write_field_with_barrier s owner idx v s' ->
  gc_wf s'.
Proof.
  intros Hwf (Hv & Hbody).
  destruct Hwf as [Hdisj Hnwf Howf Hrsub Hrcomp (Hfr & Hnd & Hod)].
  destruct (s.(gc_nursery) !! owner) as [on|] eqn:Hon in Hbody.
  - cbv zeta in Hbody. subst s'.
    assert (Hdom_eq : dom (<[owner := mkGcObj on.(obj_kind) on.(obj_old) on.(obj_marked)
                                       on.(obj_remembered) on.(obj_fwd)
                                       (update_list idx v on.(obj_fields))]> s.(gc_nursery)) =
                      dom s.(gc_nursery)).
    { rewrite dom_insert_L. assert (owner ∈ dom s.(gc_nursery)) by (apply elem_of_dom; eauto). set_solver. }
    constructor; unfold disjoint_gens, nursery_flags_wf, old_flags_wf,
      remset_subset_old, remset_complete, no_dangling;
      cbn [gc_nursery gc_old gc_remset gc_frames gc_poisoned]; try rewrite Hdom_eq; try done.
    + intros k o Hlk. destruct (decide (k = owner)) as [->|Hne].
      * rewrite lookup_insert_eq in Hlk. injection Hlk as <-. simpl. eapply Hnwf; done.
      * rewrite lookup_insert_ne in Hlk; [|done]. eapply Hnwf; done.
    + split_conj; try done.
      intros k o Hlk. destruct (decide (k = owner)) as [->|Hne].
      * rewrite lookup_insert_eq in Hlk. injection Hlk as <-. simpl.
        apply vals_in_dom_insert; [eapply Hnd; done | exact Hv].
      * rewrite lookup_insert_ne in Hlk; [|done]. eapply Hnd; done.
  - destruct (s.(gc_old) !! owner) as [oo|] eqn:Hoo in Hbody; [|contradiction].
    cbv zeta in Hbody. subst s'.
    set (rec := write_barrier_needed s owner v).
    assert (Howner_old : owner ∈ dom s.(gc_old)) by (apply elem_of_dom; eauto).
    assert (Hdom_eq : dom (<[owner := mkGcObj oo.(obj_kind) true oo.(obj_marked)
                                       (orb oo.(obj_remembered) rec) None
                                       (update_list idx v oo.(obj_fields))]> s.(gc_old)) =
                      dom s.(gc_old)).
    { rewrite dom_insert_L. set_solver. }
    destruct (Howf owner oo Hoo) as (Ho_old & Ho_mark & Ho_fwd & Ho_rem).
    constructor; unfold disjoint_gens, nursery_flags_wf, old_flags_wf,
      remset_subset_old, remset_complete, no_dangling;
      cbn [gc_nursery gc_old gc_remset gc_frames gc_poisoned]; try rewrite Hdom_eq; try done.
    + intros k o Hlk. destruct (decide (k = owner)) as [->|Hne].
      * rewrite lookup_insert_eq in Hlk. injection Hlk as <-.
        cbn [obj_old obj_marked obj_fwd obj_remembered].
        split_conj; try done.
        destruct rec; [split; [intros _; set_solver | intros _; apply orb_true_r]
                      | rewrite orb_false_r; exact Ho_rem].
      * rewrite lookup_insert_ne in Hlk; [|done].
        destruct (Howf k o Hlk) as (H1 & H2 & H3 & H4).
        split_conj; try done.
        destruct rec; [split; [intros H; set_solver | intros H; apply H4; set_solver] | exact H4].
    + destruct rec; set_solver.
    + intros k o w c Hlk Hw Hloc Hc.
      destruct (decide (k = owner)) as [->|Hne].
      * rewrite lookup_insert_eq in Hlk. injection Hlk as <-. simpl in Hw.
        unfold update_list in Hw.
        apply list_elem_of_lookup in Hw as [j Hj].
        destruct (decide (j = idx)) as [->|Hjne].
        -- assert (w = v) as ->.
           { destruct (decide (idx < length oo.(obj_fields)))%nat.
             - rewrite list_lookup_insert_eq in Hj; [injection Hj; done | done].
             - rewrite lookup_ge_None_2 in Hj; [discriminate | rewrite length_insert; lia]. }
           assert (Hrec_true : rec = true).
           { unfold rec, write_barrier_needed. rewrite Hoo Hloc.
             apply bool_decide_eq_true_2; done. }
           rewrite Hrec_true. set_solver.
        -- rewrite list_lookup_insert_ne in Hj; [|done].
           assert (w ∈ oo.(obj_fields)) by (eapply list_elem_of_lookup_2; eauto).
           assert (owner ∈ s.(gc_remset)) by (eapply Hrcomp; eauto).
           destruct rec; set_solver.
      * rewrite lookup_insert_ne in Hlk; [|done].
        assert (k ∈ s.(gc_remset)) by (eapply Hrcomp; eauto).
        destruct rec; set_solver.
    + split_conj; try done.
      intros k o Hlk. destruct (decide (k = owner)) as [->|Hne].
      * rewrite lookup_insert_eq in Hlk. injection Hlk as <-. simpl.
        apply vals_in_dom_insert; [eapply Hod; done | exact Hv].
      * rewrite lookup_insert_ne in Hlk; [|done]. eapply Hod; done.
Qed.

(* -------------------------------------------------------------------------- *)
(* Cheney Minor GC Relational Invariant & Forwarding Lemmas                   *)
(* -------------------------------------------------------------------------- *)

Definition loc_forwarded (old_dom : gset loc) (fwd : gmap loc loc) (l l' : loc) : Prop :=
  (l ∈ old_dom ∧ l' = l) ∨ fwd !! l = Some l'.

Definition val_forwarded (old_dom : gset loc) (fwd : gmap loc loc) (v v' : gc_val) : Prop :=
  match v, v' with
  | GVScalar n1, GVScalar n2 => n1 = n2
  | GVObj l1, GVObj l2 => loc_forwarded old_dom fwd l1 l2
  | GVFatHandle b1 o1 len1, GVFatHandle b2 o2 len2 =>
      loc_forwarded old_dom fwd b1 b2 ∧ o1 = o2 ∧ len1 = len2
  | _, _ => False
  end.

Definition vals_forwarded (old_dom : gset loc) (fwd : gmap loc loc)
    (vs vs' : list gc_val) : Prop :=
  Forall2 (val_forwarded old_dom fwd) vs vs'.

Definition frames_forwarded (old_dom : gset loc) (fwd : gmap loc loc)
    (fs fs' : list (list gc_val)) : Prop :=
  Forall2 (vals_forwarded old_dom fwd) fs fs'.

Definition fwd_ext (fwd1 fwd2 : gmap loc loc) : Prop :=
  forall l l', fwd1 !! l = Some l' -> fwd2 !! l = Some l'.

Definition wl_ext (wl1 wl2 : list loc) : Prop :=
  forall k x, wl1 !! k = Some x -> wl2 !! k = Some x.

Lemma wl_ext_refl wl : wl_ext wl wl.
Proof. intros k x H. exact H. Qed.

Lemma wl_ext_trans w1 w2 w3 : wl_ext w1 w2 -> wl_ext w2 w3 -> wl_ext w1 w3.
Proof. intros H1 H2 k x H. apply H2, H1; done. Qed.

Lemma wl_ext_app wl extra : wl_ext wl (wl ++ extra).
Proof.
  intros k x Hk. rewrite lookup_app_l; [exact Hk|].
  eapply lookup_lt_Some; eauto.
Qed.

Lemma fwd_ext_refl fwd : fwd_ext fwd fwd.
Proof. intros l l' H. exact H. Qed.

Lemma fwd_ext_trans f1 f2 f3 : fwd_ext f1 f2 -> fwd_ext f2 f3 -> fwd_ext f1 f3.
Proof. intros H1 H2 l l' H. apply H2, H1; done. Qed.

Lemma loc_forwarded_mono old_dom f1 f2 l l' :
  fwd_ext f1 f2 -> loc_forwarded old_dom f1 l l' -> loc_forwarded old_dom f2 l l'.
Proof.
  intros Hext [[Hold ->] | Hfwd]; [left; auto | right; apply Hext; done].
Qed.

Lemma val_forwarded_mono old_dom f1 f2 v v' :
  fwd_ext f1 f2 -> val_forwarded old_dom f1 v v' -> val_forwarded old_dom f2 v v'.
Proof.
  intros Hext Hv. destruct v, v'; simpl in *; try done.
  - eapply loc_forwarded_mono; eauto.
  - destruct Hv as (Hloc & Ho & Hlen). split_conj; try done. eapply loc_forwarded_mono; eauto.
Qed.

Lemma vals_forwarded_mono old_dom f1 f2 vs vs' :
  fwd_ext f1 f2 -> vals_forwarded old_dom f1 vs vs' -> vals_forwarded old_dom f2 vs vs'.
Proof.
  intros Hext Hvs. eapply Forall2_impl; [exact Hvs|]. intros a b. apply val_forwarded_mono; done.
Qed.

Lemma frames_forwarded_mono old_dom f1 f2 fs fs' :
  fwd_ext f1 f2 -> frames_forwarded old_dom f1 fs fs' -> frames_forwarded old_dom f2 fs fs'.
Proof.
  intros Hext Hfs. eapply Forall2_impl; [exact Hfs|]. intros a b. apply vals_forwarded_mono; done.
Qed.

Lemma loc_forwarded_phi old_dom fwd l l' :
  dom fwd ## old_dom ->
  loc_forwarded old_dom fwd l l' ->
  l' = minor_gc_phi fwd l.
Proof.
  intros Hdisj [[Hold ->] | Hfwd]; unfold minor_gc_phi.
  - destruct (fwd !! l) eqn:Hlk; [|reflexivity].
    exfalso. assert (l ∈ dom fwd) by (apply elem_of_dom; eauto). set_solver.
  - rewrite Hfwd. reflexivity.
Qed.

Lemma val_forwarded_map old_dom fwd v v' :
  dom fwd ## old_dom ->
  val_forwarded old_dom fwd v v' ->
  v' = map_val (minor_gc_phi fwd) v.
Proof.
  intros Hdisj Hv. destruct v, v'; simpl in *; try done; subst.
  - reflexivity.
  - f_equal. apply (loc_forwarded_phi old_dom); done.
  - destruct Hv as (Hloc & -> & ->). f_equal. apply (loc_forwarded_phi old_dom); done.
Qed.

Lemma vals_forwarded_map old_dom fwd vs vs' :
  dom fwd ## old_dom ->
  vals_forwarded old_dom fwd vs vs' ->
  vs' = map_vals (minor_gc_phi fwd) vs.
Proof.
  intros Hdisj Hvs. induction Hvs; simpl; [reflexivity|].
  f_equal; [apply (val_forwarded_map old_dom); done | exact IHHvs].
Qed.

Lemma frames_forwarded_map old_dom fwd fs fs' :
  dom fwd ## old_dom ->
  frames_forwarded old_dom fwd fs fs' ->
  fs' = map_frames (minor_gc_phi fwd) fs.
Proof.
  intros Hdisj Hfs. induction Hfs; simpl; [reflexivity|].
  f_equal; [apply (vals_forwarded_map old_dom); done | exact IHHfs].
Qed.

Record cheney_inv (s : gc_state) (st : cheney_state) : Prop := mkCheneyInv {
  ci_nurs_dom : dom st.(ch_nursery) = dom s.(gc_nursery);
  ci_disjoint : dom st.(ch_nursery) ## dom st.(ch_old);
  ci_old_sub  : dom s.(gc_old) ⊆ dom st.(ch_old);
  ci_fwd_dom  : dom st.(ch_fwd) ⊆ dom s.(gc_nursery);
  ci_fwd_cod  : forall l l', st.(ch_fwd) !! l = Some l' ->
                  l' ∈ dom st.(ch_old) ∧ l' ∉ dom s.(gc_old);
  ci_fwd_inj  : forall l1 l2 l',
                  st.(ch_fwd) !! l1 = Some l' ->
                  st.(ch_fwd) !! l2 = Some l' -> l1 = l2;
  ci_old_exact : forall l', l' ∈ dom st.(ch_old) ->
                  l' ∈ dom s.(gc_old) ∨ exists l, st.(ch_fwd) !! l = Some l';
  ci_nurs_rel : forall l o0,
                  s.(gc_nursery) !! l = Some o0 ->
                  st.(ch_nursery) !! l =
                    Some (mkGcObj o0.(obj_kind) false false false (st.(ch_fwd) !! l) o0.(obj_fields));
  ci_wl_nodup : NoDup st.(ch_worklist);
  ci_scan_le  : (st.(ch_scan) <= length st.(ch_worklist))%nat;
  ci_wl_fwd   : forall l', l' ∈ st.(ch_worklist) <-> exists l, st.(ch_fwd) !! l = Some l';
  ci_promoted : forall l l' o0,
                  st.(ch_fwd) !! l = Some l' ->
                  s.(gc_nursery) !! l = Some o0 ->
                  exists o',
                    st.(ch_old) !! l' = Some o' ∧
                    o'.(obj_kind) = o0.(obj_kind) ∧
                    o'.(obj_old) = true ∧
                    o'.(obj_marked) = false ∧
                    o'.(obj_fwd) = None ∧
                    (forall k, st.(ch_worklist) !! k = Some l' ->
                      if decide (k < st.(ch_scan))%nat then
                        vals_forwarded (dom s.(gc_old)) st.(ch_fwd) o0.(obj_fields) o'.(obj_fields)
                      else
                        o'.(obj_fields) = o0.(obj_fields));
  ci_orig_old : forall l o0,
                  s.(gc_old) !! l = Some o0 ->
                  exists o',
                    st.(ch_old) !! l = Some o' ∧
                    o'.(obj_kind) = o0.(obj_kind) ∧
                    o'.(obj_old) = true ∧
                    o'.(obj_marked) = false ∧
                    o'.(obj_fwd) = None ∧
                    (o'.(obj_fields) = o0.(obj_fields) ∨
                     vals_forwarded (dom s.(gc_old)) st.(ch_fwd) o0.(obj_fields) o'.(obj_fields));
}.

Lemma cheney_inv_init s :
  gc_wf s ->
  cheney_inv s (mkCheney s.(gc_nursery) s.(gc_old) ∅ [] 0).
Proof.
  intros Hwf. destruct Hwf as [Hdisj Hnwf Howf _ _ _].
  constructor; cbn [ch_nursery ch_old ch_fwd ch_worklist ch_scan].
  - reflexivity.
  - exact Hdisj.
  - reflexivity.
  - set_solver.
  - intros l l' H. rewrite lookup_empty in H. discriminate.
  - intros l1 l2 l' H. rewrite lookup_empty in H. discriminate.
  - intros l' H. left; done.
  - intros l o0 H. rewrite lookup_empty.
    destruct (Hnwf l o0 H) as (H1 & H2 & H3 & H4).
    destruct o0; simpl in *; subst; exact H.
  - constructor.
  - simpl; lia.
  - intros l'. split; [intros H; inversion H | intros [l H]; rewrite lookup_empty in H; discriminate].
  - intros l l' o0 H. rewrite lookup_empty in H. discriminate.
  - intros l o0 H. exists o0. destruct (Howf l o0 H) as (H1 & H2 & H3 & _).
    split_conj; try done. left; reflexivity.
Qed.

Lemma val_forwarded_in_old s st v v' :
  cheney_inv s st ->
  val_forwarded (dom s.(gc_old)) st.(ch_fwd) v v' ->
  val_in_dom (dom st.(ch_old)) v'.
Proof.
  intros Hinv Hv.
  destruct v as [n1 | l1 | b1 o1 len1], v' as [n2 | l2 | b2 o2 len2]; simpl in *; try done.
  - destruct Hv as [[Hold ->] | Hfwd].
    + apply (ci_old_sub s st Hinv); done.
    + apply (ci_fwd_cod s st Hinv l1 l2 Hfwd).
  - destruct Hv as ([[Hold ->] | Hfwd] & _ & _).
    + apply (ci_old_sub s st Hinv); done.
    + apply (ci_fwd_cod s st Hinv b1 b2 Hfwd).
Qed.

Lemma vals_forwarded_in_old s st vs vs' :
  cheney_inv s st ->
  vals_forwarded (dom s.(gc_old)) st.(ch_fwd) vs vs' ->
  vals_in_dom (dom st.(ch_old)) vs'.
Proof.
  intros Hinv Hvs. induction Hvs; constructor; [eapply val_forwarded_in_old; eauto | exact IHHvs].
Qed.

Lemma frames_forwarded_in_old s st fs fs' :
  cheney_inv s st ->
  frames_forwarded (dom s.(gc_old)) st.(ch_fwd) fs fs' ->
  frames_in_dom (dom st.(ch_old)) fs'.
Proof.
  intros Hinv Hfs. induction Hfs; constructor; [eapply vals_forwarded_in_old; eauto | exact IHHfs].
Qed.

Lemma forward_loc_spec s st l st' l' :
  gc_wf s ->
  cheney_inv s st ->
  l ∈ dom s.(gc_nursery) ∪ dom s.(gc_old) ->
  forward_loc st l = (st', l') ->
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  wl_ext st.(ch_worklist) st'.(ch_worklist) ∧
  st'.(ch_scan) = st.(ch_scan) ∧
  loc_forwarded (dom s.(gc_old)) st'.(ch_fwd) l l' ∧
  (forall k o0 o', s.(gc_old) !! k = Some o0 -> st.(ch_old) !! k = Some o' ->
     st'.(ch_old) !! k = Some o').
Proof.
  intros Hwf Hinv Hlive Heq.
  unfold forward_loc in Heq.
  destruct (st.(ch_nursery) !! l) as [src|] eqn:Hns.
  - assert (Hl_nurs : l ∈ dom s.(gc_nursery)).
    { rewrite -(ci_nurs_dom s st Hinv). apply elem_of_dom; eauto. }
    apply elem_of_dom in Hl_nurs as [o0 Ho0].
    pose proof (ci_nurs_rel s st Hinv l o0 Ho0) as Hrel.
    rewrite Hns in Hrel. injection Hrel as ->. simpl in Heq.
    destruct (st.(ch_fwd) !! l) as [dst|] eqn:Hfwd.
    + injection Heq as <- <-.
      split_conj; try done; [apply fwd_ext_refl | apply wl_ext_refl | right; done].
    + injection Heq as <- <-.
      set (dst := fresh_loc (dom st.(ch_nursery) ∪ dom st.(ch_old))).
      pose proof (fresh_loc_not_in (dom st.(ch_nursery) ∪ dom st.(ch_old))) as Hdst_fresh.
      assert (Hdst_not_nurs : dst ∉ dom st.(ch_nursery)) by set_solver.
      assert (Hdst_not_old : dst ∉ dom st.(ch_old)) by set_solver.
      assert (Hdst_not_orig : dst ∉ dom s.(gc_old)).
      { pose proof (ci_old_sub s st Hinv). set_solver. }
      assert (Hdst_not_wl : dst ∉ st.(ch_worklist)).
      { intros Hin. apply (ci_wl_fwd s st Hinv) in Hin as [lx Hlx].
        pose proof (ci_fwd_cod s st Hinv lx dst Hlx). set_solver. }
      assert (Hext : fwd_ext st.(ch_fwd) (<[l := dst]> st.(ch_fwd))).
      { intros x y Hxy. destruct (decide (x = l)) as [->|Hne]; [congruence | rewrite lookup_insert_ne //]. }
      assert (Hinv' : cheney_inv s
                        (mkCheney
                           (<[l := mkGcObj o0.(obj_kind) false false false (Some dst) o0.(obj_fields)]> st.(ch_nursery))
                           (<[dst := mkGcObj o0.(obj_kind) true false false None o0.(obj_fields)]> st.(ch_old))
                           (<[l := dst]> st.(ch_fwd))
                           (st.(ch_worklist) ++ [dst])
                           st.(ch_scan))).
      { constructor; cbn [ch_nursery ch_old ch_fwd ch_worklist ch_scan].
        - rewrite dom_insert_L (ci_nurs_dom s st Hinv).
          assert (l ∈ dom s.(gc_nursery)) by (apply elem_of_dom; eauto). set_solver.
        - rewrite !dom_insert_L.
          pose proof (ci_disjoint s st Hinv).
          assert (l ∈ dom st.(ch_nursery)) by (apply elem_of_dom; eauto). set_solver.
        - rewrite dom_insert_L. pose proof (ci_old_sub s st Hinv). set_solver.
        - rewrite dom_insert_L. pose proof (ci_fwd_dom s st Hinv).
          assert (l ∈ dom s.(gc_nursery)) by (apply elem_of_dom; eauto). set_solver.
        - intros x y Hxy. rewrite dom_insert_L.
          destruct (decide (x = l)) as [->|Hne].
          + rewrite lookup_insert_eq in Hxy. injection Hxy as <-. split; set_solver.
          + rewrite lookup_insert_ne in Hxy; [|done].
            destruct (ci_fwd_cod s st Hinv x y Hxy). split; set_solver.
        - intros x1 x2 y H1 H2.
          destruct (decide (x1 = l)) as [->|H1ne], (decide (x2 = l)) as [->|H2ne].
          + reflexivity.
          + rewrite lookup_insert_eq in H1. injection H1 as <-.
            rewrite lookup_insert_ne in H2; [|done].
            destruct (ci_fwd_cod s st Hinv x2 dst H2). contradiction.
          + rewrite lookup_insert_ne in H1; [|done].
            rewrite lookup_insert_eq in H2. injection H2 as <-.
            destruct (ci_fwd_cod s st Hinv x1 dst H1). contradiction.
          + rewrite lookup_insert_ne in H1; [|done].
            rewrite lookup_insert_ne in H2; [|done].
            eapply (ci_fwd_inj s st Hinv); eauto.
        - intros y Hy. rewrite dom_insert_L in Hy.
          apply elem_of_union in Hy as [Hy|Hy].
          + apply elem_of_singleton in Hy as ->. right. exists l. rewrite lookup_insert_eq //.
          + destruct (ci_old_exact s st Hinv y Hy) as [Ho | [x Hx]]; [left; done | right; exists x; apply Hext; done].
        - intros x ox Hx. destruct (decide (x = l)) as [->|Hne].
          + rewrite Ho0 in Hx. injection Hx as <-. rewrite !lookup_insert_eq //.
          + rewrite !lookup_insert_ne //. apply (ci_nurs_rel s st Hinv); done.
        - apply NoDup_app. split_conj.
          + apply (ci_wl_nodup s st Hinv).
          + intros x Hx Hsing. apply list_elem_of_singleton in Hsing as ->. contradiction.
          + apply NoDup_singleton.
        - rewrite length_app. simpl. pose proof (ci_scan_le s st Hinv). lia.
        - intros y. rewrite elem_of_app list_elem_of_singleton. split.
          + intros [Hin | ->].
            * apply (ci_wl_fwd s st Hinv) in Hin as [x Hx]. exists x. apply Hext; done.
            * exists l. rewrite lookup_insert_eq //.
          + intros [x Hx]. destruct (decide (x = l)) as [->|Hne].
            * rewrite lookup_insert_eq in Hx. injection Hx as <-. right; reflexivity.
            * rewrite lookup_insert_ne in Hx; [|done]. left. apply (ci_wl_fwd s st Hinv). eauto.
        - intros x y ox Hxy Hox.
          destruct (decide (x = l)) as [->|Hne].
          + rewrite lookup_insert_eq in Hxy. injection Hxy as <-.
            rewrite Ho0 in Hox. injection Hox as <-.
            eexists. rewrite lookup_insert_eq. split_conj; try done.
            intros k Hk.
            destruct (decide (k < length st.(ch_worklist)))%nat as [Hlt|Hge].
            * rewrite lookup_app_l in Hk; [|done].
              exfalso. apply Hdst_not_wl. eapply list_elem_of_lookup_2; eauto.
            * destruct (decide (k < st.(ch_scan)))%nat; [pose proof (ci_scan_le s st Hinv); lia | reflexivity].
          + rewrite lookup_insert_ne in Hxy; [|done].
            assert (Hy_ne : y ≠ dst).
            { intros ->. destruct (ci_fwd_cod s st Hinv x dst Hxy). contradiction. }
            destruct (ci_promoted s st Hinv x y ox Hxy Hox) as (o' & Ho' & H1 & H2 & H3 & H4 & H5).
            exists o'. rewrite lookup_insert_ne //. split_conj; try done.
            intros k Hk.
            destruct (decide (k < length st.(ch_worklist)))%nat as [Hlt|Hge].
            * rewrite lookup_app_l in Hk; [|done].
              specialize (H5 k Hk).
              destruct (decide (k < st.(ch_scan)))%nat; [eapply vals_forwarded_mono; eauto | done].
            * rewrite lookup_app_r in Hk; [|lia].
              destruct (k - length st.(ch_worklist))%nat; simpl in Hk; [injection Hk; congruence | discriminate].
        - intros k ok Hk.
          assert (Hk_ne : k ≠ dst) by (intros ->; apply Hdst_not_orig; apply elem_of_dom; eauto).
          destruct (ci_orig_old s st Hinv k ok Hk) as (o' & Ho' & H1 & H2 & H3 & H4 & H5).
          exists o'. rewrite lookup_insert_ne //. split_conj; try done.
          destruct H5 as [Heqf | Hvf]; [left; done | right; eapply vals_forwarded_mono; eauto]. }
      split_conj; try done.
      * simpl. apply wl_ext_app.
      * right. simpl. rewrite lookup_insert_eq //.
      * intros k ok o' Hok Ho'. simpl.
        assert (k ≠ dst) by (intros ->; apply Hdst_not_orig; apply elem_of_dom; eauto).
        rewrite lookup_insert_ne //.
  - injection Heq as <- <-.
    assert (Hl_old : l ∈ dom s.(gc_old)).
    { assert (l ∉ dom s.(gc_nursery)) by (rewrite -(ci_nurs_dom s st Hinv); apply not_elem_of_dom; done).
      set_solver. }
    split_conj; try done; [apply fwd_ext_refl | apply wl_ext_refl | left; auto].
Qed.

Lemma forward_val_spec s st v st' v' :
  gc_wf s ->
  cheney_inv s st ->
  val_in_heap s v ->
  forward_val st v = (st', v') ->
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  wl_ext st.(ch_worklist) st'.(ch_worklist) ∧
  st'.(ch_scan) = st.(ch_scan) ∧
  val_forwarded (dom s.(gc_old)) st'.(ch_fwd) v v' ∧
  (forall k o0 o', s.(gc_old) !! k = Some o0 -> st.(ch_old) !! k = Some o' ->
     st'.(ch_old) !! k = Some o').
Proof.
  intros Hwf Hinv Hv Heq.
  destruct v as [n | l | base off len]; simpl in Heq.
  - injection Heq as <- <-. split_conj; try done; [apply fwd_ext_refl | apply wl_ext_refl].
  - destruct (forward_loc st l) as [st1 l1] eqn:Hfl. injection Heq as <- <-.
    destruct (forward_loc_spec s st l st1 l1 Hwf Hinv Hv Hfl) as (H1 & H2 & Hw & H3 & H4 & H5).
    split_conj; done.
  - destruct (forward_loc st base) as [st1 b1] eqn:Hfl. injection Heq as <- <-.
    destruct (forward_loc_spec s st base st1 b1 Hwf Hinv Hv Hfl) as (H1 & H2 & Hw & H3 & H4 & H5).
    split_conj; done.
Qed.

Lemma forward_vals_spec s st vs st' vs' :
  gc_wf s ->
  cheney_inv s st ->
  vals_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) vs ->
  forward_vals st vs = (st', vs') ->
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  wl_ext st.(ch_worklist) st'.(ch_worklist) ∧
  st'.(ch_scan) = st.(ch_scan) ∧
  vals_forwarded (dom s.(gc_old)) st'.(ch_fwd) vs vs' ∧
  (forall k o0 o', s.(gc_old) !! k = Some o0 -> st.(ch_old) !! k = Some o' ->
     st'.(ch_old) !! k = Some o').
Proof.
  revert st st' vs'.
  induction vs as [|v rest IH]; intros st st' vs' Hwf Hinv Hvs Heq; simpl in Heq.
  - injection Heq as <- <-. split_conj; try done; [apply fwd_ext_refl | apply wl_ext_refl | constructor].
  - inversion Hvs; subst.
    destruct (forward_val st v) as [st1 v1] eqn:Hfv.
    destruct (forward_vals st1 rest) as [st2 rest1] eqn:Hfvs.
    injection Heq as <- <-.
    destruct (forward_val_spec s st v st1 v1 Hwf Hinv ltac:(done) Hfv)
      as (Hinv1 & Hext1 & Hwl1 & Hsc1 & Hvf1 & Hold1).
    destruct (IH st1 st2 rest1 Hwf Hinv1 ltac:(done) Hfvs)
      as (Hinv2 & Hext2 & Hwl2 & Hsc2 & Hvf2 & Hold2).
    split_conj; try done.
    + eapply fwd_ext_trans; eauto.
    + eapply wl_ext_trans; eauto.
    + congruence.
    + constructor; [eapply val_forwarded_mono; eauto | done].
    + intros k o0 o' Hk Ho'. apply (Hold2 k o0 o' Hk), (Hold1 k o0 o' Hk Ho').
Qed.

Lemma forward_frames_spec s st fs st' fs' :
  gc_wf s ->
  cheney_inv s st ->
  frames_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) fs ->
  forward_frames st fs = (st', fs') ->
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  st'.(ch_scan) = st.(ch_scan) ∧
  frames_forwarded (dom s.(gc_old)) st'.(ch_fwd) fs fs' ∧
  (forall k o0 o', s.(gc_old) !! k = Some o0 -> st.(ch_old) !! k = Some o' ->
     st'.(ch_old) !! k = Some o').
Proof.
  revert st st' fs'.
  induction fs as [|fr rest IH]; intros st st' fs' Hwf Hinv Hfs Heq; simpl in Heq.
  - injection Heq as <- <-. split_conj; try done; [apply fwd_ext_refl | constructor].
  - inversion Hfs; subst.
    destruct (forward_vals st fr) as [st1 fr1] eqn:Hf1.
    destruct (forward_frames st1 rest) as [st2 rest1] eqn:Hf2.
    injection Heq as <- <-.
    destruct (forward_vals_spec s st fr st1 fr1 Hwf Hinv ltac:(done) Hf1)
      as (Hinv1 & Hext1 & _ & Hsc1 & Hvf1 & Hold1).
    destruct (IH st1 st2 rest1 Hwf Hinv1 ltac:(done) Hf2)
      as (Hinv2 & Hext2 & Hsc2 & Hvf2 & Hold2).
    split_conj; try done.
    + eapply fwd_ext_trans; eauto.
    + congruence.
    + constructor; [eapply vals_forwarded_mono; eauto | done].
    + intros k o0 o' Hk Ho'. apply (Hold2 k o0 o' Hk), (Hold1 k o0 o' Hk Ho').
Qed.

(* -------------------------------------------------------------------------- *)
(* Remembered-Set Scanning & Cheney Worklist Loop                             *)
(* -------------------------------------------------------------------------- *)

Definition old_scanned (s : gc_state) (st : cheney_state) (l : loc) : Prop :=
  forall o0, s.(gc_old) !! l = Some o0 ->
    exists o', st.(ch_old) !! l = Some o' ∧
      vals_forwarded (dom s.(gc_old)) st.(ch_fwd) o0.(obj_fields) o'.(obj_fields).

Lemma scan_remset_one_spec s st l :
  gc_wf s ->
  cheney_inv s st ->
  (exists o0 o_cur, s.(gc_old) !! l = Some o0 ∧ st.(ch_old) !! l = Some o_cur ∧
                    o_cur.(obj_fields) = o0.(obj_fields)) ->
  let st' := scan_remset_one st l in
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  st'.(ch_scan) = st.(ch_scan) ∧
  old_scanned s st' l ∧
  (forall k, k ≠ l -> old_scanned s st k -> old_scanned s st' k) ∧
  (forall k o0 o', k ≠ l -> s.(gc_old) !! k = Some o0 -> st.(ch_old) !! k = Some o' ->
     st'.(ch_old) !! k = Some o').
Proof.
  intros Hwf Hinv (o0 & o_cur & Ho0 & Ho_cur & Heqf).
  destruct (ci_orig_old s st Hinv l o0 Ho0) as (o_c2 & Ho_c2 & Hk & Ho & Hm & Hfw & _).
  rewrite Ho_cur in Ho_c2. injection Ho_c2 as <-.
  unfold scan_remset_one. rewrite Ho_cur.
  destruct (forward_vals st o_cur.(obj_fields)) as [st1 fields'] eqn:Hfv.
  assert (Hvals_dom : vals_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) o_cur.(obj_fields)).
  { rewrite Heqf. apply (proj2 (proj2 (wf_no_dangle s Hwf)) l o0 Ho0). }
  destruct (forward_vals_spec s st o_cur.(obj_fields) st1 fields' Hwf Hinv Hvals_dom Hfv)
    as (Hinv1 & Hext1 & _ & Hsc1 & Hvf1 & Hold1).
  assert (Hl_in_st1 : l ∈ dom st1.(ch_old)).
  { apply (ci_old_sub s st1 Hinv1). apply elem_of_dom; eauto. }
  assert (Hdom_eq : dom (<[l := mkGcObj o_cur.(obj_kind) true false false None fields']> st1.(ch_old)) =
                    dom st1.(ch_old)).
  { rewrite dom_insert_L. set_solver. }
  assert (Hinv' : cheney_inv s
                    (mkCheney st1.(ch_nursery)
                              (<[l := mkGcObj o_cur.(obj_kind) true false false None fields']> st1.(ch_old))
                              st1.(ch_fwd) st1.(ch_worklist) st1.(ch_scan))).
  { constructor; cbn [ch_nursery ch_old ch_fwd ch_worklist ch_scan]; try rewrite Hdom_eq; try apply Hinv1.
    - intros x y ox Hxy Hox.
      assert (Hy_ne : y ≠ l).
      { intros ->. destruct (ci_fwd_cod s st1 Hinv1 x l Hxy).
        apply H0. apply elem_of_dom; eauto. }
      destruct (ci_promoted s st1 Hinv1 x y ox Hxy Hox) as (op & Hop & Hp1 & Hp2 & Hp3 & Hp4 & Hp5).
      exists op. rewrite lookup_insert_ne; [|done]. split_conj; done.
    - intros k ok Hk0. destruct (decide (k = l)) as [->|Hne].
      + rewrite Ho0 in Hk0. injection Hk0 as <-.
        eexists. rewrite lookup_insert_eq. split_conj; try done.
        right. simpl. rewrite -Heqf. exact Hvf1.
      + destruct (ci_orig_old s st1 Hinv1 k ok Hk0) as (op & Hop & Hp1 & Hp2 & Hp3 & Hp4 & Hp5).
        exists op. rewrite lookup_insert_ne; [|done]. split_conj; done. }
  split_conj; try done.
  - intros ok Hk0. rewrite Ho0 in Hk0. injection Hk0 as <-.
    eexists. simpl. rewrite lookup_insert_eq. split; [reflexivity|].
    simpl. rewrite -Heqf. exact Hvf1.
  - intros k Hne Hsc ok Hk0.
    destruct (Hsc ok Hk0) as (op & Hop & Hvf).
    exists op. simpl. rewrite lookup_insert_ne //.
    split; [apply (Hold1 k ok op Hk0 Hop) | eapply vals_forwarded_mono; eauto].
  - intros k ok op Hne Hk0 Hop. simpl. rewrite lookup_insert_ne //.
    apply (Hold1 k ok op Hk0 Hop).
Qed.

Lemma scan_remset_list_spec s st ls :
  gc_wf s ->
  cheney_inv s st ->
  NoDup ls ->
  (forall l, l ∈ ls -> exists o0 o_cur, s.(gc_old) !! l = Some o0 ∧ st.(ch_old) !! l = Some o_cur ∧
                                        o_cur.(obj_fields) = o0.(obj_fields)) ->
  let st' := scan_remset_list st ls in
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  st'.(ch_scan) = st.(ch_scan) ∧
  (forall l, l ∈ ls -> old_scanned s st' l) ∧
  (forall k, k ∉ ls -> old_scanned s st k -> old_scanned s st' k).
Proof.
  revert st. induction ls as [|l rest IH]; intros st Hwf Hinv Hnd Hunsc; simpl.
  - split_conj; try done; [apply fwd_ext_refl | intros l H; inversion H].
  - inversion Hnd as [|? ? Hl_notin Hnd_rest]; subst.
    assert (Hl_unsc : exists o0 o_cur, s.(gc_old) !! l = Some o0 ∧ st.(ch_old) !! l = Some o_cur ∧
                                       o_cur.(obj_fields) = o0.(obj_fields)).
    { apply Hunsc. constructor. }
    destruct (scan_remset_one_spec s st l Hwf Hinv Hl_unsc)
      as (Hinv1 & Hext1 & Hsc1 & Hscanned_l & Hpres_sc & Hpres_old).
    set (st1 := scan_remset_one st l) in *.
    assert (Hrest_unsc : forall k, k ∈ rest -> exists o0 o_cur, s.(gc_old) !! k = Some o0 ∧
                                                 st1.(ch_old) !! k = Some o_cur ∧
                                                 o_cur.(obj_fields) = o0.(obj_fields)).
    { intros k Hk.
      assert (Hk_ne : k ≠ l) by (intros ->; contradiction).
      destruct (Hunsc k (list_elem_of_further _ _ _ Hk)) as (o0 & o_cur & Ho0 & Ho_cur & Heqf).
      exists o0, o_cur. split_conj; try done.
      apply (Hpres_old k o0 o_cur Hk_ne Ho0 Ho_cur). }
    destruct (IH st1 Hwf Hinv1 Hnd_rest Hrest_unsc)
      as (Hinv2 & Hext2 & Hsc2 & Hscanned_rest & Hpres_rest).
    split_conj; try done.
    + eapply fwd_ext_trans; eauto.
    + congruence.
    + intros x Hx. apply elem_of_cons in Hx as [-> | Hx].
      * apply Hpres_rest; [done | exact Hscanned_l].
      * apply Hscanned_rest; done.
    + intros k Hkn Hsc.
      assert (Hk_ne : k ≠ l) by set_solver.
      assert (Hk_nrest : k ∉ rest) by set_solver.
      apply Hpres_rest; [done | apply Hpres_sc; done].
Qed.

Lemma unscanned_non_remset_old_scanned s st l :
  gc_wf s ->
  cheney_inv s st ->
  l ∉ s.(gc_remset) ->
  old_scanned s st l.
Proof.
  intros Hwf Hinv Hnrem o0 Ho0.
  destruct (ci_orig_old s st Hinv l o0 Ho0) as (o' & Ho' & _ & _ & _ & _ & [Heqf | Hvf]).
  - exists o'. split; [exact Ho'|]. rewrite Heqf.
    pose proof (proj2 (proj2 (wf_no_dangle s Hwf)) l o0 Ho0) as Hdom.
    apply Forall2_same_length_lookup. split; [reflexivity|].
    intros i v1 v2 Hv1 Hv2. rewrite Hv1 in Hv2. injection Hv2 as <-.
    assert (Hvin : v1 ∈ o0.(obj_fields)) by (eapply list_elem_of_lookup_2; eauto).
    pose proof (vals_in_dom_elem _ _ _ Hdom Hvin) as Hvd.
    destruct v1 as [n | c | b off len]; unfold val_in_dom in Hvd; simpl in *; try reflexivity.
    + left; split; [|reflexivity].
      apply elem_of_union in Hvd as [Hcn | Hco]; [|done].
      exfalso. apply Hnrem. eapply (wf_rem_comp s Hwf); eauto.
    + split_conj; try reflexivity. left; split; [|reflexivity].
      apply elem_of_union in Hvd as [Hbn | Hbo]; [|done].
      exfalso. apply Hnrem. eapply (wf_rem_comp s Hwf); eauto.
  - exists o'. split; done.
Qed.

Lemma nodup_size_list_to_set (ls : list loc) :
  NoDup ls -> size (list_to_set (C := gset loc) ls) = length ls.
Proof.
  induction ls as [|x xs IH]; intros Hnd; simpl.
  - reflexivity.
  - inversion Hnd as [|? ? Hnot Hnd']; subst.
    rewrite size_union; [rewrite size_singleton IH // |].
    intros y Hy1 Hy2. apply elem_of_singleton in Hy1 as ->.
    apply elem_of_list_to_set in Hy2. contradiction.
Qed.

Lemma size_set_map_le_loc (f : loc -> loc) (X : gset loc) :
  (size (set_map (D := gset loc) f X) <= size X)%nat.
Proof.
  induction X as [|x X Hnot IH] using set_ind_L.
  - rewrite set_map_empty !size_empty. lia.
  - rewrite set_map_union_L set_map_singleton_L.
    rewrite (size_union {[x]} X); [|set_solver].
    rewrite size_singleton.
    destruct (decide (f x ∈ set_map (D := gset loc) f X)) as [Hin|Hnin].
    + assert ({[f x]} ∪ set_map (D := gset loc) f X = set_map (D := gset loc) f X) as -> by set_solver.
      lia.
    + rewrite size_union; [rewrite size_singleton; lia | set_solver].
Qed.

Lemma cheney_worklist_len_le_nursery s st :
  cheney_inv s st ->
  (length st.(ch_worklist) <= size s.(gc_nursery))%nat.
Proof.
  intros Hinv.
  assert (Hsub : list_to_set (C := gset loc) st.(ch_worklist) ⊆
                 set_map (D := gset loc) (minor_gc_phi st.(ch_fwd)) (dom st.(ch_fwd))).
  { intros y Hy. apply elem_of_list_to_set in Hy.
    apply (ci_wl_fwd s st Hinv) in Hy as [x Hx].
    apply elem_of_map. exists x. split.
    - unfold minor_gc_phi. rewrite Hx. reflexivity.
    - apply elem_of_dom; eauto. }
  pose proof (nodup_size_list_to_set st.(ch_worklist) (ci_wl_nodup s st Hinv)) as Hlen.
  pose proof (subseteq_size _ _ Hsub) as Hsz1.
  pose proof (size_set_map_le_loc (minor_gc_phi st.(ch_fwd)) (dom st.(ch_fwd))) as Hsz2.
  pose proof (subseteq_size _ _ (ci_fwd_dom s st Hinv)) as Hsz3.
  rewrite !size_dom in Hsz2, Hsz3. lia.
Qed.

Lemma cheney_step_once_spec s st :
  gc_wf s ->
  cheney_inv s st ->
  (st.(ch_scan) < length st.(ch_worklist))%nat ->
  (forall k, old_scanned s st k) ->
  let st' := cheney_step_once st in
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  st'.(ch_scan) = S st.(ch_scan) ∧
  (forall k, old_scanned s st' k).
Proof.
  intros Hwf Hinv Hlt Hall_old.
  destruct (lookup_lt_is_Some_2 st.(ch_worklist) st.(ch_scan) Hlt) as [cur Hcur].
  assert (Hcur_in : cur ∈ st.(ch_worklist)) by (eapply list_elem_of_lookup_2; eauto).
  destruct (proj1 (ci_wl_fwd s st Hinv cur) Hcur_in) as [src_l Hsrc_fwd].
  assert (Hsrc_dom : src_l ∈ dom s.(gc_nursery)) by (apply (ci_fwd_dom s st Hinv); apply elem_of_dom; eauto).
  apply elem_of_dom in Hsrc_dom as [o0 Ho0].
  destruct (ci_promoted s st Hinv src_l cur o0 Hsrc_fwd Ho0)
    as (o_cur & Ho_cur & Hkind & Hold_f & Hmark_f & Hfwd_f & Hfields_rel).
  pose proof (Hfields_rel st.(ch_scan) Hcur) as Hcur_fields.
  rewrite decide_False in Hcur_fields; [|lia].
  unfold cheney_step_once. rewrite Hcur Ho_cur.
  destruct (forward_vals st o_cur.(obj_fields)) as [st1 fields'] eqn:Hfv.
  assert (Hvals_dom : vals_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) o_cur.(obj_fields)).
  { rewrite Hcur_fields. apply (proj1 (proj2 (wf_no_dangle s Hwf)) src_l o0 Ho0). }
  destruct (forward_vals_spec s st o_cur.(obj_fields) st1 fields' Hwf Hinv Hvals_dom Hfv)
    as (Hinv1 & Hext1 & Hwl1 & Hsc1 & Hvf1 & Hold1).
  assert (Hcur_in_st1 : cur ∈ dom st1.(ch_old)).
  { apply (ci_fwd_cod s st1 Hinv1 src_l cur (Hext1 _ _ Hsrc_fwd)). }
  assert (Hdom_eq : dom (<[cur := mkGcObj o_cur.(obj_kind) true false false None fields']> st1.(ch_old)) =
                    dom st1.(ch_old)).
  { rewrite dom_insert_L. set_solver. }
  assert (Hwl_cur1 : st1.(ch_worklist) !! st.(ch_scan) = Some cur) by (apply Hwl1; exact Hcur).
  assert (Hlt1 : (st1.(ch_scan) < length st1.(ch_worklist))%nat).
  { rewrite Hsc1. eapply lookup_lt_Some; eauto. }
  assert (Hcur_not_orig : cur ∉ dom s.(gc_old)).
  { apply (ci_fwd_cod s st1 Hinv1 src_l cur (Hext1 _ _ Hsrc_fwd)). }
  assert (Hinv' : cheney_inv s
                    (mkCheney st1.(ch_nursery)
                              (<[cur := mkGcObj o_cur.(obj_kind) true false false None fields']> st1.(ch_old))
                              st1.(ch_fwd) st1.(ch_worklist) (S st1.(ch_scan)))).
  { constructor; cbn [ch_nursery ch_old ch_fwd ch_worklist ch_scan]; try rewrite Hdom_eq; try apply Hinv1.
    - lia.
    - intros x y ox Hxy Hox.
      destruct (decide (y = cur)) as [->|Hy_ne].
      + assert (x = src_l) as ->.
        { eapply (ci_fwd_inj s st1 Hinv1); [exact Hxy | apply Hext1; exact Hsrc_fwd]. }
        rewrite Ho0 in Hox. injection Hox as <-.
        eexists. rewrite lookup_insert_eq. split_conj; try done.
        intros k Hk.
        assert (k = st.(ch_scan)) as ->.
        { eapply NoDup_lookup; [apply (ci_wl_nodup s st1 Hinv1) | exact Hk | exact Hwl_cur1]. }
        rewrite Hsc1. rewrite decide_True; [|lia].
        simpl. rewrite -Hcur_fields. exact Hvf1.
      + destruct (ci_promoted s st1 Hinv1 x y ox Hxy Hox) as (op & Hop & Hp1 & Hp2 & Hp3 & Hp4 & Hp5).
        exists op. rewrite lookup_insert_ne //. split_conj; try done.
        intros k Hk.
        assert (Hk_ne : k ≠ st1.(ch_scan)).
        { intros ->. rewrite Hsc1 Hwl_cur1 in Hk. injection Hk; congruence. }
        specialize (Hp5 k Hk).
        destruct (decide (k < S st1.(ch_scan)))%nat as [HltS|HgeS],
                 (decide (k < st1.(ch_scan)))%nat as [Hlt0|Hge0]; try lia; done.
    - intros k ok Hk0.
      assert (Hk_ne : k ≠ cur) by (intros ->; apply Hcur_not_orig; apply elem_of_dom; eauto).
      destruct (ci_orig_old s st1 Hinv1 k ok Hk0) as (op & Hop & Hp1 & Hp2 & Hp3 & Hp4 & Hp5).
      exists op. rewrite lookup_insert_ne; [|done]. split_conj; done. }
  split_conj; try done; simpl.
  - congruence.
  - intros k ok Hk0.
    assert (Hk_ne : k ≠ cur) by (intros ->; apply Hcur_not_orig; apply elem_of_dom; eauto).
    destruct (Hall_old k ok Hk0) as (op & Hop & Hvf).
    exists op. rewrite lookup_insert_ne //.
    split; [apply (Hold1 k ok op Hk0 Hop) | eapply vals_forwarded_mono; eauto].
Qed.

Lemma cheney_loop_spec fuel s st :
  gc_wf s ->
  cheney_inv s st ->
  (forall k, old_scanned s st k) ->
  let st' := cheney_loop fuel st in
  cheney_inv s st' ∧
  fwd_ext st.(ch_fwd) st'.(ch_fwd) ∧
  (forall k, old_scanned s st' k) ∧
  (st'.(ch_scan) = length st'.(ch_worklist) ∨ (st.(ch_scan) + fuel <= st'.(ch_scan))%nat).
Proof.
  revert st. induction fuel as [|fuel IH]; intros st Hwf Hinv Hall; simpl.
  - split_conj; try done; [apply fwd_ext_refl | right; lia].
  - destruct (decide (st.(ch_scan) < length st.(ch_worklist))%nat) as [Hlt|Hge].
    + destruct (cheney_step_once_spec s st Hwf Hinv Hlt Hall)
        as (Hinv1 & Hext1 & Hsc1 & Hall1).
      destruct (IH (cheney_step_once st) Hwf Hinv1 Hall1)
        as (Hinv2 & Hext2 & Hall2 & Hterm).
      split_conj; try done.
      * eapply fwd_ext_trans; eauto.
      * destruct Hterm as [Hdone | Hstep]; [left; done | right; lia].
    + split_conj; try done.
      * apply fwd_ext_refl.
      * left. pose proof (ci_scan_le s st Hinv). lia.
Qed.

Lemma minor_gc_wf_and_iso s :
  gc_wf s ->
  let '(s', fwd) := minor_gc_with_map s in
  gc_wf s' ∧
  s'.(gc_nursery) = ∅ ∧
  s'.(gc_remset) = ∅ ∧
  s'.(gc_poisoned) = true ∧
  heap_iso (minor_gc_phi fwd) s s'.
Proof.
  intros Hwf. unfold minor_gc_with_map.
  set (st0 := mkCheney s.(gc_nursery) s.(gc_old) ∅ [] 0).
  pose proof (cheney_inv_init s Hwf) as Hinv0.
  destruct (forward_frames st0 s.(gc_frames)) as [st1 frames'] eqn:Hff.
  destruct (forward_frames_spec s st0 s.(gc_frames) st1 frames' Hwf Hinv0
              (proj1 (wf_no_dangle s Hwf)) Hff)
    as (Hinv1 & Hext1 & Hsc1 & Hfr1 & Hold1).
  set (rem_list := elements s.(gc_remset)).
  assert (Hrem_unsc : forall l, l ∈ rem_list ->
            exists o0 o_cur, s.(gc_old) !! l = Some o0 ∧ st1.(ch_old) !! l = Some o_cur ∧
                             o_cur.(obj_fields) = o0.(obj_fields)).
  { intros l Hl. apply elem_of_elements in Hl.
    assert (Hl_old : l ∈ dom s.(gc_old)) by (apply (wf_rem_sub s Hwf); done).
    apply elem_of_dom in Hl_old as [o0 Ho0].
    exists o0, o0. split_conj; try done.
    apply (Hold1 l o0 o0 Ho0 Ho0). }
  destruct (scan_remset_list_spec s st1 rem_list Hwf Hinv1 (NoDup_elements _) Hrem_unsc)
    as (Hinv2 & Hext2 & Hsc2 & Hsc_rem & _).
  set (st2 := scan_remset_list st1 rem_list) in *.
  assert (Hall_old2 : forall k, old_scanned s st2 k).
  { intros k. destruct (decide (k ∈ s.(gc_remset))) as [Hin|Hnot].
    - apply Hsc_rem. apply elem_of_elements; done.
    - apply unscanned_non_remset_old_scanned; done. }
  destruct (cheney_loop_spec (size s.(gc_nursery)) s st2 Hwf Hinv2 Hall_old2)
    as (Hinv3 & Hext3 & Hall_old3 & Hterm).
  set (st3 := cheney_loop (size s.(gc_nursery)) st2) in *.
  assert (Hscan_done : st3.(ch_scan) = length st3.(ch_worklist)).
  { destruct Hterm as [Hdone | Hge]; [exact Hdone|].
    pose proof (ci_scan_le s st3 Hinv3) as Hle1.
    pose proof (cheney_worklist_len_le_nursery s st3 Hinv3) as Hle2.
    assert (st2.(ch_scan) = 0%nat) by (rewrite Hsc2 Hsc1; reflexivity).
    lia. }
  assert (Hext13 : fwd_ext st1.(ch_fwd) st3.(ch_fwd)) by (eapply fwd_ext_trans; eauto).
  assert (Hfr3 : frames_forwarded (dom s.(gc_old)) st3.(ch_fwd) s.(gc_frames) frames')
    by (eapply frames_forwarded_mono; eauto).
  assert (Hfwd_disj : dom st3.(ch_fwd) ## dom s.(gc_old)).
  { pose proof (ci_fwd_dom s st3 Hinv3). pose proof (wf_disjoint s Hwf). set_solver. }
  set (old_final := clear_rem_obj <$> st3.(ch_old)).
  assert (Hdom_final : dom old_final = dom st3.(ch_old)) by (apply dom_fmap_L).
  assert (Hwf' : gc_wf (mkGcState ∅ old_final ∅ frames' true)).
  { constructor; unfold disjoint_gens, nursery_flags_wf, old_flags_wf,
      remset_subset_old, remset_complete, no_dangling;
      cbn [gc_nursery gc_old gc_remset gc_frames gc_poisoned]; try rewrite dom_empty_L.
    - set_solver.
    - intros l o H. rewrite lookup_empty in H. discriminate.
    - intros l o H. unfold old_final in H. rewrite lookup_fmap in H.
      destruct (st3.(ch_old) !! l) as [oc|] eqn:Hoc; simpl in H; [|discriminate].
      injection H as <-. unfold clear_rem_obj; simpl.
      split_conj; try done; set_solver.
    - set_solver.
    - intros l o v c _ _ _ Hc. set_solver.
    - split_conj.
      + rewrite union_empty_l_L Hdom_final. eapply frames_forwarded_in_old; eauto.
      + intros l o H. rewrite lookup_empty in H. discriminate.
      + intros l' o' H. rewrite union_empty_l_L Hdom_final.
        unfold old_final in H. rewrite lookup_fmap in H.
        destruct (st3.(ch_old) !! l') as [oc|] eqn:Hoc; simpl in H; [|discriminate].
        injection H as <-. unfold clear_rem_obj; simpl.
        assert (Hl'_dom : l' ∈ dom st3.(ch_old)) by (apply elem_of_dom; eauto).
        destruct (ci_old_exact s st3 Hinv3 l' Hl'_dom) as [Horig | [src Hsrc]].
        * apply elem_of_dom in Horig as [o0 Ho0].
          destruct (Hall_old3 l' o0 Ho0) as (oc2 & Hoc2 & Hvf).
          rewrite Hoc in Hoc2. injection Hoc2 as <-.
          eapply vals_forwarded_in_old; eauto.
        * assert (Hsrc_dom : src ∈ dom s.(gc_nursery))
            by (apply (ci_fwd_dom s st3 Hinv3); apply elem_of_dom; eauto).
          apply elem_of_dom in Hsrc_dom as [o0 Ho0].
          destruct (ci_promoted s st3 Hinv3 src l' o0 Hsrc Ho0)
            as (oc2 & Hoc2 & _ & _ & _ & _ & Hrel).
          rewrite Hoc in Hoc2. injection Hoc2 as <-.
          assert (Hl'_wl : l' ∈ st3.(ch_worklist)) by (apply (ci_wl_fwd s st3 Hinv3); eauto).
          apply list_elem_of_lookup in Hl'_wl as [k Hk].
          specialize (Hrel k Hk).
          assert (Hk_lt : (k < st3.(ch_scan))%nat).
          { rewrite Hscan_done. eapply lookup_lt_Some; eauto. }
          rewrite decide_True in Hrel; [|exact Hk_lt].
          eapply vals_forwarded_in_old; eauto. }
  assert (Hreach_fwd : forall l, reachable s l ->
            l ∈ dom s.(gc_old) ∨ exists l', st3.(ch_fwd) !! l = Some l').
  { intros l (r & Hr & Hpath).
    assert (Hr_fwd : r ∈ dom s.(gc_old) ∨ exists r', st3.(ch_fwd) !! r = Some r').
    { destruct Hr as (fr & v & Hfr_in & Hv_in & Hv_loc).
      apply list_elem_of_lookup in Hfr_in as [fi Hfi].
      destruct (Forall2_lookup_l _ _ _ _ _ Hfr3 Hfi) as (fr' & _ & Hvf_fr).
      apply list_elem_of_lookup in Hv_in as [vi Hvi].
      destruct (Forall2_lookup_l _ _ _ _ _ Hvf_fr Hvi) as (v' & _ & Hvf_v).
      destruct v, v'; simpl in *; try done; injection Hv_loc as <-.
      - destruct Hvf_v as [[Hold _] | Hfwd]; [left; done | right; eauto].
      - destruct Hvf_v as ([[Hold _] | Hfwd] & _ & _); [left; done | right; eauto]. }
    clear Hr. revert Hr_fwd. induction Hpath as [x | x y z Hedge Hrest IH]; intros Hx; [exact Hx|].
    apply IH.
    destruct Hedge as (ox & vx & Hox & Hvx_in & Hvx_loc).
    assert (Hvx_vf : exists vx', val_forwarded (dom s.(gc_old)) st3.(ch_fwd) vx vx').
    { destruct Hx as [Hx_old | [x' Hx_fwd]].
      - apply elem_of_dom in Hx_old as [o0 Ho0].
        pose proof (all_heap_lookup_old s x o0 (wf_disjoint s Hwf) Ho0) as Hah.
        rewrite Hah in Hox. injection Hox as <-.
        destruct (Hall_old3 x o0 Ho0) as (ox' & _ & Hvf_ox).
        apply list_elem_of_lookup in Hvx_in as [vi Hvi].
        destruct (Forall2_lookup_l _ _ _ _ _ Hvf_ox Hvi) as (vx' & _ & Hvf_vx). eauto.
      - assert (Hx_nurs : x ∈ dom s.(gc_nursery))
          by (apply (ci_fwd_dom s st3 Hinv3); apply elem_of_dom; eauto).
        apply elem_of_dom in Hx_nurs as [o0 Ho0].
        pose proof (all_heap_lookup_nursery s x o0 Ho0) as Hah.
        rewrite Hah in Hox. injection Hox as <-.
        destruct (ci_promoted s st3 Hinv3 x x' o0 Hx_fwd Ho0)
          as (ox' & _ & _ & _ & _ & _ & Hrel).
        assert (Hx'_wl : x' ∈ st3.(ch_worklist)) by (apply (ci_wl_fwd s st3 Hinv3); eauto).
        apply list_elem_of_lookup in Hx'_wl as [k Hk].
        specialize (Hrel k Hk).
        rewrite decide_True in Hrel; [|rewrite Hscan_done; eapply lookup_lt_Some; eauto].
        apply list_elem_of_lookup in Hvx_in as [vi Hvi].
        destruct (Forall2_lookup_l _ _ _ _ _ Hrel Hvi) as (vx' & _ & Hvf_vx). eauto. }
    destruct Hvx_vf as [vx' Hvf_vx].
    destruct vx as [n1 | l1 | b1 o1 len1], vx' as [n2 | l2 | b2 o2 len2];
      cbn [val_forwarded val_loc] in Hvf_vx, Hvx_loc; try contradiction; try discriminate;
      injection Hvx_loc as <-.
    - destruct Hvf_vx as [[Hold _] | Hfwd]; [left; done | right; eauto].
    - destruct Hvf_vx as ([[Hold _] | Hfwd] & _ & _); [left; done | right; eauto]. }
  split_conj; try done.
  constructor.
  - simpl. eapply frames_forwarded_map; eauto.
  - intros l1 l2 Hr1 Hr2 Heq.
    destruct (Hreach_fwd l1 Hr1) as [H1o | [l1' H1f]], (Hreach_fwd l2 Hr2) as [H2o | [l2' H2f]].
    + unfold minor_gc_phi in Heq.
      assert (st3.(ch_fwd) !! l1 = None) as Hn1 by (apply not_elem_of_dom; set_solver).
      assert (st3.(ch_fwd) !! l2 = None) as Hn2 by (apply not_elem_of_dom; set_solver).
      rewrite Hn1 Hn2 in Heq. exact Heq.
    + unfold minor_gc_phi in Heq.
      assert (st3.(ch_fwd) !! l1 = None) as Hn1 by (apply not_elem_of_dom; set_solver).
      rewrite Hn1 H2f in Heq. subst l1.
      exfalso. destruct (ci_fwd_cod s st3 Hinv3 l2 l2' H2f). contradiction.
    + unfold minor_gc_phi in Heq.
      assert (st3.(ch_fwd) !! l2 = None) as Hn2 by (apply not_elem_of_dom; set_solver).
      rewrite H1f Hn2 in Heq. subst l2.
      exfalso. destruct (ci_fwd_cod s st3 Hinv3 l1 l1' H1f). contradiction.
    + unfold minor_gc_phi in Heq. rewrite H1f H2f in Heq. subst l2'.
      eapply (ci_fwd_inj s st3 Hinv3); eauto.
  - intros l o1 Hreach Hlk.
    unfold all_heap; simpl; rewrite map_empty_union.
    destruct (Hreach_fwd l Hreach) as [Ho_dom | [l' Hfwd]].
    + assert (st3.(ch_fwd) !! l = None) as Hn by (apply not_elem_of_dom; set_solver).
      unfold minor_gc_phi; rewrite Hn.
      apply elem_of_dom in Ho_dom as [o0 Ho0].
      pose proof (all_heap_lookup_old s l o0 (wf_disjoint s Hwf) Ho0) as Hah.
      rewrite Hah in Hlk. injection Hlk as <-.
      destruct (ci_orig_old s st3 Hinv3 l o0 Ho0) as (oc & Hoc & Hk & _).
      destruct (Hall_old3 l o0 Ho0) as (oc2 & Hoc2 & Hvf).
      rewrite Hoc in Hoc2. injection Hoc2 as <-.
      exists (clear_rem_obj oc). unfold old_final. rewrite lookup_fmap Hoc /=.
      split_conj; try done.
      eapply vals_forwarded_map; eauto.
    + unfold minor_gc_phi; rewrite Hfwd.
      assert (Hl_nurs : l ∈ dom s.(gc_nursery))
        by (apply (ci_fwd_dom s st3 Hinv3); apply elem_of_dom; eauto).
      apply elem_of_dom in Hl_nurs as [o0 Ho0].
      pose proof (all_heap_lookup_nursery s l o0 Ho0) as Hah.
      rewrite Hah in Hlk. injection Hlk as <-.
      destruct (ci_promoted s st3 Hinv3 l l' o0 Hfwd Ho0) as (oc & Hoc & Hk & _ & _ & _ & Hrel).
      assert (Hl'_wl : l' ∈ st3.(ch_worklist)) by (apply (ci_wl_fwd s st3 Hinv3); eauto).
      apply list_elem_of_lookup in Hl'_wl as [k Hk_idx].
      specialize (Hrel k Hk_idx).
      rewrite decide_True in Hrel; [|rewrite Hscan_done; eapply lookup_lt_Some; eauto].
      exists (clear_rem_obj oc). unfold old_final. rewrite lookup_fmap Hoc /=.
      split_conj; try done.
      eapply vals_forwarded_map; eauto.
Qed.

(* -------------------------------------------------------------------------- *)
(* Major Old-Gen Mark-Sweep Proofs                                            *)
(* -------------------------------------------------------------------------- *)

Definition mark_closed (old : gmap loc gc_obj) (marked : gset loc) (wl : list loc) : Prop :=
  forall l o v c,
    l ∈ marked ->
    l ∉ wl ->
    old !! l = Some o ->
    v ∈ o.(obj_fields) ->
    val_loc v = Some c ->
    c ∈ marked.

Record mark_inv (s : gc_state) (marked : gset loc) (wl : list loc) : Prop := mkMarkInv {
  mi_sub_old   : marked ⊆ dom s.(gc_old);
  mi_sub_reach : forall l, l ∈ marked -> reachable s l;
  mi_wl_nodup  : NoDup wl;
  mi_wl_sub    : forall l, l ∈ wl -> l ∈ marked;
  mi_closed    : mark_closed s.(gc_old) marked wl;
}.

Lemma mark_one_loc_spec s marked wl l :
  s.(gc_nursery) = ∅ ->
  mark_inv s marked wl ->
  l ∈ dom s.(gc_old) ->
  reachable s l ->
  let '(m', wl') := mark_one_loc s.(gc_old) marked wl l in
  mark_inv s m' wl' ∧ l ∈ m' ∧ marked ⊆ m'.
Proof.
  intros Hnemp Hinv Hl_old Hreach.
  destruct Hinv as [Hsub Hsr Hnd Hwsub Hcl].
  unfold mark_one_loc.
  apply elem_of_dom in Hl_old as [o Ho]. rewrite Ho.
  destruct (decide (l ∈ marked)) as [Hin|Hnot].
  - split_conj; try done; constructor; done.
  - split_conj; try set_solver.
    constructor.
    + assert (l ∈ dom s.(gc_old)) by (apply elem_of_dom; eauto). set_solver.
    + intros x Hx. apply elem_of_union in Hx as [Hx|Hx]; [apply elem_of_singleton in Hx as ->; done | apply Hsr; done].
    + apply NoDup_app. split_conj; [done | intros x Hx Hsing; apply list_elem_of_singleton in Hsing as ->; apply Hnot, Hwsub; done | apply NoDup_singleton].
    + intros x Hx. apply elem_of_app in Hx as [Hx|Hx]; [assert (x ∈ marked) by (apply Hwsub; done); set_solver
                                                      | apply list_elem_of_singleton in Hx as ->; set_solver].
    + intros x ox v c Hxm Hxnw Hox Hv Hloc.
      assert (Hx_ne : x ≠ l) by (intros ->; apply Hxnw; rewrite elem_of_app list_elem_of_singleton; right; reflexivity).
      assert (Hx_oldm : x ∈ marked) by set_solver.
      assert (Hx_nwl : x ∉ wl) by (intros Hin; apply Hxnw; rewrite elem_of_app; left; done).
      assert (c ∈ marked) by (eapply Hcl; eauto). set_solver.
Qed.

Lemma mark_vals_spec s marked wl vs :
  s.(gc_nursery) = ∅ ->
  mark_inv s marked wl ->
  vals_in_dom (dom s.(gc_old)) vs ->
  (forall v l, v ∈ vs -> val_loc v = Some l -> reachable s l) ->
  let '(m', wl') := mark_vals s.(gc_old) marked wl vs in
  mark_inv s m' wl' ∧
  marked ⊆ m' ∧
  (forall v l, v ∈ vs -> val_loc v = Some l -> l ∈ m').
Proof.
  revert marked wl.
  induction vs as [|v rest IH]; intros marked wl Hnemp Hinv Hdom Hreach; simpl.
  - split_conj; try done. intros v l H; inversion H.
  - inversion Hdom as [|? ? Hv Hrest]; subst.
    assert (Hstep : exists m1 wl1,
              (match val_loc v with None => (marked, wl) | Some l => mark_one_loc s.(gc_old) marked wl l end) = (m1, wl1) ∧
              mark_inv s m1 wl1 ∧ marked ⊆ m1 ∧
              (forall l, val_loc v = Some l -> l ∈ m1)).
    { destruct (val_loc v) as [l|] eqn:Hvl.
      - unfold val_in_dom in Hv. rewrite Hvl in Hv.
        assert (Hr : reachable s l) by (apply (Hreach v l (list_elem_of_here _ _) Hvl)).
        pose proof (mark_one_loc_spec s marked wl l Hnemp Hinv Hv Hr) as Hspec.
        destruct (mark_one_loc s.(gc_old) marked wl l) as [m1 wl1].
        destruct Hspec as (H1 & H2 & H3).
        exists m1, wl1. split_conj; try done. intros l0 Heq; injection Heq as <-; exact H2.
      - exists marked, wl. split_conj; done. }
    destruct Hstep as (m1 & wl1 & Hsteq & Hinv1 & Hsub1 & Hv1).
    rewrite Hsteq.
    assert (Hreach_rest : forall w l, w ∈ rest -> val_loc w = Some l -> reachable s l).
    { intros w l Hw Hwl. apply (Hreach w l (list_elem_of_further _ _ _ Hw) Hwl). }
    pose proof (IH m1 wl1 Hnemp Hinv1 Hrest Hreach_rest) as HIH.
    destruct (mark_vals s.(gc_old) m1 wl1 rest) as [m2 wl2].
    destruct HIH as (Hinv2 & Hsub2 & Hrest_m).
    split_conj; try done.
    + set_solver.
    + intros w l Hw Hwl. apply elem_of_cons in Hw as [-> | Hw].
      * assert (l ∈ m1) by (apply Hv1; done). set_solver.
      * apply (Hrest_m w l Hw Hwl).
Qed.

Lemma mark_frames_spec s marked wl fs :
  s.(gc_nursery) = ∅ ->
  mark_inv s marked wl ->
  frames_in_dom (dom s.(gc_old)) fs ->
  (forall fr v l, fr ∈ fs -> v ∈ fr -> val_loc v = Some l -> reachable s l) ->
  let '(m', wl') := mark_frames s.(gc_old) marked wl fs in
  mark_inv s m' wl' ∧
  marked ⊆ m' ∧
  (forall fr v l, fr ∈ fs -> v ∈ fr -> val_loc v = Some l -> l ∈ m').
Proof.
  revert marked wl.
  induction fs as [|fr rest IH]; intros marked wl Hnemp Hinv Hdom Hreach; simpl.
  - split_conj; try done. intros fr v l H; inversion H.
  - inversion Hdom as [|? ? Hfr Hrest]; subst.
    assert (Hfr_reach : forall v l, v ∈ fr -> val_loc v = Some l -> reachable s l).
    { intros v l Hv Hvl. eapply Hreach; [constructor | exact Hv | exact Hvl]. }
    pose proof (mark_vals_spec s marked wl fr Hnemp Hinv Hfr Hfr_reach) as Hstep.
    destruct (mark_vals s.(gc_old) marked wl fr) as [m1 wl1].
    destruct Hstep as (Hinv1 & Hsub1 & Hfr_m).
    assert (Hrest_reach : forall fr0 v l, fr0 ∈ rest -> v ∈ fr0 -> val_loc v = Some l -> reachable s l).
    { intros fr0 v l Hfr0 Hv Hvl. eapply Hreach; [constructor; exact Hfr0 | exact Hv | exact Hvl]. }
    pose proof (IH m1 wl1 Hnemp Hinv1 Hrest Hrest_reach) as HIH.
    destruct (mark_frames s.(gc_old) m1 wl1 rest) as [m2 wl2].
    destruct HIH as (Hinv2 & Hsub2 & Hrest_m).
    split_conj; try done.
    + set_solver.
    + intros fr0 v l Hfr0 Hv Hvl. apply elem_of_cons in Hfr0 as [-> | Hfr0].
      * assert (l ∈ m1) by (eapply Hfr_m; eauto). set_solver.
      * eapply Hrest_m; eauto.
Qed.

Lemma mark_loop_spec fuel s marked wl :
  gc_wf s ->
  s.(gc_nursery) = ∅ ->
  mark_inv s marked wl ->
  (size s.(gc_old) - (size marked - length wl) <= fuel)%nat ->
  let m' := mark_loop fuel s.(gc_old) marked wl in
  marked ⊆ m' ∧
  m' ⊆ dom s.(gc_old) ∧
  (forall l, l ∈ m' -> reachable s l) ∧
  mark_closed s.(gc_old) m' [].
Proof.
  revert marked wl.
  induction fuel as [|fuel IH]; intros marked wl Hwf Hnemp Hinv Hfuel; simpl.
  - destruct wl as [|cur rest].
    + destruct Hinv. split_conj; done.
    + exfalso.
      pose proof (nodup_size_list_to_set (cur :: rest) (mi_wl_nodup s marked _ Hinv)) as Hwlen.
      assert (Hsub_m : list_to_set (C := gset loc) (cur :: rest) ⊆ marked).
      { intros x Hx. apply elem_of_list_to_set in Hx. apply (mi_wl_sub s marked _ Hinv); done. }
      pose proof (subseteq_size _ _ Hsub_m) as Hle1.
      pose proof (subseteq_size _ _ (mi_sub_old s marked _ Hinv)) as Hle2.
      rewrite size_dom in Hle2. cbn [length] in Hwlen, Hfuel. lia.
  - destruct wl as [|cur rest].
    + destruct Hinv. split_conj; done.
    + assert (Hcur_m : cur ∈ marked) by (apply (mi_wl_sub s marked _ Hinv); constructor).
      assert (Hcur_old : cur ∈ dom s.(gc_old)) by (apply (mi_sub_old s marked _ Hinv); done).
      apply elem_of_dom in Hcur_old as [o Ho]. rewrite Ho.
      pose proof (mi_wl_nodup s marked _ Hinv) as Hnd_wl.
      inversion Hnd_wl as [|? ? Hcur_nrest Hnd_rest]; subst.
      assert (Hcur_reach : reachable s cur) by (apply (mi_sub_reach s marked _ Hinv); done).
      assert (Ho_dom : vals_in_dom (dom s.(gc_old)) o.(obj_fields)).
      { pose proof (proj2 (proj2 (wf_no_dangle s Hwf)) cur o Ho) as Hnd.
        rewrite Hnemp dom_empty_L union_empty_l_L in Hnd. exact Hnd. }
      assert (Ho_reach : forall v l, v ∈ o.(obj_fields) -> val_loc v = Some l -> reachable s l).
      { intros v l Hv Hvl.
        destruct Hcur_reach as (r & Hr & Hpath). exists r. split; [exact Hr|].
        assert (Hedge : heap_edge (all_heap s) cur l).
        { exists o, v. split_conj; try done. apply all_heap_lookup_old; [apply (wf_disjoint s Hwf) | exact Ho]. }
        clear -Hpath Hedge. induction Hpath; [eapply reach_step; [exact Hedge | constructor] | eapply reach_step; eauto]. }
      assert (Hvals_step : exists m1 wl1,
                mark_vals s.(gc_old) marked rest o.(obj_fields) = (m1, wl1) ∧
                mark_inv s m1 wl1 ∧
                marked ⊆ m1 ∧
                (size m1 - length wl1 = S (size marked - length (cur :: rest)))%nat).
      { assert (Hgen : forall vs m0 w0,
                  m0 ⊆ dom s.(gc_old) ->
                  (forall l, l ∈ m0 -> reachable s l) ->
                  NoDup w0 ->
                  (forall l, l ∈ w0 -> l ∈ m0) ->
                  cur ∈ m0 -> cur ∉ w0 ->
                  (forall x ox v c, x ∈ m0 -> x ∉ w0 -> x ≠ cur ->
                     s.(gc_old) !! x = Some ox -> v ∈ ox.(obj_fields) -> val_loc v = Some c -> c ∈ m0) ->
                  vals_in_dom (dom s.(gc_old)) vs ->
                  (forall v l, v ∈ vs -> val_loc v = Some l -> reachable s l) ->
                  let '(m1, w1) := mark_vals s.(gc_old) m0 w0 vs in
                  m1 ⊆ dom s.(gc_old) ∧
                  (forall l, l ∈ m1 -> reachable s l) ∧
                  NoDup w1 ∧
                  (forall l, l ∈ w1 -> l ∈ m1) ∧
                  m0 ⊆ m1 ∧
                  cur ∉ w1 ∧
                  (forall x ox v c, x ∈ m1 -> x ∉ w1 -> x ≠ cur ->
                     s.(gc_old) !! x = Some ox -> v ∈ ox.(obj_fields) -> val_loc v = Some c -> c ∈ m1) ∧
                  (forall v l, v ∈ vs -> val_loc v = Some l -> l ∈ m1) ∧
                  (size m1 - length w1 = size m0 - length w0)%nat).
        { induction vs as [|v vs_rest IHvs]; intros m0 w0 Hm0 Hrm0 Hnd0 Hws0 Hcm0 Hcnw0 Hcl0 Hvd0 Hvr0; simpl.
          - split_conj; try done. intros v l H; inversion H.
          - inversion Hvd0 as [|? ? Hvv Hvsr]; subst.
            assert (Hone : exists m_a w_a,
                      (match val_loc v with None => (m0, w0) | Some l => mark_one_loc s.(gc_old) m0 w0 l end) = (m_a, w_a) ∧
                      m_a ⊆ dom s.(gc_old) ∧
                      (forall l, l ∈ m_a -> reachable s l) ∧
                      NoDup w_a ∧
                      (forall l, l ∈ w_a -> l ∈ m_a) ∧
                      m0 ⊆ m_a ∧
                      cur ∉ w_a ∧
                      (forall x ox vx c, x ∈ m_a -> x ∉ w_a -> x ≠ cur ->
                         s.(gc_old) !! x = Some ox -> vx ∈ ox.(obj_fields) -> val_loc vx = Some c -> c ∈ m_a) ∧
                      (forall l, val_loc v = Some l -> l ∈ m_a) ∧
                      (size m_a - length w_a = size m0 - length w0)%nat).
            { destruct (val_loc v) as [l|] eqn:Hvl.
              - unfold val_in_dom in Hvv. rewrite Hvl in Hvv.
                apply elem_of_dom in Hvv as [ol Hol]. unfold mark_one_loc. rewrite Hol.
                destruct (decide (l ∈ m0)) as [Hin|Hnot].
                + exists m0, w0. split_conj; try done. intros l0 Heq; injection Heq as <-; done.
                + exists ({[l]} ∪ m0), (w0 ++ [l]). split_conj; try done.
                  * assert (l ∈ dom s.(gc_old)) by (apply elem_of_dom; eauto). set_solver.
                  * intros x Hx. apply elem_of_union in Hx as [Hx|Hx].
                    -- apply elem_of_singleton in Hx as ->. apply (Hvr0 v l (list_elem_of_here _ _) Hvl).
                    -- apply Hrm0; done.
                  * apply NoDup_app. split_conj; [done | intros x Hx Hsing; apply list_elem_of_singleton in Hsing as ->; apply Hnot, Hws0; done | apply NoDup_singleton].
                  * intros x Hx. apply elem_of_app in Hx as [Hx|Hx]; [assert (x ∈ m0) by (apply Hws0; done); set_solver | apply list_elem_of_singleton in Hx as ->; set_solver].
                  * set_solver.
                  * intros Hin. apply elem_of_app in Hin as [Hin|Hin]; [contradiction | apply list_elem_of_singleton in Hin as ->; contradiction].
                  * intros x ox vx c Hxm Hxnw Hxnc Hox Hvx Hc.
                    assert (Hx_ne_l : x ≠ l) by (intros ->; apply Hxnw; rewrite elem_of_app list_elem_of_singleton; right; reflexivity).
                    assert (Hx_m0 : x ∈ m0) by set_solver.
                    assert (Hx_nw0 : x ∉ w0) by (intros Hin; apply Hxnw; rewrite elem_of_app; left; done).
                    assert (c ∈ m0) by (eapply Hcl0; eauto). set_solver.
                  * intros l0 Heq; injection Heq as <-; set_solver.
                  * rewrite size_union; [|set_solver]. rewrite size_singleton length_app /=.
                    pose proof (nodup_size_list_to_set w0 Hnd0) as Hwl0.
                    assert (list_to_set (C := gset loc) w0 ⊆ m0) by (intros x Hx; apply elem_of_list_to_set in Hx; apply Hws0; exact Hx).
                    pose proof (subseteq_size _ _ H) as Hle0. lia.
              - exists m0, w0. split_conj; done. }
            destruct Hone as (m_a & w_a & Heqa & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
            rewrite Heqa.
            assert (Hvr_r : forall w l, w ∈ vs_rest -> val_loc w = Some l -> reachable s l).
            { intros w l Hw Hwl. apply (Hvr0 w l (list_elem_of_further _ _ _ Hw) Hwl). }
            pose proof (IHvs m_a w_a H1 H2 H3 H4 ltac:(set_solver) H6 H7 Hvsr Hvr_r) as HIHvs.
            destruct (mark_vals s.(gc_old) m_a w_a vs_rest) as [m1 w1].
            destruct HIHvs as (J1 & J2 & J3 & J4 & J5 & J6 & J7 & J8 & J9).
            split_conj; try done.
            + set_solver.
            + intros w l Hw Hwl. apply elem_of_cons in Hw as [-> | Hw]; [assert (l ∈ m_a) by (apply H8; done); set_solver | apply (J8 w l Hw Hwl)].
            + lia. }
        assert (Hcl_pre : forall x ox v c, x ∈ marked -> x ∉ rest -> x ≠ cur ->
                   s.(gc_old) !! x = Some ox -> v ∈ ox.(obj_fields) -> val_loc v = Some c -> c ∈ marked).
        { intros x ox v c Hxm Hxnr Hxnc Hox Hv Hc.
          eapply (mi_closed s marked _ Hinv); [exact Hxm | intros Hin; apply elem_of_cons in Hin as [->|Hin]; contradiction | exact Hox | exact Hv | exact Hc]. }
        pose proof (Hgen o.(obj_fields) marked rest (mi_sub_old s marked _ Hinv) (mi_sub_reach s marked _ Hinv)
                      Hnd_rest (fun l Hl => mi_wl_sub s marked _ Hinv l (list_elem_of_further _ _ _ Hl))
                      Hcur_m Hcur_nrest Hcl_pre Ho_dom Ho_reach) as Hres.
        destruct (mark_vals s.(gc_old) marked rest o.(obj_fields)) as [m1 wl1].
        destruct Hres as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
        exists m1, wl1. split_conj; try done.
        - constructor; try done.
          intros x ox v c Hxm Hxnw Hox Hv Hc.
          destruct (decide (x = cur)) as [->|Hne].
          + rewrite Ho in Hox. injection Hox as <-. eapply R8; eauto.
          + eapply R7; eauto.
        - pose proof (nodup_size_list_to_set (cur :: rest) (mi_wl_nodup s marked _ Hinv)) as Hwlen.
          assert (list_to_set (C := gset loc) (cur :: rest) ⊆ marked)
            by (intros x Hx; apply elem_of_list_to_set in Hx; apply (mi_wl_sub s marked _ Hinv); exact Hx).
          pose proof (subseteq_size _ _ H) as Hle. cbn [length] in Hwlen |- *. lia. }
      destruct Hvals_step as (m1 & wl1 & Hmeq & Hinv1 & Hsub1 & Hsz1).
      rewrite Hmeq.
      assert (Hfuel1 : (size s.(gc_old) - (size m1 - length wl1) <= fuel)%nat) by lia.
      destruct (IH m1 wl1 Hwf Hnemp Hinv1 Hfuel1) as (I1 & I2 & I3 & I4).
      split_conj; try done. set_solver.
Qed.

Lemma major_gc_on_old_wf_and_iso s :
  gc_wf s ->
  s.(gc_nursery) = ∅ ->
  let s' := major_gc_on_old s in
  gc_wf s' ∧
  s'.(gc_nursery) = ∅ ∧
  s'.(gc_remset) = ∅ ∧
  heap_iso id s s' ∧
  (forall l, l ∈ dom s.(gc_old) -> l ∉ dom s'.(gc_old) -> ~ reachable s l).
Proof.
  intros Hwf Hnemp. unfold major_gc_on_old.
  assert (Hinv0 : mark_inv s ∅ []).
  { constructor; try set_solver; [constructor | intros l o v c H; set_solver]. }
  assert (Hfr_dom : frames_in_dom (dom s.(gc_old)) s.(gc_frames)).
  { pose proof (proj1 (wf_no_dangle s Hwf)) as Hfr. rewrite Hnemp dom_empty_L union_empty_l_L in Hfr. exact Hfr. }
  assert (Hfr_reach : forall fr v l, fr ∈ s.(gc_frames) -> v ∈ fr -> val_loc v = Some l -> reachable s l).
  { intros fr v l Hfr Hv Hvl. exists l. split; [exists fr, v; auto | constructor]. }
  pose proof (mark_frames_spec s ∅ [] s.(gc_frames) Hnemp Hinv0 Hfr_dom Hfr_reach) as Hmf.
  destruct (mark_frames s.(gc_old) ∅ [] s.(gc_frames)) as [m0 wl0].
  destruct Hmf as (Hinv1 & _ & Hroots_m0).
  assert (Hfuel : (size s.(gc_old) - (size m0 - length wl0) <= size s.(gc_old))%nat) by lia.
  pose proof (mark_loop_spec (size s.(gc_old)) s m0 wl0 Hwf Hnemp Hinv1 Hfuel) as Hml.
  set (marked := mark_loop (size s.(gc_old)) s.(gc_old) m0 wl0) in *.
  destruct Hml as (Hm0_sub & Hm_old & Hm_reach & Hm_closed).
  assert (Hreach_marked : forall l, reachable s l -> l ∈ marked).
  { intros l (r & (fr & v & Hfr & Hv & Hvl) & Hpath).
    assert (Hr_m : r ∈ marked) by (assert (r ∈ m0) by (eapply Hroots_m0; eauto); set_solver).
    clear Hfr Hv Hvl. revert Hr_m. induction Hpath as [x | x y z (ox & vx & Hox & Hvx & Hloc) Hrest IH]; intros Hxm; [exact Hxm|].
    apply IH.
    unfold all_heap in Hox. rewrite Hnemp map_empty_union in Hox.
    eapply Hm_closed; [exact Hxm | intros H; inversion H | exact Hox | exact Hvx | exact Hloc]. }
  set (old' := sweep_old s.(gc_old) marked).
  assert (Hdom_old' : dom old' = marked).
  { apply set_eq. intros l. rewrite elem_of_dom. unfold old', sweep_old.
    rewrite map_lookup_filter lookup_fmap. split.
    - intros [o Ho]. destruct (s.(gc_old) !! l); simpl in Ho; [|discriminate].
      destruct (decide (l ∈ marked)) as [Hin|Hnin]; [exact Hin | rewrite option_guard_False in Ho; [discriminate | exact Hnin]].
    - intros Hl. assert (Hl_old : l ∈ dom s.(gc_old)) by set_solver.
      apply elem_of_dom in Hl_old as [o Ho]. rewrite Ho /=.
      rewrite option_guard_True; [eauto | done]. }
  assert (Hwf' : gc_wf (mkGcState ∅ old' ∅ s.(gc_frames) true)).
  { constructor; unfold disjoint_gens, nursery_flags_wf, old_flags_wf,
      remset_subset_old, remset_complete, no_dangling;
      cbn [gc_nursery gc_old gc_remset gc_frames gc_poisoned]; try rewrite dom_empty_L.
    - set_solver.
    - intros l o H. rewrite lookup_empty in H. discriminate.
    - intros l o H. unfold old', sweep_old in H.
      rewrite map_lookup_filter_Some lookup_fmap in H.
      destruct H as [Hf _].
      destruct (s.(gc_old) !! l) as [oc|]; simpl in Hf; [|discriminate].
      injection Hf as <-. unfold clear_rem_obj; simpl. split_conj; try done; set_solver.
    - set_solver.
    - intros l o v c _ _ _ Hc. set_solver.
    - split_conj.
      + rewrite union_empty_l_L Hdom_old'.
        unfold frames_in_dom. rewrite Forall_forall. intros fr Hfr.
        unfold vals_in_dom. rewrite Forall_forall. intros v Hv.
        unfold val_in_dom. destruct (val_loc v) as [l|] eqn:Hvl; [|done].
        assert (l ∈ m0) by (eapply Hroots_m0; eauto). set_solver.
      + intros l o H. rewrite lookup_empty in H. discriminate.
      + intros l o H. rewrite union_empty_l_L Hdom_old'.
        unfold old', sweep_old in H. rewrite map_lookup_filter_Some lookup_fmap in H.
        destruct H as [Hf Hl_m].
        destruct (s.(gc_old) !! l) as [oc|] eqn:Hoc; simpl in Hf; [|discriminate].
        injection Hf as <-. unfold clear_rem_obj; simpl.
        unfold vals_in_dom. rewrite Forall_forall. intros v Hv. unfold val_in_dom.
        destruct (val_loc v) as [c|] eqn:Hvl; [|done].
        eapply Hm_closed; [exact Hl_m | intros H; inversion H | exact Hoc | exact Hv | exact Hvl]. }
  split_conj; try done; simpl.
  - constructor; simpl.
    + generalize (gc_frames s). clear. intros fs. unfold map_frames, map_vals, map_val.
      induction fs as [|fr rest IH]; simpl; [reflexivity|].
      f_equal; [|exact IH].
      induction fr as [|v vrest IHv]; simpl; [reflexivity|].
      f_equal; [destruct v; reflexivity | exact IHv].
    + intros l1 l2 _ _ H. exact H.
    + intros l o1 Hreach Hlk. unfold all_heap in *; simpl in *.
      rewrite Hnemp !map_empty_union in Hlk *.
      assert (Hl_m : l ∈ marked) by (apply Hreach_marked; done).
      exists (clear_rem_obj o1). unfold old', sweep_old.
      rewrite map_lookup_filter_Some lookup_fmap Hlk /=.
      split_conj; try done.
      generalize (obj_fields o1). clear. intros vs. unfold map_vals, map_val.
      induction vs as [|v vrest IHv]; simpl; [reflexivity|].
      f_equal; [destruct v; reflexivity | exact IHv].
  - intros l _ Hnot Hreach. apply Hnot. rewrite Hdom_old'. apply Hreach_marked; done.
Qed.

Lemma heap_iso_comp φ1 φ2 s1 s2 s3 :
  gc_wf s1 ->
  heap_iso φ1 s1 s2 ->
  heap_iso φ2 s2 s3 ->
  heap_iso (fun l => φ2 (φ1 l)) s1 s3.
Proof.
  intros Hwf [Hfr1 Hinj1 Hobjs1] [Hfr2 Hinj2 Hobjs2].
  assert (Hreach_map : forall l, reachable s1 l -> reachable s2 (φ1 l)).
  { intros l (r & (fr & v & Hfr_in & Hv_in & Hvl) & Hpath).
    assert (Hr2 : root_loc s2.(gc_frames) (φ1 r)).
    { rewrite Hfr1. exists (map_vals φ1 fr), (map_val φ1 v). split_conj.
      - apply list_elem_of_fmap. eauto.
      - apply list_elem_of_fmap. eauto.
      - destruct v; simpl in *; try done; injection Hvl as <-; reflexivity. }
    exists (φ1 r). split; [exact Hr2|].
    assert (Hr1 : reachable s1 r) by (exists r; split; [exists fr, v; auto | constructor]).
    clear Hfr_in Hv_in Hvl Hr2. revert Hr1. induction Hpath as [x | x y z (ox & vx & Hox & Hvx & Hloc) Hrest IH]; intros Hrx; [constructor|].
    assert (Hry : reachable s1 y).
    { destruct Hrx as (r0 & Hr0 & Hpx). exists r0. split; [exact Hr0|].
      assert (Hedge : heap_edge (all_heap s1) x y) by (exists ox, vx; auto).
      clear -Hpx Hedge. induction Hpx; [eapply reach_step; [exact Hedge | constructor] | eapply reach_step; eauto]. }
    destruct (Hobjs1 x ox Hrx Hox) as (ox2 & Hox2 & _ & Hfx2).
    eapply reach_step; [|apply IH; exact Hry].
    exists ox2, (map_val φ1 vx). split_conj; try done.
    - rewrite Hfx2. apply list_elem_of_fmap. eauto.
    - destruct vx; simpl in *; try done; injection Hloc as <-; reflexivity. }
  constructor.
  - rewrite Hfr2 Hfr1. unfold map_frames, map_vals, map_val.
    rewrite map_map. apply map_ext. intros fr.
    rewrite map_map. apply map_ext. intros v.
    destruct v; reflexivity.
  - intros l1 l2 Hr1 Hr2 Heq.
    apply Hinj1; [done | done | apply Hinj2; [apply Hreach_map; done | apply Hreach_map; done | exact Heq]].
  - intros l o1 Hr1 Hlk1.
    destruct (Hobjs1 l o1 Hr1 Hlk1) as (o2 & Hlk2 & Hk2 & Hf2).
    destruct (Hobjs2 (φ1 l) o2 (Hreach_map l Hr1) Hlk2) as (o3 & Hlk3 & Hk3 & Hf3).
    exists o3. split_conj; try congruence.
    rewrite Hf3 Hf2. unfold map_vals, map_val.
    rewrite map_map. apply map_ext. intros v.
    destruct v; reflexivity.
Qed.

Lemma major_gc_wf_and_iso s :
  gc_wf s ->
  let '(s1, fwd) := minor_gc_with_map s in
  let s2 := major_gc_on_old s1 in
  gc_wf s2 ∧
  s2.(gc_nursery) = ∅ ∧
  s2.(gc_remset) = ∅ ∧
  heap_iso (minor_gc_phi fwd) s s2 ∧
  (forall l, l ∈ dom s1.(gc_old) -> l ∉ dom s2.(gc_old) -> ~ reachable s1 l).
Proof.
  intros Hwf.
  pose proof (minor_gc_wf_and_iso s Hwf) as Hmin.
  destruct (minor_gc_with_map s) as [s1 fwd].
  destruct Hmin as (Hwf1 & Hn1 & Hr1 & _ & Hiso1).
  destruct (major_gc_on_old_wf_and_iso s1 Hwf1 Hn1) as (Hwf2 & Hn2 & Hr2 & Hiso2 & Hrecl).
  cbv zeta. split_conj; try done.
  pose proof (heap_iso_comp _ _ _ _ _ Hwf Hiso1 Hiso2) as Hcomp.
  exact Hcomp.
Qed.

(* -------------------------------------------------------------------------- *)
(* Iris 4.5.0 Ghost-State Lifting of Generational GC Invariants               *)
(* -------------------------------------------------------------------------- *)

Class gcGpreS Σ := GcGpreS {
  gcGpreS_heap :: ghost_mapG Σ loc gc_obj;
  gcGpreS_state :: ghost_varG Σ gc_state;
}.

Class gcGS Σ := GcGS {
  gcGS_heap :: ghost_mapG Σ loc gc_obj;
  gcGS_state :: ghost_varG Σ gc_state;
  gc_state_name : gname;
}.

Definition gcΣ : gFunctors :=
  #[ ghost_mapΣ loc gc_obj; ghost_varΣ gc_state ].

Global Instance subG_gcGpreS Σ : subG gcΣ Σ -> gcGpreS Σ.
Proof. solve_inG. Qed.

Section IrisGcLogic.
  Context `{!gcGS Σ}.

  Definition gc_inv (s : gc_state) : iProp Σ :=
    ∃ γh,
      ghost_var gc_state_name (1/2) s ∗
      ghost_map_auth γh 1 (all_heap s) ∗
      ⌜gc_wf s⌝.

  Definition gc_client (s : gc_state) : iProp Σ :=
    ghost_var gc_state_name (1/2) s.

  Definition gc_fat_handle_valid (s : gc_state) (base : loc) (off len : nat) : Prop :=
    (exists fr, fr ∈ s.(gc_frames) ∧ GVFatHandle base off len ∈ fr) ∧
    base ∈ dom s.(gc_nursery) ∪ dom s.(gc_old).

  Lemma gc_inv_agree s1 s2 :
    gc_inv s1 -∗ gc_client s2 -∗ ⌜s1 = s2 ∧ gc_wf s1⌝.
  Proof.
    iIntros "(%γh & Hs1 & _ & %Hwf) Hs2".
    iDestruct (ghost_var_agree with "Hs1 Hs2") as "->".
    done.
  Qed.

  Lemma gc_fupd_alloc s l kind fields s' :
    alloc_nursery_step s l kind fields s' ->
    gc_inv s -∗ gc_client s ==∗
      gc_inv s' ∗ gc_client s' ∗ ⌜gc_wf s'⌝.
  Proof.
    iIntros (Ha) "(%γh & Hs1 & _ & %Hwf) Hs2".
    pose proof (alloc_nursery_preserves_wf s l kind fields s' Hwf Ha) as Hwf'.
    iMod (ghost_var_update_2 s' with "Hs1 Hs2") as "[Hs1 Hs2]"; [by rewrite Qp.half_half|].
    iMod (ghost_map_alloc (all_heap s')) as (γh') "[Hauth' _]".
    iModIntro. iSplitL "Hs1 Hauth'"; [iExists γh'; iFrame; by iPureIntro | iSplitL "Hs2"; [done | by iPureIntro]].
  Qed.

  Lemma gc_fupd_fat_handle s base off len s' :
    root_fat_handle_step s base off len s' ->
    gc_inv s -∗ gc_client s ==∗
      gc_inv s' ∗ gc_client s' ∗ ⌜gc_fat_handle_valid s' base off len⌝.
  Proof.
    iIntros (Hf) "(%γh & Hs1 & _ & %Hwf) Hs2".
    pose proof (root_fat_handle_preserves_wf s base off len s' Hwf Hf) as Hwf'.
    iMod (ghost_var_update_2 s' with "Hs1 Hs2") as "[Hs1 Hs2]"; [by rewrite Qp.half_half|].
    iMod (ghost_map_alloc (all_heap s')) as (γh') "[Hauth' _]".
    iModIntro. iSplitL "Hs1 Hauth'"; [iExists γh'; iFrame; by iPureIntro | iSplitL "Hs2"; [done|]].
    iPureIntro. destruct Hf as [Hlive ->]. split; [|exact Hlive].
    destruct s.(gc_frames) as [|fr rest]; simpl; eexists; split; try constructor; constructor.
  Qed.

  Lemma gc_fupd_write_barrier s owner idx v s' :
    write_field_with_barrier s owner idx v s' ->
    gc_inv s -∗ gc_client s ==∗
      gc_inv s' ∗ gc_client s' ∗ ⌜remset_complete s' ∧ no_dangling s'⌝.
  Proof.
    iIntros (Hw) "(%γh & Hs1 & _ & %Hwf) Hs2".
    pose proof (write_field_preserves_wf s owner idx v s' Hwf Hw) as Hwf'.
    iMod (ghost_var_update_2 s' with "Hs1 Hs2") as "[Hs1 Hs2]"; [by rewrite Qp.half_half|].
    iMod (ghost_map_alloc (all_heap s')) as (γh') "[Hauth' _]".
    iModIntro. iSplitL "Hs1 Hauth'"; [iExists γh'; iFrame; by iPureIntro | iSplitL "Hs2"; [done|]].
    iPureIntro. split; [apply (wf_rem_comp s' Hwf') | apply (wf_no_dangle s' Hwf')].
  Qed.

  Lemma gc_fupd_minor_gc s :
    gc_inv s -∗ gc_client s ==∗
      let '(s', fwd) := minor_gc_with_map s in
      gc_inv s' ∗ gc_client s' ∗
      ⌜s'.(gc_nursery) = ∅ ∧ s'.(gc_poisoned) = true ∧
       heap_iso (minor_gc_phi fwd) s s' ∧
       (forall base off len,
          gc_fat_handle_valid s base off len ->
          gc_fat_handle_valid s' (minor_gc_phi fwd base) off len)⌝.
  Proof.
    iIntros "(%γh & Hs1 & _ & %Hwf) Hs2".
    pose proof (minor_gc_wf_and_iso s Hwf) as Hmin.
    destruct (minor_gc_with_map s) as [s' fwd].
    destruct Hmin as (Hwf' & Hn' & Hr' & Hp' & Hiso).
    iMod (ghost_var_update_2 s' with "Hs1 Hs2") as "[Hs1 Hs2]"; [by rewrite Qp.half_half|].
    iMod (ghost_map_alloc (all_heap s')) as (γh') "[Hauth' _]".
    iModIntro. iSplitL "Hs1 Hauth'"; [iExists γh'; iFrame; by iPureIntro | iSplitL "Hs2"; [done|]].
    iPureIntro. split_conj; try done.
    intros base off len ((fr & Hfr & Hfh) & _).
    assert (Hfr' : map_vals (minor_gc_phi fwd) fr ∈ s'.(gc_frames)).
    { rewrite (iso_frames _ _ _ Hiso). apply list_elem_of_fmap. eauto. }
    assert (Hfh' : GVFatHandle (minor_gc_phi fwd base) off len ∈ map_vals (minor_gc_phi fwd) fr).
    { unfold map_vals. apply list_elem_of_fmap. exists (GVFatHandle base off len). split; done. }
    split; [exists (map_vals (minor_gc_phi fwd) fr); auto|].
    pose proof (proj1 (wf_no_dangle s' Hwf')) as Hnd'.
    unfold frames_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfr').
    unfold vals_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfh').
    exact Hnd'.
  Qed.

  Lemma gc_fupd_major_gc s :
    gc_inv s -∗ gc_client s ==∗
      let '(s1, fwd) := minor_gc_with_map s in
      let s2 := major_gc_on_old s1 in
      gc_inv s2 ∗ gc_client s2 ∗
      ⌜s2.(gc_nursery) = ∅ ∧ s2.(gc_remset) = ∅ ∧
       heap_iso (minor_gc_phi fwd) s s2 ∧
       (forall l, l ∈ dom s1.(gc_old) -> l ∉ dom s2.(gc_old) -> ~ reachable s1 l) ∧
       (forall base off len,
          gc_fat_handle_valid s base off len ->
          gc_fat_handle_valid s2 (minor_gc_phi fwd base) off len)⌝.
  Proof.
    iIntros "(%γh & Hs1 & _ & %Hwf) Hs2".
    pose proof (major_gc_wf_and_iso s Hwf) as Hmaj.
    destruct (minor_gc_with_map s) as [s1 fwd].
    set (s2 := major_gc_on_old s1) in *.
    destruct Hmaj as (Hwf2 & Hn2 & Hr2 & Hiso2 & Hrecl).
    iMod (ghost_var_update_2 s2 with "Hs1 Hs2") as "[Hs1 Hs2]"; [by rewrite Qp.half_half|].
    iMod (ghost_map_alloc (all_heap s2)) as (γh') "[Hauth' _]".
    iModIntro. iSplitL "Hs1 Hauth'"; [iExists γh'; iFrame; by iPureIntro | iSplitL "Hs2"; [done|]].
    iPureIntro. split_conj; try done.
    intros base off len ((fr & Hfr & Hfh) & _).
    assert (Hfr' : map_vals (minor_gc_phi fwd) fr ∈ s2.(gc_frames)).
    { rewrite (iso_frames _ _ _ Hiso2). apply list_elem_of_fmap. eauto. }
    assert (Hfh' : GVFatHandle (minor_gc_phi fwd base) off len ∈ map_vals (minor_gc_phi fwd) fr).
    { unfold map_vals. apply list_elem_of_fmap. exists (GVFatHandle base off len). split; done. }
    split; [exists (map_vals (minor_gc_phi fwd) fr); auto|].
    pose proof (proj1 (wf_no_dangle s2 Hwf2)) as Hnd'.
    unfold frames_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfr').
    unfold vals_in_dom in Hnd'. rewrite Forall_forall in Hnd'. specialize (Hnd' _ Hfh').
    exact Hnd'.
  Qed.

  Lemma gc_fupd_pop_root s s' :
    pop_root_step s s' ->
    gc_inv s -∗ gc_client s ==∗ gc_inv s' ∗ gc_client s' ∗ ⌜gc_wf s'⌝.
  Proof.
    iIntros (Hpop) "(%γh & Hs1 & _ & %Hwf) Hs2".
    pose proof (pop_root_preserves_wf s s' Hwf Hpop) as Hwf'.
    iMod (ghost_var_update_2 s' with "Hs1 Hs2") as "[Hs1 Hs2]"; [by rewrite Qp.half_half|].
    iMod (ghost_map_alloc (all_heap s')) as (γh') "[Hauth' _]".
    iModIntro. iSplitL "Hs1 Hauth'"; [iExists γh'; iFrame; by iPureIntro|].
    iSplitL "Hs2"; [done | by iPureIntro].
  Qed.

  Lemma gc_fupd_step s s' :
    gc_step s s' ->
    gc_inv s -∗ gc_client s ==∗ gc_inv s' ∗ gc_client s' ∗ ⌜gc_wf s'⌝.
  Proof.
    iIntros (Hstep) "Hinv Hcli".
    inversion Hstep; subst.
    - iApply (gc_fupd_alloc with "Hinv Hcli"); done.
    - iMod (gc_fupd_fat_handle with "Hinv Hcli") as "(Hinv & Hcli & _)"; [done|].
      iDestruct (gc_inv_agree with "Hinv Hcli") as %[_ Hwf'].
      iModIntro. iSplitL "Hinv"; [done | iSplitL "Hcli"; [done | by iPureIntro]].
    - iApply (gc_fupd_pop_root with "Hinv Hcli"); done.
    - iMod (gc_fupd_write_barrier with "Hinv Hcli") as "(Hinv & Hcli & _)"; [done|].
      iDestruct (gc_inv_agree with "Hinv Hcli") as %[_ Hwf'].
      iModIntro. iSplitL "Hinv"; [done | iSplitL "Hcli"; [done | by iPureIntro]].
    - unfold minor_gc.
      iMod (gc_fupd_minor_gc with "Hinv Hcli") as "Hres".
      destruct (minor_gc_with_map s) as [s1 fwd]; simpl.
      iDestruct "Hres" as "(Hinv & Hcli & _)".
      iDestruct (gc_inv_agree with "Hinv Hcli") as %[_ Hwf'].
      iModIntro. iSplitL "Hinv"; [done | iSplitL "Hcli"; [done | by iPureIntro]].
    - unfold major_gc, minor_gc.
      iMod (gc_fupd_major_gc with "Hinv Hcli") as "Hres".
      destruct (minor_gc_with_map s) as [s1 fwd]; simpl.
      iDestruct "Hres" as "(Hinv & Hcli & _)".
      iDestruct (gc_inv_agree with "Hinv Hcli") as %[_ Hwf'].
      iModIntro. iSplitL "Hinv"; [done | iSplitL "Hcli"; [done | by iPureIntro]].
  Qed.

End IrisGcLogic.
