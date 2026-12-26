(** FV-3a: Abstract Generational Cheney Copying + Mark-Sweep GC Model.

    Directly mirrors `runtime/native/keel_gc_core.{h,c}` and `runtime/native/keel_gc.c`:
    - Split nursery (bump-allocated) and old-gen (linked-list) heaps with
      disjoint locations (`loc := positive`).
    - Exact object header flags (`OLD`, `MARKED`, `REMEMBERED`, `FORWARDED`).
    - First-class fat handles (`GVFatHandle base off len`, mirroring
      `KeelGcCoreFatHandle` / `KeelObjSlice`) whose `base` pointer is rewritten
      identically to `GVObj base` across evacuation while preserving `(off, len)`.
    - Explicit shadow-frame root stacks (`gc_frames`), write-barrier remembered
      set (`gc_remset`), Cheney evacuation worklist (`scan < length worklist`),
      nursery `0xDE` poison / clear, and old-gen mark-sweep. *)

From stdpp Require Import gmap list numbers.

Module KeelGcModel.

Definition loc := positive.

Inductive gc_val : Type :=
| GVScalar (n : Z)
| GVObj (l : loc)
| GVFatHandle (base : loc) (off len : nat).

Global Instance gc_val_eq_dec : EqDecision gc_val.
Proof. solve_decision. Defined.

Definition val_loc (v : gc_val) : option loc :=
  match v with
  | GVScalar _ => None
  | GVObj l => Some l
  | GVFatHandle base _ _ => Some base
  end.

Definition map_val (φ : loc -> loc) (v : gc_val) : gc_val :=
  match v with
  | GVScalar n => GVScalar n
  | GVObj l => GVObj (φ l)
  | GVFatHandle base off len => GVFatHandle (φ base) off len
  end.

Definition map_vals (φ : loc -> loc) (vs : list gc_val) : list gc_val :=
  map (map_val φ) vs.

Definition map_frames (φ : loc -> loc) (fs : list (list gc_val)) : list (list gc_val) :=
  map (map_vals φ) fs.

Record gc_obj : Type := mkGcObj {
  obj_kind       : nat;
  obj_old        : bool;
  obj_marked     : bool;
  obj_remembered : bool;
  obj_fwd        : option loc;
  obj_fields     : list gc_val;
}.

Record gc_state : Type := mkGcState {
  gc_nursery  : gmap loc gc_obj;
  gc_old      : gmap loc gc_obj;
  gc_remset   : gset loc;
  gc_frames   : list (list gc_val);
  gc_poisoned : bool;
}.

Definition empty_gc_state : gc_state :=
  mkGcState ∅ ∅ ∅ [] false.

(* Combined logical heap view: nursery ∪ old (disjoint by invariant). *)
Definition all_heap (s : gc_state) : gmap loc gc_obj :=
  s.(gc_nursery) ∪ s.(gc_old).

Definition heap_lookup (h_n h_o : gmap loc gc_obj) (l : loc) : option gc_obj :=
  match h_n !! l with
  | Some o => Some o
  | None => h_o !! l
  end.

(* -------------------------------------------------------------------------- *)
(* Core Well-Formedness & Reachability Predicates                             *)
(* -------------------------------------------------------------------------- *)

Definition val_in_dom (D : gset loc) (v : gc_val) : Prop :=
  match val_loc v with
  | None => True
  | Some l => l ∈ D
  end.

Definition vals_in_dom (D : gset loc) (vs : list gc_val) : Prop :=
  Forall (val_in_dom D) vs.

Definition frames_in_dom (D : gset loc) (fs : list (list gc_val)) : Prop :=
  Forall (vals_in_dom D) fs.

Definition val_in_heap (s : gc_state) (v : gc_val) : Prop :=
  val_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) v.

Definition disjoint_gens (s : gc_state) : Prop :=
  dom s.(gc_nursery) ## dom s.(gc_old).

Definition nursery_flags_wf (s : gc_state) : Prop :=
  forall l o, s.(gc_nursery) !! l = Some o ->
    o.(obj_old) = false ∧
    o.(obj_marked) = false ∧
    o.(obj_remembered) = false ∧
    o.(obj_fwd) = None.

Definition old_flags_wf (s : gc_state) : Prop :=
  forall l o, s.(gc_old) !! l = Some o ->
    o.(obj_old) = true ∧
    o.(obj_marked) = false ∧
    o.(obj_fwd) = None ∧
    (o.(obj_remembered) = true <-> l ∈ s.(gc_remset)).

Definition remset_subset_old (s : gc_state) : Prop :=
  s.(gc_remset) ⊆ dom s.(gc_old).

Definition remset_complete (s : gc_state) : Prop :=
  forall l o v c,
    s.(gc_old) !! l = Some o ->
    v ∈ o.(obj_fields) ->
    val_loc v = Some c ->
    c ∈ dom s.(gc_nursery) ->
    l ∈ s.(gc_remset).

Definition no_dangling (s : gc_state) : Prop :=
  let D := dom s.(gc_nursery) ∪ dom s.(gc_old) in
  frames_in_dom D s.(gc_frames) ∧
  (forall l o, s.(gc_nursery) !! l = Some o -> vals_in_dom D o.(obj_fields)) ∧
  (forall l o, s.(gc_old) !! l = Some o -> vals_in_dom D o.(obj_fields)).

Record gc_wf (s : gc_state) : Prop := mkGcWf {
  wf_disjoint   : disjoint_gens s;
  wf_nursery    : nursery_flags_wf s;
  wf_old        : old_flags_wf s;
  wf_rem_sub    : remset_subset_old s;
  wf_rem_comp   : remset_complete s;
  wf_no_dangle  : no_dangling s;
}.

(* Direct heap edge and reflexive-transitive reachability from shadow frames *)
Definition root_loc (fs : list (list gc_val)) (l : loc) : Prop :=
  exists fr v, fr ∈ fs ∧ v ∈ fr ∧ val_loc v = Some l.

Definition heap_edge (h : gmap loc gc_obj) (l1 l2 : loc) : Prop :=
  exists o v, h !! l1 = Some o ∧ v ∈ o.(obj_fields) ∧ val_loc v = Some l2.

Inductive reachable_from (h : gmap loc gc_obj) : loc -> loc -> Prop :=
| reach_refl l : reachable_from h l l
| reach_step l1 l2 l3 :
    heap_edge h l1 l2 ->
    reachable_from h l2 l3 ->
    reachable_from h l1 l3.

Definition reachable (s : gc_state) (l : loc) : Prop :=
  exists r, root_loc s.(gc_frames) r ∧ reachable_from (all_heap s) r l.

(* Reachable heap graph isomorphism via an injection φ : loc -> loc.
   Preserves:
   - exact shadow-frame root & fat-handle values (base rewritten by φ; off, len unchanged)
   - object existence, obj_kind, and exact mapped field lists for all reachable objects
   - pointer identity (injectivity of φ on all reachable locations). *)
Record heap_iso (φ : loc -> loc) (s1 s2 : gc_state) : Prop := mkHeapIso {
  iso_frames : s2.(gc_frames) = map_frames φ s1.(gc_frames);
  iso_inj    : forall l1 l2, reachable s1 l1 -> reachable s1 l2 -> φ l1 = φ l2 -> l1 = l2;
  iso_objs   : forall l o1,
    reachable s1 l ->
    (all_heap s1) !! l = Some o1 ->
    exists o2,
      (all_heap s2) !! (φ l) = Some o2 ∧
      o2.(obj_kind) = o1.(obj_kind) ∧
      o2.(obj_fields) = map_vals φ o1.(obj_fields);
}.

(* -------------------------------------------------------------------------- *)
(* Mutator Operations: Nursery Alloc & Write-Barriered Field Update           *)
(* -------------------------------------------------------------------------- *)

Definition update_list {A : Type} (i : nat) (x : A) (xs : list A) : list A :=
  <[i := x]> xs.

(* Allocate a fresh nursery object (mirrors keel_gc_core_nursery_alloc)
   and pin its reference into the top shadow frame (or a fresh root frame). *)
Definition alloc_nursery_step (s : gc_state) (l : loc) (kind : nat) (fields : list gc_val)
    (s' : gc_state) : Prop :=
  l ∉ dom s.(gc_nursery) ∪ dom s.(gc_old) ∧
  vals_in_dom (dom s.(gc_nursery) ∪ dom s.(gc_old)) fields ∧
  let obj := mkGcObj kind false false false None fields in
  let frames' :=
    match s.(gc_frames) with
    | [] => [[GVObj l]]
    | fr :: rest => (GVObj l :: fr) :: rest
    end in
  s' = mkGcState (<[l := obj]> s.(gc_nursery)) s.(gc_old) s.(gc_remset) frames' false.

(* Pop a root slot from the top shadow frame (or pop an empty frame), modeling
   lexical scope exit / function return so unreachable objects become eligible
   for major-GC mark-sweep reclamation. *)
Definition pop_root_step (s : gc_state) (s' : gc_state) : Prop :=
  match s.(gc_frames) with
  | [] => False
  | [] :: rest =>
      s' = mkGcState s.(gc_nursery) s.(gc_old) s.(gc_remset) rest s.(gc_poisoned)
  | (_ :: fr_tail) :: rest =>
      s' = mkGcState s.(gc_nursery) s.(gc_old) s.(gc_remset) (fr_tail :: rest) s.(gc_poisoned)
  end.

(* Allocate a scoped fat-handle (offset, len) rooted in the shadow frame
   pointing to an existing live object `base`. *)
Definition root_fat_handle_step (s : gc_state) (base : loc) (off len : nat)
    (s' : gc_state) : Prop :=
  base ∈ dom s.(gc_nursery) ∪ dom s.(gc_old) ∧
  let fh := GVFatHandle base off len in
  let frames' :=
    match s.(gc_frames) with
    | [] => [[fh]]
    | fr :: rest => (fh :: fr) :: rest
    end in
  s' = mkGcState s.(gc_nursery) s.(gc_old) s.(gc_remset) frames' s.(gc_poisoned).

(* Pure functional write barrier mirroring `keel_gc_core_write_barrier`:
   if owner is OLD and child is in NURSERY, mark owner REMEMBERED and add to remset. *)
Definition write_barrier_needed (s : gc_state) (owner : loc) (v : gc_val) : bool :=
  match s.(gc_old) !! owner, val_loc v with
  | Some _, Some c => bool_decide (c ∈ dom s.(gc_nursery))
  | _, _ => false
  end.

Definition write_field_with_barrier (s : gc_state) (owner : loc) (idx : nat) (v : gc_val)
    (s' : gc_state) : Prop :=
  val_in_heap s v ∧
  match s.(gc_nursery) !! owner with
  | Some o =>
      let o' := mkGcObj o.(obj_kind) o.(obj_old) o.(obj_marked) o.(obj_remembered) o.(obj_fwd)
                  (update_list idx v o.(obj_fields)) in
      s' = mkGcState (<[owner := o']> s.(gc_nursery)) s.(gc_old) s.(gc_remset)
                     s.(gc_frames) s.(gc_poisoned)
  | None =>
      match s.(gc_old) !! owner with
      | Some o =>
          let record := write_barrier_needed s owner v in
          let rem' := if record then {[owner]} ∪ s.(gc_remset) else s.(gc_remset) in
          let is_rem' := orb o.(obj_remembered) record in
          let o' := mkGcObj o.(obj_kind) true o.(obj_marked) is_rem' None
                      (update_list idx v o.(obj_fields)) in
          s' = mkGcState s.(gc_nursery) (<[owner := o']> s.(gc_old)) rem'
                         s.(gc_frames) s.(gc_poisoned)
      | None => False
      end
  end.

(* -------------------------------------------------------------------------- *)
(* Minor Cheney Copying GC (mirrors keel_gc_core_{forward_slot,               *)
(* rewrite_fat_handle, cheney_next, poison_nursery})                          *)
(* -------------------------------------------------------------------------- *)

(* Pick a deterministic fresh location strictly outside a finite set D. *)
Definition fresh_loc (D : gset loc) : loc :=
  Pos.succ (foldr Pos.max 1%positive (elements D)).

Record cheney_state : Type := mkCheney {
  ch_nursery  : gmap loc gc_obj;
  ch_old      : gmap loc gc_obj;
  ch_fwd      : gmap loc loc;
  ch_worklist : list loc;
  ch_scan     : nat;
}.

(* Forward a single location `l` (mirrors `keel_gc_core_forward_slot`). *)
Definition forward_loc (st : cheney_state) (l : loc) : cheney_state * loc :=
  match st.(ch_nursery) !! l with
  | None => (st, l) (* already in old-gen *)
  | Some src =>
      match src.(obj_fwd) with
      | Some dst => (st, dst) (* already forwarded *)
      | None =>
          let dst := fresh_loc (dom st.(ch_nursery) ∪ dom st.(ch_old)) in
          let promoted := mkGcObj src.(obj_kind) true false false None src.(obj_fields) in
          let src_fwd := mkGcObj src.(obj_kind) false false false (Some dst) src.(obj_fields) in
          let st' := mkCheney
                       (<[l := src_fwd]> st.(ch_nursery))
                       (<[dst := promoted]> st.(ch_old))
                       (<[l := dst]> st.(ch_fwd))
                       (st.(ch_worklist) ++ [dst])
                       st.(ch_scan) in
          (st', dst)
      end
  end.

(* Rewrite a value slot, handling both GVObj and GVFatHandle (base, off, len).
   Mirrors `keel_gc_core_forward_slot` + `keel_gc_core_rewrite_fat_handle`. *)
Definition forward_val (st : cheney_state) (v : gc_val) : cheney_state * gc_val :=
  match v with
  | GVScalar n => (st, GVScalar n)
  | GVObj l =>
      let '(st', l') := forward_loc st l in
      (st', GVObj l')
  | GVFatHandle base off len =>
      let '(st', base') := forward_loc st base in
      (st', GVFatHandle base' off len)
  end.

Fixpoint forward_vals (st : cheney_state) (vs : list gc_val) : cheney_state * list gc_val :=
  match vs with
  | [] => (st, [])
  | v :: rest =>
      let '(st1, v') := forward_val st v in
      let '(st2, rest') := forward_vals st1 rest in
      (st2, v' :: rest')
  end.

Fixpoint forward_frames (st : cheney_state) (fs : list (list gc_val)) : cheney_state * list (list gc_val) :=
  match fs with
  | [] => (st, [])
  | fr :: rest =>
      let '(st1, fr') := forward_vals st fr in
      let '(st2, rest') := forward_frames st1 rest in
      (st2, fr' :: rest')
  end.

(* Scan remembered-set old objects: rewrite their nursery-pointing slots and
   clear their REMEMBERED flag. *)
Definition scan_remset_one (st : cheney_state) (l : loc) : cheney_state :=
  match st.(ch_old) !! l with
  | None => st
  | Some o =>
      let '(st1, fields') := forward_vals st o.(obj_fields) in
      let o' := mkGcObj o.(obj_kind) true false false None fields' in
      mkCheney st1.(ch_nursery) (<[l := o']> st1.(ch_old)) st1.(ch_fwd)
               st1.(ch_worklist) st1.(ch_scan)
  end.

Fixpoint scan_remset_list (st : cheney_state) (ls : list loc) : cheney_state :=
  match ls with
  | [] => st
  | l :: rest => scan_remset_list (scan_remset_one st l) rest
  end.

(* One Cheney worklist scan step: mirrors `keel_gc_core_cheney_next` (`scan < free`). *)
Definition cheney_step_once (st : cheney_state) : cheney_state :=
  match st.(ch_worklist) !! st.(ch_scan) with
  | None => st
  | Some cur =>
      match st.(ch_old) !! cur with
      | None => mkCheney st.(ch_nursery) st.(ch_old) st.(ch_fwd) st.(ch_worklist) (S st.(ch_scan))
      | Some o =>
          let '(st1, fields') := forward_vals st o.(obj_fields) in
          let o' := mkGcObj o.(obj_kind) true false false None fields' in
          mkCheney st1.(ch_nursery) (<[cur := o']> st1.(ch_old)) st1.(ch_fwd)
                   st1.(ch_worklist) (S st1.(ch_scan))
      end
  end.

Fixpoint cheney_loop (fuel : nat) (st : cheney_state) : cheney_state :=
  match fuel with
  | 0 => st
  | S fuel' =>
      if decide (st.(ch_scan) < length st.(ch_worklist))%nat then
        cheney_loop fuel' (cheney_step_once st)
      else st
  end.

(* Clear remembered flag on every old object (post-minor-GC, nursery is empty). *)
Definition clear_rem_obj (o : gc_obj) : gc_obj :=
  mkGcObj o.(obj_kind) true false false None o.(obj_fields).

(* Complete minor GC cycle:
   1. Forward all shadow-frame roots (including fat handles)
   2. Scan all remembered-set old objects
   3. Run Cheney worklist until scan = length worklist
   4. Clear & poison nursery (gc_nursery := ∅, gc_poisoned := true) and clear remset. *)
Definition minor_gc_with_map (s : gc_state) : gc_state * gmap loc loc :=
  let st0 := mkCheney s.(gc_nursery) s.(gc_old) ∅ [] 0 in
  let '(st1, frames') := forward_frames st0 s.(gc_frames) in
  let st2 := scan_remset_list st1 (elements s.(gc_remset)) in
  (* Fuel: at most |nursery| objects can ever be enqueued on ch_worklist *)
  let st3 := cheney_loop (size s.(gc_nursery)) st2 in
  let old_final := clear_rem_obj <$> st3.(ch_old) in
  (mkGcState ∅ old_final ∅ frames' true, st3.(ch_fwd)).

Definition minor_gc (s : gc_state) : gc_state :=
  fst (minor_gc_with_map s).

Definition minor_gc_phi (fwd : gmap loc loc) (l : loc) : loc :=
  match fwd !! l with
  | Some l' => l'
  | None => l
  end.

(* -------------------------------------------------------------------------- *)
(* Major Old-Gen Mark-Sweep GC (mirrors keel_gc_core_{mark_slot, sweep_step}) *)
(* -------------------------------------------------------------------------- *)

(* Reachability-based mark set on old-gen (computable via BFS worklist). *)
Definition mark_one_loc (old : gmap loc gc_obj) (marked : gset loc) (wl : list loc) (l : loc)
    : gset loc * list loc :=
  match old !! l with
  | None => (marked, wl)
  | Some _ =>
      if decide (l ∈ marked) then (marked, wl)
      else ({[l]} ∪ marked, wl ++ [l])
  end.

Fixpoint mark_vals (old : gmap loc gc_obj) (marked : gset loc) (wl : list loc) (vs : list gc_val)
    : gset loc * list loc :=
  match vs with
  | [] => (marked, wl)
  | v :: rest =>
      let '(m1, w1) :=
        match val_loc v with
        | None => (marked, wl)
        | Some l => mark_one_loc old marked wl l
        end in
      mark_vals old m1 w1 rest
  end.

Fixpoint mark_frames (old : gmap loc gc_obj) (marked : gset loc) (wl : list loc)
    (fs : list (list gc_val)) : gset loc * list loc :=
  match fs with
  | [] => (marked, wl)
  | fr :: rest =>
      let '(m1, w1) := mark_vals old marked wl fr in
      mark_frames old m1 w1 rest
  end.

Fixpoint mark_loop (fuel : nat) (old : gmap loc gc_obj) (marked : gset loc) (wl : list loc)
    : gset loc :=
  match fuel, wl with
  | 0, _ | _, [] => marked
  | S fuel', cur :: rest =>
      match old !! cur with
      | None => mark_loop fuel' old marked rest
      | Some o =>
          let '(m1, w1) := mark_vals old marked rest o.(obj_fields) in
          mark_loop fuel' old m1 w1
      end
  end.

(* Sweep step mirrors `keel_gc_core_sweep_step`:
   retain only marked objects (clearing obj_marked := false), reclaim unmarked. *)
Definition sweep_old (old : gmap loc gc_obj) (marked : gset loc) : gmap loc gc_obj :=
  filter (fun '(l, _) => l ∈ marked) (clear_rem_obj <$> old).

(* Major GC cycle: first evacuate nursery via minor_gc (just like keel_gc.c
   major collection), then mark from shadow frames and sweep unmarked old objects. *)
Definition major_gc_on_old (s : gc_state) : gc_state :=
  let '(m0, wl0) := mark_frames s.(gc_old) ∅ [] s.(gc_frames) in
  let marked := mark_loop (size s.(gc_old)) s.(gc_old) m0 wl0 in
  let old' := sweep_old s.(gc_old) marked in
  mkGcState ∅ old' ∅ s.(gc_frames) true.

Definition major_gc (s : gc_state) : gc_state :=
  major_gc_on_old (minor_gc s).

(* -------------------------------------------------------------------------- *)
(* Multi-Step GC Mutator + Collector Transition Relation                      *)
(* -------------------------------------------------------------------------- *)

Inductive gc_step : gc_state -> gc_state -> Prop :=
| GcStepAlloc s l kind fields s' :
    alloc_nursery_step s l kind fields s' ->
    gc_step s s'
| GcStepFatHandle s base off len s' :
    root_fat_handle_step s base off len s' ->
    gc_step s s'
| GcStepPopRoot s s' :
    pop_root_step s s' ->
    gc_step s s'
| GcStepWrite s owner idx v s' :
    write_field_with_barrier s owner idx v s' ->
    gc_step s s'
| GcStepMinor s :
    gc_step s (minor_gc s)
| GcStepMajor s :
    gc_step s (major_gc s).

(* -------------------------------------------------------------------------- *)
(* Wave 6.5 Extensions: Leaf Pretenuring & Large-Block Freelist Pool          *)
(* (Models `runtime/native/keel_gc.c` without modifying `keel_gc_core.{h,c}`) *)
(* -------------------------------------------------------------------------- *)

Definition is_leaf_fields (fields : list gc_val) : Prop :=
  Forall (fun v => val_loc v = None) fields.

(* Direct old-gen allocation for large scalar-only leaf objects
   (`KEEL_OBJ_BYTE_BUF`, `KEEL_OBJ_STRING`, `KEEL_OBJ_RAW_BUF`,
    `KEEL_OBJ_I64_ARRAY`, `KEEL_OBJ_F64_ARRAY`): zero pointer fields,
   `KEEL_GC_OLD = true`, disjoint from nursery and prior old live graph. *)
Definition alloc_old_leaf_step (s : gc_state) (l : loc) (kind : nat)
    (fields : list gc_val) (s' : gc_state) : Prop :=
  l ∉ dom s.(gc_nursery) ∪ dom s.(gc_old) ∧
  is_leaf_fields fields ∧
  let obj := mkGcObj kind true false false None fields in
  let frames' :=
    match s.(gc_frames) with
    | [] => [[GVObj l]]
    | fr :: rest => (GVObj l :: fr) :: rest
    end in
  s' = mkGcState s.(gc_nursery) (<[l := obj]> s.(gc_old)) s.(gc_remset) frames' s.(gc_poisoned).

Definition KEEL_POISON_BYTE : nat := 222%nat. (* 0xDE *)

Record pool_block : Type := mkPoolBlock {
  pb_loc   : loc;
  pb_size  : nat;
  pb_kind  : nat;
  pb_flags : nat;
}.

Definition pool_total_bytes (pool : list pool_block) : nat :=
  fold_right (fun pb acc => pb.(pb_size) + acc) 0%nat pool.

Definition pool_block_wf (s : gc_state) (pb : pool_block) : Prop :=
  pb.(pb_kind) = KEEL_POISON_BYTE ∧
  pb.(pb_flags) = KEEL_POISON_BYTE ∧
  (pb.(pb_size) > 0)%nat ∧
  (pb.(pb_size) mod 8 = 0)%nat ∧
  pb.(pb_loc) ∉ dom s.(gc_nursery) ∪ dom s.(gc_old).

Definition large_pool_wf (s : gc_state) (pool : list pool_block) : Prop :=
  NoDup (map pb_loc pool) ∧
  Forall (pool_block_wf s) pool.

Definition pool_push_swept (l : loc) (sz : nat) (pool : list pool_block) : list pool_block :=
  mkPoolBlock l sz KEEL_POISON_BYTE KEEL_POISON_BYTE :: pool.

Fixpoint pool_alloc_exact (req_sz : nat) (pool : list pool_block)
    : option pool_block * list pool_block :=
  match pool with
  | [] => (None, [])
  | pb :: rest =>
      if decide (pb.(pb_size) = req_sz) then (Some pb, rest)
      else
        let '(res, rest') := pool_alloc_exact req_sz rest in
        (res, pb :: rest')
  end.

Definition pool_trim (keep : nat) (pool : list pool_block) : list pool_block :=
  firstn keep pool.

Definition pool_drain (_ : list pool_block) : list pool_block := [].

End KeelGcModel.
