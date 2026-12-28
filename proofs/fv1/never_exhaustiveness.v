(** FV-1 Extension (Stage v0.9b): Formal Soundness of `Never`, Structural
    Uninhabitedness, Option 2 Bottom-Subtyping Boundary, Maranget Pattern
    Exhaustiveness, Opacity Encapsulation, Impossible-Arm Unreachability,
    Core Match Progress/Preservation, and Suspending-Guard Disjoint Epochs.

    Pure constructive Stdlib Rocq 9.1.1 proof: zero unproven obligations,
    zero axioms (`Closed under the global context`), fully kernel-checked by
    `coqchk`. *)

From Stdlib Require Import String Bool List Arith ZArith Lia Utf8.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Module KeelNeverExhaustiveness.

(* -------------------------------------------------------------------------- *)
(* 1. Core Types, Nominal Schemas with Opacity, and Closed Semantic Values    *)
(* -------------------------------------------------------------------------- *)

Inductive nty : Type :=
| NTUnit
| NTBool
| NTInt
| NTNever
| NTOption (t : nty)
| NTResult (ok err : nty)
| NTTuple (ts : list nty)
| NTFn (params : list nty) (ret : nty)
| NTRecord (name : string) (args : list nty)
| NTEnum (name : string) (args : list nty)
| NTVar (x : string).

Inductive nschema : Type :=
| NSRecord (tparams : list string) (fields : list nty) (is_opaque : bool) (owner : string)
| NSEnum (tparams : list string) (ctors : list (string * list nty)) (is_opaque : bool) (owner : string).

Definition nenv := list (string * nschema).

Definition str_eqb (a b : string) : bool :=
  if string_dec a b then true else false.

Lemma str_eqb_eq (a b : string) : str_eqb a b = true <-> a = b.
Proof.
  unfold str_eqb. destruct (string_dec a b); split; intros H; try congruence; try reflexivity.
Qed.

Lemma str_eqb_refl (a : string) : str_eqb a a = true.
Proof.
  apply str_eqb_eq. reflexivity.
Qed.

Fixpoint lookup_schema (name : string) (Σ : nenv) : option nschema :=
  match Σ with
  | [] => None
  | (k, s) :: rest => if str_eqb name k then Some s else lookup_schema name rest
  end.

Fixpoint lookup_tvar (x : string) (sub : list (string * nty)) : option nty :=
  match sub with
  | [] => None
  | (k, t) :: rest => if str_eqb x k then Some t else lookup_tvar x rest
  end.

Fixpoint subst_nty (sub : list (string * nty)) (t : nty) : nty :=
  match t with
  | NTUnit | NTBool | NTInt | NTNever => t
  | NTOption a => NTOption (subst_nty sub a)
  | NTResult a b => NTResult (subst_nty sub a) (subst_nty sub b)
  | NTTuple ts => NTTuple (map (subst_nty sub) ts)
  | NTFn ps r => NTFn (map (subst_nty sub) ps) (subst_nty sub r)
  | NTRecord n args => NTRecord n (map (subst_nty sub) args)
  | NTEnum n args => NTEnum n (map (subst_nty sub) args)
  | NTVar x =>
      match lookup_tvar x sub with
      | Some t' => t'
      | None => NTVar x
      end
  end.

Fixpoint nty_eqb (a b : nty) : bool :=
  match a, b with
  | NTUnit, NTUnit | NTBool, NTBool | NTInt, NTInt | NTNever, NTNever => true
  | NTOption x, NTOption y => nty_eqb x y
  | NTResult a1 a2, NTResult b1 b2 => andb (nty_eqb a1 b1) (nty_eqb a2 b2)
  | NTTuple xs, NTTuple ys =>
      (fix go l1 l2 :=
         match l1, l2 with
         | [], [] => true
         | x :: r1, y :: r2 => andb (nty_eqb x y) (go r1 r2)
         | _, _ => false
         end) xs ys
  | NTFn ps1 r1, NTFn ps2 r2 =>
      andb
        ((fix go l1 l2 :=
            match l1, l2 with
            | [], [] => true
            | x :: r1, y :: r2 => andb (nty_eqb x y) (go r1 r2)
            | _, _ => false
            end) ps1 ps2)
        (nty_eqb r1 r2)
  | NTRecord n1 xs, NTRecord n2 ys | NTEnum n1 xs, NTEnum n2 ys =>
      andb (str_eqb n1 n2)
        ((fix go l1 l2 :=
            match l1, l2 with
            | [], [] => true
            | x :: r1, y :: r2 => andb (nty_eqb x y) (go r1 r2)
            | _, _ => false
            end) xs ys)
  | NTVar x, NTVar y => str_eqb x y
  | _, _ => false
  end.

Fixpoint nty_size (t : nty) : nat :=
  match t with
  | NTUnit | NTBool | NTInt | NTNever | NTVar _ => 1
  | NTOption a => S (nty_size a)
  | NTResult a b => S (nty_size a + nty_size b)
  | NTTuple ts => S ((fix go l := match l with [] => 0 | x :: r => nty_size x + go r end) ts)
  | NTFn ps r => S ((fix go l := match l with [] => 0 | x :: r' => nty_size x + go r' end) ps + nty_size r)
  | NTRecord _ args | NTEnum _ args =>
      S ((fix go l := match l with [] => 0 | x :: r => nty_size x + go r end) args)
  end.

Lemma nty_eqb_refl_sz : forall n t, nty_size t <= n -> nty_eqb t t = true.
Proof.
  induction n as [|n IH]; intros t Hsz.
  - destruct t; simpl in Hsz; lia.
  - destruct t; simpl in *; try reflexivity; try apply str_eqb_refl.
    + apply IH; lia.
    + apply andb_true_iff; split; apply IH; lia.
    + induction ts as [|x r IHr]; simpl in *; [reflexivity|].
      apply andb_true_iff; split; [apply IH; lia | apply IHr; lia].
    + apply andb_true_iff; split.
      * induction params as [|x r IHr]; simpl in *; [reflexivity|].
        apply andb_true_iff; split; [apply IH; lia | apply IHr; lia].
      * apply IH; lia.
    + apply andb_true_iff; split; [apply str_eqb_refl|].
      induction args as [|x r IHr]; simpl in *; [reflexivity|].
      apply andb_true_iff; split; [apply IH; lia | apply IHr; lia].
    + apply andb_true_iff; split; [apply str_eqb_refl|].
      induction args as [|x r IHr]; simpl in *; [reflexivity|].
      apply andb_true_iff; split; [apply IH; lia | apply IHr; lia].
Qed.

Lemma nty_eqb_refl (t : nty) : nty_eqb t t = true.
Proof.
  eapply nty_eqb_refl_sz; exact (le_n _).
Qed.

Lemma nty_eqb_sound_sz : forall n a b, nty_size a <= n -> nty_eqb a b = true -> a = b.
Proof.
  induction n as [|n IH]; intros a b Hsz Heq.
  - destruct a; simpl in Hsz; lia.
  - destruct a, b; simpl in *; try discriminate; try reflexivity.
    + f_equal. apply IH; [lia | exact Heq].
    + apply andb_true_iff in Heq as [H1 H2]. f_equal; apply IH; try lia; assumption.
    + f_equal. revert ts0 Heq. induction ts as [|x r IHr]; intros [|y r2] Heq; simpl in *; try discriminate; try reflexivity.
      apply andb_true_iff in Heq as [Hx Hr]. f_equal; [apply IH; [lia | exact Hx] | apply IHr; [lia | exact Hr]].
    + apply andb_true_iff in Heq as [Hp Hr]. f_equal.
      * revert params0 Hp. induction params as [|x r IHr]; intros [|y r2] Hp; simpl in *; try discriminate; try reflexivity.
        apply andb_true_iff in Hp as [Hx Hrest]. f_equal; [apply IH; [lia | exact Hx] | apply IHr; [lia | exact Hrest]].
      * apply IH; [lia | exact Hr].
    + apply andb_true_iff in Heq as [Hn Ha]. apply str_eqb_eq in Hn; subst. f_equal.
      revert args0 Ha. induction args as [|x r IHr]; intros [|y r2] Ha; simpl in *; try discriminate; try reflexivity.
      apply andb_true_iff in Ha as [Hx Hrest]. f_equal; [apply IH; [lia | exact Hx] | apply IHr; [lia | exact Hrest]].
    + apply andb_true_iff in Heq as [Hn Ha]. apply str_eqb_eq in Hn; subst. f_equal.
      revert args0 Ha. induction args as [|x r IHr]; intros [|y r2] Ha; simpl in *; try discriminate; try reflexivity.
      apply andb_true_iff in Ha as [Hx Hrest]. f_equal; [apply IH; [lia | exact Hx] | apply IHr; [lia | exact Hrest]].
    + apply str_eqb_eq in Heq; subst; reflexivity.
Qed.

Lemma nty_eqb_eq (a b : nty) : nty_eqb a b = true <-> a = b.
Proof.
  split; [eapply nty_eqb_sound_sz; exact (le_n _) | intros ->; apply nty_eqb_refl].
Qed.

Fixpoint nty_mem (t : nty) (xs : list nty) : bool :=
  match xs with
  | [] => false
  | y :: rest => orb (nty_eqb t y) (nty_mem t rest)
  end.

Lemma nty_mem_In (t : nty) (xs : list nty) : nty_mem t xs = true <-> In t xs.
Proof.
  induction xs as [|y rest IH]; simpl.
  - split; [discriminate | contradiction].
  - rewrite orb_true_iff, nty_eqb_eq, IH.
    split; intros [H | H]; [left; symmetry; exact H | right; exact H | left; symmetry; exact H | right; exact H].
Qed.

(* Closed semantic values — notably, there is NO value constructor for NTNever. *)
Inductive nval : Type :=
| NVUnit
| NVBool (b : bool)
| NVInt (z : Z)
| NVNone
| NVSome (v : nval)
| NVOk (v : nval)
| NVErr (v : nval)
| NVTuple (vs : list nval)
| NVClosure
| NVRecord (name : string) (vs : list nval)
| NVEnum (name tag : string) (vs : list nval)
| NVOpaque.

(* Step/height-indexed inductive typing of closed values.
   Every compound value strictly increases height from its children. *)
Inductive val_has_ty_h (Σ : nenv) : nat -> nval -> nty -> Prop :=
| VHT_Unit :
    val_has_ty_h Σ 0 NVUnit NTUnit
| VHT_Bool b :
    val_has_ty_h Σ 0 (NVBool b) NTBool
| VHT_Int z :
    val_has_ty_h Σ 0 (NVInt z) NTInt
| VHT_None t :
    val_has_ty_h Σ 0 NVNone (NTOption t)
| VHT_Some h v t :
    val_has_ty_h Σ h v t ->
    val_has_ty_h Σ (S h) (NVSome v) (NTOption t)
| VHT_Ok h v ok err :
    val_has_ty_h Σ h v ok ->
    val_has_ty_h Σ (S h) (NVOk v) (NTResult ok err)
| VHT_Err h v ok err :
    val_has_ty_h Σ h v err ->
    val_has_ty_h Σ (S h) (NVErr v) (NTResult ok err)
| VHT_Tuple h vs ts :
    Forall2 (fun v t => exists h', h' <= h /\ val_has_ty_h Σ h' v t) vs ts ->
    val_has_ty_h Σ (S h) (NVTuple vs) (NTTuple ts)
| VHT_Fn ps r :
    val_has_ty_h Σ 0 NVClosure (NTFn ps r)
| VHT_Var x :
    val_has_ty_h Σ 0 NVOpaque (NTVar x)
| VHT_Record h name args vs tparams flds is_op owner :
    lookup_schema name Σ = Some (NSRecord tparams flds is_op owner) ->
    length args = length tparams ->
    Forall2 (fun v ft => exists h', h' <= h /\ val_has_ty_h Σ h' v ft)
            vs (map (subst_nty (combine tparams args)) flds) ->
    val_has_ty_h Σ (S h) (NVRecord name vs) (NTRecord name args)
| VHT_Enum h name args tag vs tparams ctors payload_tys is_op owner :
    lookup_schema name Σ = Some (NSEnum tparams ctors is_op owner) ->
    length args = length tparams ->
    In (tag, payload_tys) ctors ->
    Forall2 (fun v ft => exists h', h' <= h /\ val_has_ty_h Σ h' v ft)
            vs (map (subst_nty (combine tparams args)) payload_tys) ->
    val_has_ty_h Σ (S h) (NVEnum name tag vs) (NTEnum name args).

Definition val_has_ty (Σ : nenv) (v : nval) (t : nty) : Prop :=
  exists h, val_has_ty_h Σ h v t.

Lemma val_has_ty_h_never_absurd Σ h v :
  ~ val_has_ty_h Σ h v NTNever.
Proof.
  intros H. inversion H.
Qed.

Lemma val_has_ty_never_absurd Σ v :
  ~ val_has_ty Σ v NTNever.
Proof.
  intros [h H]. exact (val_has_ty_h_never_absurd Σ h v H).
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Structural Uninhabitedness Checker & Constructive Soundness Theorem     *)
(* -------------------------------------------------------------------------- *)

(* Models `compiler/check/conformance_uninhabited.keel` & `docs/spec.md` §4.3:
   - `fuel = 0` falls back conservatively to `false` (assumed inhabited).
   - `opaque` nominals outside their defining module return `false` (assumed inhabited).
   - `NTFn`, `NTOption`, `NTVar`, and primitives are inhabited (`false`).
   - `visiting` treats pure self-referential cycles conservatively as inhabited
     (`false`), while independent empty components (`Never`, `Void`) still
     propagate through cycles (e.g., `record Dead(self: Dead, x: Never)`). *)
Fixpoint is_uninhabited (fuel : nat) (Σ : nenv) (cur_mod : string)
    (visiting : list nty) (t : nty) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
      if nty_mem t visiting then false
      else
        match t with
        | NTNever => true
        | NTUnit | NTBool | NTInt | NTOption _ | NTFn _ _ | NTVar _ => false
        | NTResult ok err =>
            andb (is_uninhabited fuel' Σ cur_mod visiting ok)
                 (is_uninhabited fuel' Σ cur_mod visiting err)
        | NTTuple ts =>
            existsb (is_uninhabited fuel' Σ cur_mod visiting) ts
        | NTRecord name args =>
            match lookup_schema name Σ with
            | Some (NSRecord tparams flds is_op owner) =>
                if andb is_op (negb (str_eqb cur_mod owner)) then false
                else if Nat.eqb (length args) (length tparams) then
                  let inst := map (subst_nty (combine tparams args)) flds in
                  existsb (is_uninhabited fuel' Σ cur_mod (t :: visiting)) inst
                else false
            | _ => false
            end
        | NTEnum name args =>
            match lookup_schema name Σ with
            | Some (NSEnum tparams ctors is_op owner) =>
                if andb is_op (negb (str_eqb cur_mod owner)) then false
                else if Nat.eqb (length args) (length tparams) then
                  let sub := combine tparams args in
                  forallb (fun '(_, payload_tys) =>
                             let inst := map (subst_nty sub) payload_tys in
                             existsb (is_uninhabited fuel' Σ cur_mod (t :: visiting)) inst)
                          ctors
                else false
            | _ => false
            end
        end
  end.

Lemma Forall2_In_r {A B : Type} (P : A -> B -> Prop) (xs : list A) (ys : list B) (y : B) :
  Forall2 P xs ys -> In y ys -> exists x, In x xs /\ P x y.
Proof.
  induction 1 as [|a b l1 l2 Hab Hrest IH]; simpl; [contradiction|].
  intros [<- | Hin].
  - exists a; split; [left; reflexivity | exact Hab].
  - destruct (IH Hin) as [x [Hx Hxy]]. exists x; split; [right; exact Hx | exact Hxy].
Qed.

(* Constructive strong-induction soundness proof:
   If no type in `visiting` has a closed value of height <= h,
   and `is_uninhabited fuel Σ cur_mod visiting t = true`,
   then `t` has NO closed value of height h.
   Notably, this handles arbitrary mutual recursion, generic instantiation,
   opaque encapsulation, and conservative fuel fallback with ZERO axioms! *)
Theorem is_uninhabited_sound_h :
  forall h Σ cur_mod fuel visiting t,
    is_uninhabited fuel Σ cur_mod visiting t = true ->
    forall v, ~ val_has_ty_h Σ h v t.
Proof.
  induction h as [h IH] using lt_wf_ind.
  intros Σ cur_mod fuel visiting t Hu v Hval.
  destruct fuel as [|fuel']; simpl in Hu; [discriminate|].
  destruct (nty_mem t visiting) eqn:Hmem; [discriminate|].
  destruct t; try discriminate.
  - (* NTNever *)
    exact (val_has_ty_h_never_absurd Σ h v Hval).
  - (* NTResult *)
    apply andb_true_iff in Hu as [Hu1 Hu2].
    inversion Hval as [| | | | | h0 v0 ok0 err0 Hv0 | h0 v0 ok0 err0 Hv0 | | | | |]; subst.
    + eapply (IH h0 ltac:(lia) Σ cur_mod fuel' visiting _ Hu1 v0 Hv0).
    + eapply (IH h0 ltac:(lia) Σ cur_mod fuel' visiting _ Hu2 v0 Hv0).
  - (* NTTuple *)
    apply existsb_exists in Hu as [ft [Hft_in Hft_u]].
    inversion Hval as [| | | | | | | h0 vs0 ts0 Hf2 | | | |]; subst.
    destruct (Forall2_In_r _ _ _ ft Hf2 Hft_in) as [fv [_ [h' [Hh' Hfv]]]].
    eapply (IH h' ltac:(lia) Σ cur_mod fuel' visiting ft Hft_u fv Hfv).
  - (* NTRecord *)
    inversion Hval as [| | | | | | | | | | h0 nm0 args0 vs0 tparams flds is_op owner Hlu Hlen Hf2 |]; subst.
    rewrite Hlu in Hu.
    destruct (andb is_op (negb (str_eqb cur_mod owner))) eqn:Hop; [discriminate|].
    rewrite Hlen, Nat.eqb_refl in Hu.
    apply existsb_exists in Hu as [ft [Hft_in Hft_u]].
    destruct (Forall2_In_r _ _ _ ft Hf2 Hft_in) as [fv [_ [h' [Hh' Hfv]]]].
    eapply (IH h' ltac:(lia) Σ cur_mod fuel' (NTRecord name args :: visiting) ft Hft_u fv Hfv).
  - (* NTEnum *)
    inversion Hval as [| | | | | | | | | | | h0 nm0 args0 tag vs0 tparams ctors payload_tys is_op owner Hlu Hlen Hctor Hf2]; subst.
    rewrite Hlu in Hu.
    destruct (andb is_op (negb (str_eqb cur_mod owner))) eqn:Hop; [discriminate|].
    rewrite Hlen, Nat.eqb_refl in Hu.
    rewrite forallb_forall in Hu.
    pose proof (Hu (tag, payload_tys) Hctor) as Hctor_u. simpl in Hctor_u.
    apply existsb_exists in Hctor_u as [ft [Hft_in Hft_u]].
    destruct (Forall2_In_r _ _ _ ft Hf2 Hft_in) as [fv [_ [h' [Hh' Hfv]]]].
    eapply (IH h' ltac:(lia) Σ cur_mod fuel' (NTEnum name args :: visiting) ft Hft_u fv Hfv).
Qed.

Theorem is_uninhabited_sound Σ cur_mod fuel t :
  is_uninhabited fuel Σ cur_mod [] t = true ->
  forall v, ~ val_has_ty Σ v t.
Proof.
  intros Hu v [h Hh].
  eapply is_uninhabited_sound_h; [exact Hu | exact Hh].
Qed.

(* Spec §4.3 cycle-conservatism & independent empty-component propagation:
   (1) A pure self-referential cycle `enum Loop { .Wrap(Loop) }` stays
       conservatively inhabited (`false`) for all fuel.
   (2) A cycle with an independent empty field `record Dead(self: Dead, x: Never)`
       is recognized as uninhabited (`true`). *)
Theorem pure_cycle_conservatively_inhabited fuel :
  let Σ_loop : nenv := [("Loop", NSEnum [] [("Wrap", [NTEnum "Loop" []])] false "m")] in
  is_uninhabited fuel Σ_loop "m" [] (NTEnum "Loop" []) = false.
Proof.
  destruct fuel as [|[|fuel']]; reflexivity.
Qed.

Theorem cycle_with_empty_field_uninhabited :
  let Σ_dead : nenv := [("Dead", NSRecord [] [NTRecord "Dead" []; NTNever] false "m")] in
  is_uninhabited 2 Σ_dead "m" [] (NTRecord "Dead" []) = true.
Proof.
  reflexivity.
Qed.

(* Opaque boundary guarantee: an opaque nominal outside its defining module is
   NEVER reported uninhabited, even if its underlying definition is empty. *)
Theorem opaque_external_never_uninhabited Σ cur_mod owner name args fuel :
  cur_mod <> owner ->
  (exists tparams flds, lookup_schema name Σ = Some (NSRecord tparams flds true owner)) \/
  (exists tparams ctors, lookup_schema name Σ = Some (NSEnum tparams ctors true owner)) ->
  is_uninhabited fuel Σ cur_mod [] (NTRecord name args) = false /\
  is_uninhabited fuel Σ cur_mod [] (NTEnum name args) = false.
Proof.
  intros Hne Hsch.
  assert (Hneqb : str_eqb cur_mod owner = false).
  { destruct (str_eqb cur_mod owner) eqn:E; [apply str_eqb_eq in E; contradiction | reflexivity]. }
  split; destruct fuel as [|fuel']; simpl; try reflexivity;
  destruct Hsch as [[tp [flds Hlu]] | [tp [ctors Hlu]]]; rewrite Hlu; simpl; try rewrite Hneqb; reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Option 2 Clean Bottom-Subtyping Boundary (`nty_fits`)                   *)
(* -------------------------------------------------------------------------- *)

(* Models `t.ty_fits` (and `fv4/ir_ast.v:ir_ty_fits`) under Option 2:
   ONLY `NTNever` is a bottom subtype (covariant through Option, Result,
   Tuple, and Fn return). Nominal uninhabited types (`enum Void {}`,
   `record Dead(x: Never)`) do NOT implicitly coerce to arbitrary types. *)
Fixpoint nty_fits (a b : nty) : bool :=
  if nty_eqb a b then true
  else
    match a, b with
    | NTNever, _ => true
    | NTOption x, NTOption y => nty_fits x y
    | NTResult k1 e1, NTResult k2 e2 => andb (nty_fits k1 k2) (nty_fits e1 e2)
    | NTTuple xs, NTTuple ys =>
        (fix go l1 l2 :=
           match l1, l2 with
           | [], [] => true
           | x :: r1, y :: r2 => andb (nty_fits x y) (go r1 r2)
           | _, _ => false
           end) xs ys
    | NTFn ps1 r1, NTFn ps2 r2 =>
        andb
          ((fix go l1 l2 :=
              match l1, l2 with
              | [], [] => true
              | x :: r1, y :: r2 => andb (nty_eqb x y) (go r1 r2)
              | _, _ => false
              end) ps1 ps2)
          (nty_fits r1 r2)
    | _, _ => false
    end.

Lemma nty_fits_refl (t : nty) : nty_fits t t = true.
Proof.
  pose proof (nty_eqb_refl t) as H.
  destruct t; simpl in *; try rewrite H; reflexivity.
Qed.

Lemma nty_fits_never_bottom (t : nty) : nty_fits NTNever t = true.
Proof.
  destruct t; reflexivity.
Qed.

Lemma nty_fits_preserves_val_h :
  forall h Σ v a b,
    nty_fits a b = true ->
    val_has_ty_h Σ h v a ->
    val_has_ty_h Σ h v b.
Proof.
  induction h as [h IH] using lt_wf_ind.
  intros Σ v a b Hfits Hval.
  destruct (nty_eqb a b) eqn:Heq.
  - apply nty_eqb_eq in Heq; subst; exact Hval.
  - destruct a; [| | | exfalso; exact (val_has_ty_h_never_absurd Σ h v Hval) | | | | | | |];
    destruct b; simpl in Hfits, Heq; try rewrite Heq in Hfits; try discriminate.
    + (* NTOption -> NTOption *)
      inversion Hval as [| | | t0 | h0 v0 t0 Hv0 | | | | | | |]; subst.
      * constructor.
      * constructor. eapply IH; [lia | exact Hfits | exact Hv0].
    + (* NTResult -> NTResult *)
      apply andb_true_iff in Hfits as [Hf1 Hf2].
      inversion Hval as [| | | | | h0 v0 ok0 err0 Hv0 | h0 v0 ok0 err0 Hv0 | | | | |]; subst.
      * apply VHT_Ok. eapply IH; [lia | exact Hf1 | exact Hv0].
      * apply VHT_Err. eapply IH; [lia | exact Hf2 | exact Hv0].
    + (* NTTuple -> NTTuple *)
      inversion Hval as [| | | | | | | h0 vs0 ts1 Hf2 | | | |]; subst.
      apply VHT_Tuple.
      clear Heq Hval. revert ts0 Hfits.
      induction Hf2 as [|vx tx vr tr [hx [Hhx Hvx]] Hrest IHr]; intros [|ty tr2] Hfits; simpl in *; try discriminate.
      * constructor.
      * apply andb_true_iff in Hfits as [Hfx Hfr].
        constructor.
        -- exists hx; split; [exact Hhx | eapply IH; [lia | exact Hfx | exact Hvx]].
        -- apply IHr; exact Hfr.
    + (* NTFn -> NTFn *)
      inversion Hval; subst. constructor.
Qed.

Theorem nty_fits_preserves_val Σ v a b :
  nty_fits a b = true ->
  val_has_ty Σ v a ->
  val_has_ty Σ v b.
Proof.
  intros Hfits [h Hh]. exists h. eapply nty_fits_preserves_val_h; eassumption.
Qed.

(* Option 2 boundary witness: `enum Void {}` is uninhabited, yet does NOT
   implicitly coerce (`nty_fits`) to `NTInt` or `NTUnit` or `NTNever`. *)
Theorem option2_nominal_uninhabited_no_implicit_coercion :
  let Σ_void : nenv := [("Void", NSEnum [] [] false "m")] in
  let void_ty := NTEnum "Void" [] in
  is_uninhabited 4 Σ_void "m" [] void_ty = true /\
  nty_fits void_ty NTInt = false /\
  nty_fits void_ty NTUnit = false /\
  nty_fits void_ty NTNever = false /\
  nty_fits NTNever void_ty = true /\
  nty_fits NTNever NTInt = true.
Proof.
  repeat split; reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Maranget Pattern Matrix Exhaustiveness & Impossible-Arm Soundness       *)
(* -------------------------------------------------------------------------- *)

Inductive npat : Type :=
| NPWild
| NPUnit
| NPBool (b : bool)
| NPNone
| NPSome (p : npat)
| NPOk (p : npat)
| NPErr (p : npat)
| NPTuple (ps : list npat)
| NPRecord (name : string) (ps : list npat)
| NPCtor (name tag : string) (ps : list npat).

Fixpoint pat_matches (p : npat) (v : nval) : bool :=
  match p, v with
  | NPWild, _ => true
  | NPUnit, NVUnit => true
  | NPBool b1, NVBool b2 => Bool.eqb b1 b2
  | NPNone, NVNone => true
  | NPSome p1, NVSome v1 => pat_matches p1 v1
  | NPOk p1, NVOk v1 => pat_matches p1 v1
  | NPErr p1, NVErr v1 => pat_matches p1 v1
  | NPTuple ps, NVTuple vs =>
      (fix go lp lv :=
         match lp, lv with
         | [], [] => true
         | p1 :: rp, v1 :: rv => andb (pat_matches p1 v1) (go rp rv)
         | _, _ => false
         end) ps vs
  | NPRecord n1 ps, NVRecord n2 vs =>
      andb (str_eqb n1 n2)
        ((fix go lp lv :=
            match lp, lv with
            | [], [] => true
            | p1 :: rp, v1 :: rv => andb (pat_matches p1 v1) (go rp rv)
            | _, _ => false
            end) ps vs)
  | NPCtor n1 t1 ps, NVEnum n2 t2 vs =>
      andb (andb (str_eqb n1 n2) (str_eqb t1 t2))
        ((fix go lp lv :=
            match lp, lv with
            | [], [] => true
            | p1 :: rp, v1 :: rv => andb (pat_matches p1 v1) (go rp rv)
            | _, _ => false
            end) ps vs)
  | _, _ => false
  end.

Fixpoint row_matches (ps : list npat) (vs : list nval) : bool :=
  match ps, vs with
  | [], [] => true
  | p :: rp, v :: rv => andb (pat_matches p v) (row_matches rp rv)
  | _, _ => false
  end.

Definition matrix_matches (M : list (list npat)) (vs : list nval) : bool :=
  existsb (fun row => row_matches row vs) M.

Lemma row_matches_app (p1 p2 : list npat) (v1 v2 : list nval) :
  length p1 = length v1 ->
  row_matches (p1 ++ p2) (v1 ++ v2) = andb (row_matches p1 v1) (row_matches p2 v2).
Proof.
  revert v1.
  induction p1 as [|p rp IH]; intros [|v rv] Hlen; simpl in *; try discriminate; try reflexivity.
  rewrite IH by lia. apply andb_assoc.
Qed.

Lemma row_matches_repeat_wild (k : nat) (vs : list nval) :
  length vs = k ->
  row_matches (repeat NPWild k) vs = true.
Proof.
  revert vs. induction k as [|k IH]; intros [|v rv] Hlen; simpl in *; try discriminate; try reflexivity.
  apply IH; lia.
Qed.

Lemma pat_matches_list_eq (ps : list npat) (vs : list nval) :
  (fix go lp lv :=
     match lp, lv with
     | [], [] => true
     | p1 :: rp, v1 :: rv => andb (pat_matches p1 v1) (go rp rv)
     | _, _ => false
     end) ps vs = row_matches ps vs.
Proof.
  revert vs. induction ps as [|p rp IH]; intros [|v rv]; simpl; reflexivity.
Qed.

(* Maranget matrix specialization operators on column 0 *)
Definition default_matrix (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPWild :: rest => [rest]
              | _ => []
              end) M.

Definition specialize_unit (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPUnit :: rest | NPWild :: rest => [rest]
              | _ => []
              end) M.

Definition specialize_bool (b : bool) (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPBool b' :: rest => if Bool.eqb b' b then [rest] else []
              | NPWild :: rest => [rest]
              | _ => []
              end) M.

Definition specialize_none (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPNone :: rest | NPWild :: rest => [rest]
              | _ => []
              end) M.

Definition specialize_some (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPSome p :: rest => [p :: rest]
              | NPWild :: rest => [NPWild :: rest]
              | _ => []
              end) M.

Definition specialize_ok (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPOk p :: rest => [p :: rest]
              | NPWild :: rest => [NPWild :: rest]
              | _ => []
              end) M.

Definition specialize_err (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPErr p :: rest => [p :: rest]
              | NPWild :: rest => [NPWild :: rest]
              | _ => []
              end) M.

Definition specialize_tuple (k : nat) (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPTuple ps :: rest => if Nat.eqb (length ps) k then [ps ++ rest] else []
              | NPWild :: rest => [repeat NPWild k ++ rest]
              | _ => []
              end) M.

Definition specialize_record (name : string) (k : nat) (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPRecord n ps :: rest =>
                  if andb (str_eqb n name) (Nat.eqb (length ps) k) then [ps ++ rest] else []
              | NPWild :: rest => [repeat NPWild k ++ rest]
              | _ => []
              end) M.

Definition specialize_ctor (name tag : string) (k : nat) (M : list (list npat)) : list (list npat) :=
  flat_map (fun row =>
              match row with
              | NPCtor n t ps :: rest =>
                  if andb (andb (str_eqb n name) (str_eqb t tag)) (Nat.eqb (length ps) k)
                  then [ps ++ rest] else []
              | NPWild :: rest => [repeat NPWild k ++ rest]
              | _ => []
              end) M.

Lemma default_matrix_sound M v vrest :
  matrix_matches (default_matrix M) vrest = true ->
  matrix_matches M (v :: vrest) = true.
Proof.
  unfold matrix_matches, default_matrix.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; simpl in Hstep; [contradiction|].
  destruct p; simpl in Hstep; try contradiction.
  destruct Hstep as [<- | []].
  exists (NPWild :: rest); split; [exact Horig | simpl; exact Hmatch].
Qed.

Lemma specialize_unit_sound M vrest :
  matrix_matches (specialize_unit M) vrest = true ->
  matrix_matches M (NVUnit :: vrest) = true.
Proof.
  unfold matrix_matches, specialize_unit.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction; destruct Hstep as [<- | []];
  (eexists; split; [exact Horig | simpl; exact Hmatch]).
Qed.

Lemma specialize_bool_sound b M vrest :
  matrix_matches (specialize_bool b M) vrest = true ->
  matrix_matches M (NVBool b :: vrest) = true.
Proof.
  unfold matrix_matches, specialize_bool.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction.
  - destruct Hstep as [<- | []]. exists (NPWild :: rest); split; [exact Horig | simpl; exact Hmatch].
  - destruct (Bool.eqb b0 b) eqn:Hb; [|contradiction].
    destruct Hstep as [<- | []]. exists (NPBool b0 :: rest); split; [exact Horig | simpl; rewrite Hb; exact Hmatch].
Qed.

Lemma specialize_none_sound M vrest :
  matrix_matches (specialize_none M) vrest = true ->
  matrix_matches M (NVNone :: vrest) = true.
Proof.
  unfold matrix_matches, specialize_none.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction; destruct Hstep as [<- | []];
  (eexists; split; [exact Horig | simpl; exact Hmatch]).
Qed.

Lemma specialize_some_sound M v vrest :
  matrix_matches (specialize_some M) (v :: vrest) = true ->
  matrix_matches M (NVSome v :: vrest) = true.
Proof.
  unfold matrix_matches, specialize_some.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction; destruct Hstep as [<- | []];
  (eexists; split; [exact Horig | simpl in *; exact Hmatch]).
Qed.

Lemma specialize_ok_sound M v vrest :
  matrix_matches (specialize_ok M) (v :: vrest) = true ->
  matrix_matches M (NVOk v :: vrest) = true.
Proof.
  unfold matrix_matches, specialize_ok.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction; destruct Hstep as [<- | []];
  (eexists; split; [exact Horig | simpl in *; exact Hmatch]).
Qed.

Lemma specialize_err_sound M v vrest :
  matrix_matches (specialize_err M) (v :: vrest) = true ->
  matrix_matches M (NVErr v :: vrest) = true.
Proof.
  unfold matrix_matches, specialize_err.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction; destruct Hstep as [<- | []];
  (eexists; split; [exact Horig | simpl in *; exact Hmatch]).
Qed.

Lemma specialize_tuple_sound k M vs vrest :
  length vs = k ->
  matrix_matches (specialize_tuple k M) (vs ++ vrest) = true ->
  matrix_matches M (NVTuple vs :: vrest) = true.
Proof.
  intros Hlen.
  unfold matrix_matches, specialize_tuple.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction.
  - destruct Hstep as [<- | []].
    rewrite row_matches_app in Hmatch by (rewrite repeat_length; symmetry; exact Hlen).
    apply andb_true_iff in Hmatch as [_ Hrest].
    exists (NPWild :: rest); split; [exact Horig | simpl; exact Hrest].
  - destruct (Nat.eqb (length ps) k) eqn:Hpl; [|contradiction].
    apply Nat.eqb_eq in Hpl.
    destruct Hstep as [<- | []].
    rewrite row_matches_app in Hmatch by congruence.
    apply andb_true_iff in Hmatch as [Hps Hrest].
    exists (NPTuple ps :: rest); split; [exact Horig |].
    simpl. rewrite pat_matches_list_eq, Hps, Hrest. reflexivity.
Qed.

Lemma specialize_record_sound name k M vs vrest :
  length vs = k ->
  matrix_matches (specialize_record name k M) (vs ++ vrest) = true ->
  matrix_matches M (NVRecord name vs :: vrest) = true.
Proof.
  intros Hlen.
  unfold matrix_matches, specialize_record.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction.
  - destruct Hstep as [<- | []].
    rewrite row_matches_app in Hmatch by (rewrite repeat_length; symmetry; exact Hlen).
    apply andb_true_iff in Hmatch as [_ Hrest].
    exists (NPWild :: rest); split; [exact Horig | simpl; exact Hrest].
  - destruct (andb (str_eqb name0 name) (Nat.eqb (length ps) k)) eqn:Hcond; [|contradiction].
    apply andb_true_iff in Hcond as [Hn Hpl].
    apply Nat.eqb_eq in Hpl.
    destruct Hstep as [<- | []].
    rewrite row_matches_app in Hmatch by congruence.
    apply andb_true_iff in Hmatch as [Hps Hrest].
    exists (NPRecord name0 ps :: rest); split; [exact Horig |].
    simpl. rewrite Hn, pat_matches_list_eq, Hps, Hrest. reflexivity.
Qed.

Lemma specialize_ctor_sound name tag k M vs vrest :
  length vs = k ->
  matrix_matches (specialize_ctor name tag k M) (vs ++ vrest) = true ->
  matrix_matches M (NVEnum name tag vs :: vrest) = true.
Proof.
  intros Hlen.
  unfold matrix_matches, specialize_ctor.
  rewrite !existsb_exists.
  intros [row [Hin Hmatch]].
  apply in_flat_map in Hin as [orig [Horig Hstep]].
  destruct orig as [|p rest]; [contradiction|].
  destruct p; simpl in Hstep; try contradiction.
  - destruct Hstep as [<- | []].
    rewrite row_matches_app in Hmatch by (rewrite repeat_length; symmetry; exact Hlen).
    apply andb_true_iff in Hmatch as [_ Hrest].
    exists (NPWild :: rest); split; [exact Horig | simpl; exact Hrest].
  - destruct (andb (andb (str_eqb name0 name) (str_eqb tag0 tag)) (Nat.eqb (length ps) k)) eqn:Hcond; [|contradiction].
    apply andb_true_iff in Hcond as [Hnt Hpl].
    apply Nat.eqb_eq in Hpl.
    destruct Hstep as [<- | []].
    rewrite row_matches_app in Hmatch by congruence.
    apply andb_true_iff in Hmatch as [Hps Hrest].
    exists (NPCtor name0 tag0 ps :: rest); split; [exact Horig |].
    simpl. rewrite Hnt, pat_matches_list_eq, Hps, Hrest. reflexivity.
Qed.

(* Full nested Maranget exhaustiveness checker with structural uninhabitedness
   column elimination and opaque encapsulation boundary. *)
Fixpoint matrix_exhaustive (fuel ufuel : nat) (Σ : nenv) (cur_mod : string)
    (M : list (list npat)) (tys : list nty) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
      if existsb (is_uninhabited ufuel Σ cur_mod []) tys then true
      else
        match tys with
        | [] =>
            existsb (fun row => match row with [] => true | _ => false end) M
        | t :: trest =>
            if matrix_exhaustive fuel' ufuel Σ cur_mod (default_matrix M) trest then true
            else
              match t with
              | NTUnit =>
                  matrix_exhaustive fuel' ufuel Σ cur_mod (specialize_unit M) trest
              | NTBool =>
                  andb (matrix_exhaustive fuel' ufuel Σ cur_mod (specialize_bool true M) trest)
                       (matrix_exhaustive fuel' ufuel Σ cur_mod (specialize_bool false M) trest)
              | NTOption a =>
                  andb (matrix_exhaustive fuel' ufuel Σ cur_mod (specialize_none M) trest)
                       (matrix_exhaustive fuel' ufuel Σ cur_mod (specialize_some M) (a :: trest))
              | NTResult ok err =>
                  andb (matrix_exhaustive fuel' ufuel Σ cur_mod (specialize_ok M) (ok :: trest))
                       (matrix_exhaustive fuel' ufuel Σ cur_mod (specialize_err M) (err :: trest))
              | NTTuple ts =>
                  matrix_exhaustive fuel' ufuel Σ cur_mod
                    (specialize_tuple (length ts) M) (ts ++ trest)
              | NTRecord name args =>
                  match lookup_schema name Σ with
                  | Some (NSRecord tparams flds is_op owner) =>
                      if andb is_op (negb (str_eqb cur_mod owner)) then false
                      else if Nat.eqb (length args) (length tparams) then
                        let inst := map (subst_nty (combine tparams args)) flds in
                        matrix_exhaustive fuel' ufuel Σ cur_mod
                          (specialize_record name (length inst) M) (inst ++ trest)
                      else false
                  | _ => false
                  end
              | NTEnum name args =>
                  match lookup_schema name Σ with
                  | Some (NSEnum tparams ctors is_op owner) =>
                      if andb is_op (negb (str_eqb cur_mod owner)) then false
                      else if Nat.eqb (length args) (length tparams) then
                        let sub := combine tparams args in
                        forallb (fun '(tag, payload_tys) =>
                                   let inst := map (subst_nty sub) payload_tys in
                                   matrix_exhaustive fuel' ufuel Σ cur_mod
                                     (specialize_ctor name tag (length inst) M) (inst ++ trest))
                                ctors
                      else false
                  | _ => false
                  end
              | NTInt | NTNever | NTFn _ _ | NTVar _ => false
              end
        end
  end.

Lemma Forall2_app_intro {A B : Type} (P : A -> B -> Prop) (l1 l2 : list A) (r1 r2 : list B) :
  Forall2 P l1 r1 -> Forall2 P l2 r2 -> Forall2 P (l1 ++ l2) (r1 ++ r2).
Proof.
  induction 1; intros H2; simpl; [exact H2 | constructor; auto].
Qed.

Lemma Forall2_weaken_h Σ h vs ts :
  Forall2 (fun v t => exists h', h' <= h /\ val_has_ty_h Σ h' v t) vs ts ->
  Forall2 (val_has_ty Σ) vs ts.
Proof.
  induction 1 as [|v t vr tr [h' [_ Hh']] Hrest IH]; constructor; [exists h'; exact Hh' | exact IH].
Qed.

Theorem matrix_exhaustive_sound :
  forall fuel ufuel Σ cur_mod M tys vs,
    matrix_exhaustive fuel ufuel Σ cur_mod M tys = true ->
    Forall2 (val_has_ty Σ) vs tys ->
    matrix_matches M vs = true.
Proof.
  induction fuel as [|fuel' IH]; intros ufuel Σ cur_mod M tys vs Hexh Hvs; simpl in Hexh; [discriminate|].
  destruct (existsb (is_uninhabited ufuel Σ cur_mod []) tys) eqn:Huninh.
  - (* An uninhabited column makes the tuple space empty -> vacuous contradiction! *)
    exfalso.
    apply existsb_exists in Huninh as [t [Ht_in Ht_u]].
    destruct (Forall2_In_r _ _ _ t Hvs Ht_in) as [v [_ Hv]].
    exact (is_uninhabited_sound Σ cur_mod ufuel t Ht_u v Hv).
  - destruct tys as [|t trest].
    + inversion Hvs; subst.
      unfold matrix_matches.
      rewrite existsb_exists in Hexh |- *.
      destruct Hexh as [row [Hrow Hempty]].
      destruct row; [|discriminate].
      exists []; split; [exact Hrow | reflexivity].
    + inversion Hvs as [|v ? vrest ? Hv Hrest]; subst.
      destruct (matrix_exhaustive fuel' ufuel Σ cur_mod (default_matrix M) trest) eqn:Hdef.
      * apply default_matrix_sound. eapply IH; eassumption.
      * destruct t; try discriminate.
        -- (* NTUnit *)
           destruct Hv as [h Hh]; inversion Hh; subst.
           apply specialize_unit_sound. eapply IH; eassumption.
        -- (* NTBool *)
           apply andb_true_iff in Hexh as [Ht Hf].
           destruct Hv as [h Hh]; inversion Hh; subst.
           destruct b; apply specialize_bool_sound; eapply IH; eassumption.
        -- (* NTOption *)
           apply andb_true_iff in Hexh as [Hn Hs].
           destruct Hv as [h Hh]; inversion Hh as [| | | t0 | h0 v0 t0 Hv0 | | | | | | |]; subst.
           ++ apply specialize_none_sound. eapply IH; eassumption.
           ++ apply specialize_some_sound. eapply IH; [exact Hs | constructor; [exists h0; exact Hv0 | exact Hrest]].
        -- (* NTResult *)
           apply andb_true_iff in Hexh as [Ho He].
           destruct Hv as [h Hh]; inversion Hh as [| | | | | h0 v0 ok0 err0 Hv0 | h0 v0 ok0 err0 Hv0 | | | | |]; subst.
           ++ apply specialize_ok_sound. eapply IH; [exact Ho | constructor; [exists h0; exact Hv0 | exact Hrest]].
           ++ apply specialize_err_sound. eapply IH; [exact He | constructor; [exists h0; exact Hv0 | exact Hrest]].
        -- (* NTTuple *)
           destruct Hv as [h Hh]; inversion Hh as [| | | | | | | h0 vs0 ts0 Hf2 | | | |]; subst.
           apply Forall2_weaken_h in Hf2.
           apply specialize_tuple_sound with (k := length ts); [eapply Forall2_length; exact Hf2 |].
           eapply IH; [exact Hexh | apply Forall2_app_intro; assumption].
        -- (* NTRecord *)
           destruct Hv as [h Hh]; inversion Hh as [| | | | | | | | | | h0 nm0 args0 vs0 tparams flds is_op owner Hlu Hlen Hf2 |]; subst.
           rewrite Hlu in Hexh.
           destruct (andb is_op (negb (str_eqb cur_mod owner))); [discriminate|].
           rewrite Hlen, Nat.eqb_refl in Hexh.
           apply Forall2_weaken_h in Hf2.
           eapply specialize_record_sound; [eapply Forall2_length; exact Hf2 |].
           eapply IH; [exact Hexh | apply Forall2_app_intro; assumption].
        -- (* NTEnum *)
           destruct Hv as [h Hh]; inversion Hh as [| | | | | | | | | | | h0 nm0 args0 tag vs0 tparams ctors payload_tys is_op owner Hlu Hlen Hctor Hf2]; subst.
           rewrite Hlu in Hexh.
           destruct (andb is_op (negb (str_eqb cur_mod owner))); [discriminate|].
           rewrite Hlen, Nat.eqb_refl in Hexh.
           rewrite forallb_forall in Hexh.
           pose proof (Hexh (tag, payload_tys) Hctor) as Hc. simpl in Hc.
           apply Forall2_weaken_h in Hf2.
           eapply specialize_ctor_sound; [eapply Forall2_length; exact Hf2 |].
           eapply IH; [exact Hc | apply Forall2_app_intro; assumption].
Qed.

(* Single-scrutinee convenience wrapper, filtering out guarded arms so guarded
   arms never falsely satisfy exhaustiveness. *)
Definition arm_matrix_unguarded {E : Type} (arms : list (npat * bool * E)%type) : list (list npat) :=
  flat_map (fun x =>
              match x with
              | (p, has_guard, _) =>
                  if (has_guard : bool) then (@nil (list npat)) else [[p]]
              end) arms.

Definition pats_exhaustive (fuel ufuel : nat) (Σ : nenv) (cur_mod : string)
    (pats : list npat) (t : nty) : bool :=
  matrix_exhaustive fuel ufuel Σ cur_mod (map (fun p => [p]) pats) [t].

Corollary pats_exhaustive_sound fuel ufuel Σ cur_mod pats t v :
  pats_exhaustive fuel ufuel Σ cur_mod pats t = true ->
  val_has_ty Σ v t ->
  exists p, In p pats /\ pat_matches p v = true.
Proof.
  intros Hexh Hv.
  unfold pats_exhaustive in Hexh.
  pose proof (matrix_exhaustive_sound fuel ufuel Σ cur_mod (map (fun p => [p]) pats) [t] [v]
                Hexh (Forall2_cons v t Hv (Forall2_nil (val_has_ty Σ)))) as Hm.
  unfold matrix_matches in Hm.
  apply existsb_exists in Hm as [row [Hrow Hrm]].
  apply in_map_iff in Hrow as [p [<- Hp_in]].
  simpl in Hrm. rewrite andb_true_r in Hrm.
  exists p; split; assumption.
Qed.

(* Corollary A: Empty match `match v {}` is exhaustive on any uninhabited type. *)
Corollary empty_match_exhaustive_on_uninhabited ufuel Σ cur_mod t :
  is_uninhabited ufuel Σ cur_mod [] t = true ->
  pats_exhaustive 1 ufuel Σ cur_mod [] t = true.
Proof.
  intros Hu. unfold pats_exhaustive. simpl. rewrite Hu. reflexivity.
Qed.

(* Corollary B: Opaque uninhabited enum/record CANNOT be empty-matched outside
   its defining module (external module must provide wildcard). *)
Theorem opaque_uninhabited_empty_match_rejected Σ cur_mod owner name args fuel ufuel :
  cur_mod <> owner ->
  (exists tparams ctors, lookup_schema name Σ = Some (NSEnum tparams ctors true owner)) ->
  pats_exhaustive fuel ufuel Σ cur_mod [] (NTEnum name args) = false.
Proof.
  intros Hne Hsch.
  unfold pats_exhaustive.
  destruct fuel as [|fuel']; simpl; [reflexivity|].
  destruct (opaque_external_never_uninhabited Σ cur_mod owner name args ufuel Hne (or_intror Hsch)) as [_ Hu].
  rewrite Hu. simpl.
  destruct fuel' as [|fuel'']; simpl;
  destruct Hsch as [tp [ctors Hlu]]; rewrite Hlu;
  assert (Hneqb : str_eqb cur_mod owner = false) by
    (destruct (str_eqb cur_mod owner) eqn:E; [apply str_eqb_eq in E; contradiction | reflexivity]);
  rewrite Hneqb; reflexivity.
Qed.

(* Corollary C: Impossible-arm unreachability.
   Any pattern whose matched constructor/payload is uninhabited (e.g. `.Err(_)`
   on `Result[Int, Void]`, `.Some(_)` on `Option[Never]`, or `.Dead(_, _)` on an
   enum constructor with an uninhabited field) can NEVER match any well-typed
   runtime value — justifying excluding such arms from reachable join/effect/
   epoch/return analysis. *)
Fixpoint pat_is_impossible (ufuel : nat) (Σ : nenv) (cur_mod : string)
    (p : npat) (t : nty) : bool :=
  if is_uninhabited ufuel Σ cur_mod [] t then true
  else
    match p, t with
    | NPSome p1, NTOption a => pat_is_impossible ufuel Σ cur_mod p1 a
    | NPOk p1, NTResult ok _ => pat_is_impossible ufuel Σ cur_mod p1 ok
    | NPErr p1, NTResult _ err => pat_is_impossible ufuel Σ cur_mod p1 err
    | NPTuple ps, NTTuple ts =>
        (fix go lp lt :=
           match lp, lt with
           | p1 :: rp, t1 :: rt => orb (pat_is_impossible ufuel Σ cur_mod p1 t1) (go rp rt)
           | _, _ => false
           end) ps ts
    | NPRecord n ps, NTRecord n' args =>
        if str_eqb n n' then
          match lookup_schema n' Σ with
          | Some (NSRecord tparams flds is_op owner) =>
              if andb is_op (negb (str_eqb cur_mod owner)) then false
              else if Nat.eqb (length args) (length tparams) then
                let inst := map (subst_nty (combine tparams args)) flds in
                (fix go lp lt :=
                   match lp, lt with
                   | p1 :: rp, t1 :: rt => orb (pat_is_impossible ufuel Σ cur_mod p1 t1) (go rp rt)
                   | _, _ => false
                   end) ps inst
              else false
          | _ => false
          end
        else true
    | NPCtor n tag ps, NTEnum n' args =>
        if str_eqb n n' then
          match lookup_schema n' Σ with
          | Some (NSEnum tparams ctors is_op owner) =>
              if andb is_op (negb (str_eqb cur_mod owner)) then false
              else if Nat.eqb (length args) (length tparams) then
                let sub := combine tparams args in
                forallb (fun '(c_tag, payload_tys) =>
                           if str_eqb tag c_tag then
                             let inst := map (subst_nty sub) payload_tys in
                             (fix go lp lt :=
                                match lp, lt with
                                | p1 :: rp, t1 :: rt =>
                                    orb (pat_is_impossible ufuel Σ cur_mod p1 t1) (go rp rt)
                                | _, _ => false
                                end) ps inst
                           else true) ctors
              else false
          | _ => false
          end
        else true
    | _, _ => false
    end.

(* Clean size-based induction handles nested `NPTuple`/`NPRecord`/`NPCtor` uniformly. *)
Fixpoint pat_size (p : npat) : nat :=
  match p with
  | NPWild | NPUnit | NPBool _ | NPNone => 1
  | NPSome p1 | NPOk p1 | NPErr p1 => S (pat_size p1)
  | NPTuple ps | NPRecord _ ps | NPCtor _ _ ps =>
      S ((fix go l := match l with [] => 0 | x :: r => pat_size x + go r end) ps)
  end.

Lemma impossible_arm_unreachable_sz :
  forall sz ufuel Σ cur_mod p t v,
    pat_size p <= sz ->
    pat_is_impossible ufuel Σ cur_mod p t = true ->
    val_has_ty Σ v t ->
    pat_matches p v = false.
Proof.
  induction sz as [|sz IH]; intros ufuel Σ cur_mod p t v Hsz Himp Hv.
  - destruct p; simpl in Hsz; lia.
  - destruct (is_uninhabited ufuel Σ cur_mod [] t) eqn:Hu.
    + exfalso. exact (is_uninhabited_sound Σ cur_mod ufuel t Hu v Hv).
    + destruct p; simpl in Himp, Hsz; rewrite Hu in Himp; try discriminate.
      * (* NPSome *)
        destruct t; try discriminate.
        destruct Hv as [h Hh]; inversion Hh as [| | | t0 | h0 v0 t0 Hv0 | | | | | | |]; subst; simpl; [reflexivity|].
        eapply IH; [lia | exact Himp | exists h0; exact Hv0].
      * (* NPOk *)
        destruct t; try discriminate.
        destruct Hv as [h Hh]; inversion Hh as [| | | | | h0 v0 ok0 err0 Hv0 | h0 v0 ok0 err0 Hv0 | | | | |]; subst; simpl; [|reflexivity].
        eapply IH; [lia | exact Himp | exists h0; exact Hv0].
      * (* NPErr *)
        destruct t; try discriminate.
        destruct Hv as [h Hh]; inversion Hh as [| | | | | h0 v0 ok0 err0 Hv0 | h0 v0 ok0 err0 Hv0 | | | | |]; subst; simpl; [reflexivity|].
        eapply IH; [lia | exact Himp | exists h0; exact Hv0].
      * (* NPTuple *)
        destruct t; try discriminate.
        destruct Hv as [h Hh]; inversion Hh as [| | | | | | | h0 vs0 ts0 Hf2 | | | |]; subst.
        apply Forall2_weaken_h in Hf2.
        simpl. rewrite pat_matches_list_eq.
        clear Hh Hu. revert ts vs0 Hsz Himp Hf2.
        induction ps as [|p1 rp IHp]; intros [|t1 rt] [|v1 rv] Hsz Himp Hvs;
          simpl in *; try discriminate; try inversion Hvs as [|? ? ? ? Hv1 Hvr]; subst; try reflexivity.
        apply orb_true_iff in Himp as [H1 | Hr].
        -- rewrite (IH ufuel Σ cur_mod p1 t1 v1 ltac:(lia) H1 Hv1). reflexivity.
        -- rewrite (IHp rt rv ltac:(lia) Hr Hvr). apply andb_false_r.
      * (* NPRecord *)
        destruct t; try discriminate.
        destruct Hv as [h Hh]; inversion Hh as [| | | | | | | | | | h0 nm0 args0 vs0 tparams flds is_op owner Hlu Hlen Hf2 |]; subst.
        simpl. destruct (str_eqb name name0) eqn:Hn; [|reflexivity].
        rewrite Hlu in Himp.
        destruct (andb is_op (negb (str_eqb cur_mod owner))); [discriminate|].
        rewrite Hlen, Nat.eqb_refl in Himp.
        apply Forall2_weaken_h in Hf2.
        rewrite pat_matches_list_eq.
        clear Hh Hu Hlu Hlen. revert Hsz Himp Hf2.
        generalize (map (subst_nty (combine tparams args)) flds).
        intros inst. revert inst vs0.
        induction ps as [|p1 rp IHp]; intros [|t1 rt] [|v1 rv] Hsz Himp Hvs;
          simpl in *; try discriminate; try inversion Hvs as [|? ? ? ? Hv1 Hvr]; subst; try reflexivity.
        apply orb_true_iff in Himp as [H1 | Hr].
        -- rewrite (IH ufuel Σ cur_mod p1 t1 v1 ltac:(lia) H1 Hv1). reflexivity.
        -- rewrite (IHp rt rv ltac:(lia) Hr Hvr). apply andb_false_r.
      * (* NPCtor *)
        destruct t; try discriminate.
        destruct Hv as [h Hh]; inversion Hh as [| | | | | | | | | | | h0 nm0 args0 tag0 vs0 tparams ctors payload_tys is_op owner Hlu Hlen Hctor Hf2]; subst.
        simpl. destruct (str_eqb name name0) eqn:Hn; [|reflexivity].
        destruct (str_eqb tag tag0) eqn:Htag; [|reflexivity].
        rewrite Hlu in Himp.
        destruct (andb is_op (negb (str_eqb cur_mod owner))); [discriminate|].
        rewrite Hlen, Nat.eqb_refl in Himp.
        rewrite forallb_forall in Himp.
        pose proof (Himp (tag0, payload_tys) Hctor) as Hc. simpl in Hc.
        rewrite Htag in Hc.
        apply Forall2_weaken_h in Hf2.
        rewrite pat_matches_list_eq.
        clear Hh Hu Hlu Hlen Hctor Himp. revert Hsz Hc Hf2.
        generalize (map (subst_nty (combine tparams args)) payload_tys).
        intros inst. revert inst vs0.
        induction ps as [|p1 rp IHp]; intros [|t1 rt] [|v1 rv] Hsz Himp' Hvs;
          simpl in *; try discriminate; try inversion Hvs as [|? ? ? ? Hv1 Hvr]; subst; try reflexivity.
        apply orb_true_iff in Himp' as [H1 | Hr].
        -- rewrite (IH ufuel Σ cur_mod p1 t1 v1 ltac:(lia) H1 Hv1). reflexivity.
        -- rewrite (IHp rt rv ltac:(lia) Hr Hvr). apply andb_false_r.
Qed.

Theorem impossible_arm_unreachable ufuel Σ cur_mod p t v :
  pat_is_impossible ufuel Σ cur_mod p t = true ->
  val_has_ty Σ v t ->
  pat_matches p v = false.
Proof.
  eapply impossible_arm_unreachable_sz. exact (le_n _).
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Core `Never` + Exhaustive Match Calculus: Preservation & Progress       *)
(* -------------------------------------------------------------------------- *)

Inductive nexpr : Type :=
| NEVal (v : nval)
| NEPanic
| NEMatch (scrut : nexpr) (arms : list (npat * nexpr)).

Fixpoint find_matching_arm (v : nval) (arms : list (npat * nexpr)) : option nexpr :=
  match arms with
  | [] => None
  | (p, body) :: rest =>
      if pat_matches p v then Some body else find_matching_arm v rest
  end.

Lemma find_matching_arm_some_of_in v arms p body :
  In (p, body) arms ->
  pat_matches p v = true ->
  exists body', find_matching_arm v arms = Some body' /\ exists p', In (p', body') arms /\ pat_matches p' v = true.
Proof.
  induction arms as [|[p1 b1] rest IH]; simpl; [contradiction|].
  intros [Heq | Hin] Hpm.
  - inversion Heq; subst. rewrite Hpm. exists body; split; [reflexivity | exists p; split; [left; reflexivity | exact Hpm]].
  - destruct (pat_matches p1 v) eqn:Hp1.
    + exists b1; split; [reflexivity | exists p1; split; [left; reflexivity | exact Hp1]].
    + destruct (IH Hin Hpm) as [b' [Hf [p' [Hp' Hpm']]]].
      exists b'; split; [exact Hf | exists p'; split; [right; exact Hp' | exact Hpm']].
Qed.

(* Small-step operational semantics:
   - `NEPanic` is a controlled diverging fault (never produces a value; propagates
     out of a match scrutinee).
   - `NEMatch (NEVal v) arms` steps to the first matching arm's body — and gets
     STUCK if `find_matching_arm v arms = None`! *)
Inductive nstep : nexpr -> nexpr -> Prop :=
| NStep_MatchScrut s s' arms :
    nstep s s' ->
    nstep (NEMatch s arms) (NEMatch s' arms)
| NStep_MatchPanic arms :
    nstep (NEMatch NEPanic arms) NEPanic
| NStep_MatchArm v arms body :
    find_matching_arm v arms = Some body ->
    nstep (NEMatch (NEVal v) arms) body.

(* Static typing judgment integrating:
   - Option 2 `nty_fits` bottom subtyping (`NT_Sub`),
   - `NEPanic : NTNever`,
   - Maranget `pats_exhaustive` on `NEMatch`,
   - Impossible-arm exclusion: arms with `pat_is_impossible = true` need NOT be
     typed at the join type (models unreachable-arm exclusion in `checker_scope.keel`),
   - Empty match (`arms = []`) on uninhabited scrutinee types at `NTNever` (and
     subtypes to any `τ` via `NT_Sub`!). *)
Inductive nexpr_typed (fuel ufuel : nat) (Σ : nenv) (cur_mod : string) : nexpr -> nty -> Prop :=
| NET_Val v t :
    val_has_ty Σ v t ->
    nexpr_typed fuel ufuel Σ cur_mod (NEVal v) t
| NET_Panic :
    nexpr_typed fuel ufuel Σ cur_mod NEPanic NTNever
| NET_Sub e t1 t2 :
    nexpr_typed fuel ufuel Σ cur_mod e t1 ->
    nty_fits t1 t2 = true ->
    nexpr_typed fuel ufuel Σ cur_mod e t2
| NET_Match scrut ts arms tr :
    nexpr_typed fuel ufuel Σ cur_mod scrut ts ->
    pats_exhaustive fuel ufuel Σ cur_mod (map fst arms) ts = true ->
    (forall p body, In (p, body) arms ->
       pat_is_impossible ufuel Σ cur_mod p ts = true \/
       nexpr_typed fuel ufuel Σ cur_mod body tr) ->
    nexpr_typed fuel ufuel Σ cur_mod (NEMatch scrut arms) tr.

Lemma nexpr_typed_empty_match_never ufuel Σ cur_mod scrut ts :
  nexpr_typed 1 ufuel Σ cur_mod scrut ts ->
  is_uninhabited ufuel Σ cur_mod [] ts = true ->
  nexpr_typed 1 ufuel Σ cur_mod (NEMatch scrut []) NTNever.
Proof.
  intros Hs Hu.
  eapply NET_Match; [exact Hs | | intros p body Hin; inversion Hin].
  apply empty_match_exhaustive_on_uninhabited; exact Hu.
Qed.

Lemma nexpr_typed_val_inv fuel ufuel Σ cur_mod v t :
  nexpr_typed fuel ufuel Σ cur_mod (NEVal v) t ->
  val_has_ty Σ v t.
Proof.
  remember (NEVal v) as e eqn:He.
  induction 1; try discriminate.
  - injection He as <-. exact H.
  - eapply nty_fits_preserves_val; [exact H0 | apply IHnexpr_typed; exact He].
Qed.

Theorem nexpr_preservation fuel ufuel Σ cur_mod e e' t :
  nexpr_typed fuel ufuel Σ cur_mod e t ->
  nstep e e' ->
  nexpr_typed fuel ufuel Σ cur_mod e' t.
Proof.
  intros Hty Hstep.
  revert e' Hstep.
  induction Hty; intros e' Hstep.
  - inversion Hstep.
  - inversion Hstep.
  - eapply NET_Sub; [apply IHHty; exact Hstep | exact H].
  - inversion Hstep as [s0 s'0 arms0 Hs | arms0 | v0 arms0 body0 Hfind]; subst.
    + eapply NET_Match; [apply IHHty; exact Hs | exact H | exact H0].
    + eapply NET_Sub; [apply NET_Panic | apply nty_fits_never_bottom].
    + (* Selected arm body: prove it is NOT impossible because it actually matched `v0 : ts`! *)
      pose proof (nexpr_typed_val_inv _ _ _ _ _ _ Hty) as Hv.
      assert (Hin : exists p, In (p, e') arms /\ pat_matches p v0 = true).
      { clear Hty IHHty H H0 Hstep Hv.
        induction arms as [|[p1 b1] rest IHa]; simpl in Hfind; [discriminate|].
        destruct (pat_matches p1 v0) eqn:Hp1.
        - injection Hfind as <-. exists p1; split; [left; reflexivity | exact Hp1].
        - destruct (IHa Hfind) as [p [Hin Hpm]]. exists p; split; [right; exact Hin | exact Hpm]. }
      destruct Hin as [p [Hp_in Hpm]].
      destruct (H0 p e' Hp_in) as [Himp | Hbody_ty].
      * exfalso.
        pose proof (impossible_arm_unreachable ufuel Σ cur_mod p ts v0 Himp Hv) as Hfalse.
        congruence.
      * exact Hbody_ty.
Qed.

Theorem nexpr_progress fuel ufuel Σ cur_mod e t :
  nexpr_typed fuel ufuel Σ cur_mod e t ->
  (exists v, e = NEVal v) \/ e = NEPanic \/ exists e', nstep e e'.
Proof.
  induction 1.
  - left; exists v; reflexivity.
  - right; left; reflexivity.
  - exact IHnexpr_typed.
  - right; right.
    destruct IHnexpr_typed as [[v ->] | [-> | [s' Hs']]].
    + (* Scrutinee is a closed value `v : ts`: exhaustiveness guarantees a matching arm! *)
      pose proof (nexpr_typed_val_inv _ _ _ _ _ _ H) as Hv.
      destruct (pats_exhaustive_sound _ _ _ _ _ _ _ H0 Hv) as [p [Hp_in Hpm]].
      apply in_map_iff in Hp_in as [[p' body] [Hp_eq Harm_in]].
      simpl in Hp_eq; subst p'.
      destruct (find_matching_arm_some_of_in v arms p body Harm_in Hpm) as [body' [Hfind _]].
      exists body'. constructor. exact Hfind.
    + exists NEPanic. constructor.
    + exists (NEMatch s' arms). constructor. exact Hs'.
Qed.

(* Corollary: An expression typed at `NTNever` can NEVER evaluate to a value! *)
Theorem never_expr_never_value fuel ufuel Σ cur_mod e :
  nexpr_typed fuel ufuel Σ cur_mod e NTNever ->
  e = NEPanic \/ exists e', nstep e e'.
Proof.
  intros Hty.
  destruct (nexpr_progress _ _ _ _ _ _ Hty) as [[v ->] | Hrest].
  - exfalso.
    apply nexpr_typed_val_inv in Hty.
    exact (val_has_ty_never_absurd Σ v Hty).
  - exact Hrest.
Qed.

(* -------------------------------------------------------------------------- *)
(* 6. Suspending-Guard Disjoint-Scope Epoch Lowering Soundness                *)
(* -------------------------------------------------------------------------- *)

(* Models disjoint tag-partitioned lowering for matches with suspending guards:
   A match dispatches on scrutinee tag `tag_v` into per-tag arm chains, followed
   by wildcard fallback arms. An arm `(arm_tag, g_susp)` runs its guard ONLY if
   `arm_tag = None` (wildcard) or `arm_tag = Some tag_v` (matching constructor).
   Therefore, a suspending guard on `Some tag1` NEVER bumps the epoch seen by a
   disjoint constructor arm `Some tag2` (`tag1 <> tag2`), while any later arm
   reached after a failing suspending guard on `tag_v` sees epoch > e0. *)
Record guarded_arm : Type := mkGuardedArm {
  ga_tag  : option string;
  ga_susp : bool;
}.

Fixpoint epoch_along_arms (tag_v : string) (epoch : nat) (arms : list guarded_arm) : nat :=
  match arms with
  | [] => epoch
  | a :: rest =>
      let matches_tag :=
        match a.(ga_tag) with
        | None => true
        | Some t => str_eqb t tag_v
        end in
      if matches_tag then
        let epoch' := if a.(ga_susp) then S epoch else epoch in
        epoch_along_arms tag_v epoch' rest
      else
        epoch_along_arms tag_v epoch rest
  end.

Theorem suspending_guard_disjoint_tag_preserves_epoch :
  forall tag_v e0 arms,
    Forall (fun a => a.(ga_susp) = true ->
                     exists t, a.(ga_tag) = Some t /\ t <> tag_v) arms ->
    epoch_along_arms tag_v e0 arms = e0.
Proof.
  intros tag_v e0 arms. revert e0.
  induction arms as [|a rest IH]; intros e0 Hall; simpl; [reflexivity|].
  inversion Hall as [|? ? Ha Hrest]; subst.
  destruct a.(ga_susp) eqn:Hsusp.
  - destruct (Ha eq_refl) as [t [Htag Hne]].
    rewrite Htag.
    assert (Hneqb : str_eqb t tag_v = false).
    { destruct (str_eqb t tag_v) eqn:E; [apply str_eqb_eq in E; contradiction | reflexivity]. }
    rewrite Hneqb. apply IH; exact Hrest.
  - destruct a.(ga_tag) as [t|]; [destruct (str_eqb t tag_v)|]; apply IH; exact Hrest.
Qed.

Theorem suspending_guard_same_tag_advances_epoch :
  forall tag_v e0 prefix a suffix,
    (a.(ga_tag) = None \/ a.(ga_tag) = Some tag_v) ->
    a.(ga_susp) = true ->
    e0 < epoch_along_arms tag_v e0 (prefix ++ a :: suffix).
Proof.
  assert (Hmono : forall tag_v e1 e2 l, e1 <= e2 -> e1 <= epoch_along_arms tag_v e2 l).
  { intros tag_v e1 e2 l. revert e1 e2.
    induction l as [|x r IH]; intros e1 e2 Hle; simpl; [exact Hle|].
    destruct x.(ga_tag); [destruct (str_eqb s tag_v)|];
    destruct x.(ga_susp); apply IH; lia. }
  intros tag_v e0 prefix a suffix Htag Hsusp.
  assert (Hmid : e0 <= epoch_along_arms tag_v e0 prefix) by (apply Hmono; lia).
  assert (Happ : forall l1 l2 e, epoch_along_arms tag_v e (l1 ++ l2) =
                                epoch_along_arms tag_v (epoch_along_arms tag_v e l1) l2).
  { induction l1 as [|x r IH]; intros l2 e; simpl; [reflexivity|].
    destruct x.(ga_tag); [destruct (str_eqb s tag_v)|];
    destruct x.(ga_susp); apply IH. }
  rewrite Happ. simpl.
  destruct Htag as [Htag | Htag]; rewrite Htag; rewrite ?str_eqb_refl, Hsusp;
  pose proof (Hmono tag_v (S (epoch_along_arms tag_v e0 prefix))
                    (S (epoch_along_arms tag_v e0 prefix)) suffix (le_n _));
  lia.
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. Top-Level Bundled FV-1 Theorem for `proofs/theorems.v`                  *)
(* -------------------------------------------------------------------------- *)

Theorem fv1_never_exhaustiveness_soundness :
  (* (a) Structural uninhabitedness soundness + §4.3 cycle conservatism *)
  (forall Σ cur_mod fuel t,
     is_uninhabited fuel Σ cur_mod [] t = true ->
     forall v, ~ val_has_ty Σ v t) /\
  (forall fuel,
     let Σ_loop : nenv := [("Loop", NSEnum [] [("Wrap", [NTEnum "Loop" []])] false "m")] in
     is_uninhabited fuel Σ_loop "m" [] (NTEnum "Loop" []) = false) /\
  (let Σ_dead : nenv := [("Dead", NSRecord [] [NTRecord "Dead" []; NTNever] false "m")] in
   is_uninhabited 2 Σ_dead "m" [] (NTRecord "Dead" []) = true) /\
  (* (b) Option 2 clean bottom-subtyping boundary: ONLY NTNever is bottom *)
  (forall Σ v a b,
     nty_fits a b = true ->
     val_has_ty Σ v a ->
     val_has_ty Σ v b) /\
  (let Σ_void : nenv := [("Void", NSEnum [] [] false "m")] in
   is_uninhabited 4 Σ_void "m" [] (NTEnum "Void" []) = true /\
   nty_fits (NTEnum "Void" []) NTInt = false /\
   nty_fits NTNever (NTEnum "Void" []) = true /\
   nty_fits NTNever NTInt = true) /\
  (* (c) Full nested Maranget exhaustiveness soundness *)
  (forall fuel ufuel Σ cur_mod M tys vs,
     matrix_exhaustive fuel ufuel Σ cur_mod M tys = true ->
     Forall2 (val_has_ty Σ) vs tys ->
     matrix_matches M vs = true) /\
  (* (d) Opaque encapsulation boundary for uninhabited nominals *)
  (forall Σ cur_mod owner name args fuel ufuel,
     cur_mod <> owner ->
     (exists tparams ctors, lookup_schema name Σ = Some (NSEnum tparams ctors true owner)) ->
     pats_exhaustive fuel ufuel Σ cur_mod [] (NTEnum name args) = false) /\
  (* (e) Impossible-arm unreachability *)
  (forall ufuel Σ cur_mod p t v,
     pat_is_impossible ufuel Σ cur_mod p t = true ->
     val_has_ty Σ v t ->
     pat_matches p v = false) /\
  (* (f) Core calculus Preservation, Progress, and Never non-value guarantee *)
  (forall fuel ufuel Σ cur_mod e e' t,
     nexpr_typed fuel ufuel Σ cur_mod e t ->
     nstep e e' ->
     nexpr_typed fuel ufuel Σ cur_mod e' t) /\
  (forall fuel ufuel Σ cur_mod e t,
     nexpr_typed fuel ufuel Σ cur_mod e t ->
     (exists v, e = NEVal v) \/ e = NEPanic \/ exists e', nstep e e') /\
  (forall fuel ufuel Σ cur_mod e,
     nexpr_typed fuel ufuel Σ cur_mod e NTNever ->
     e = NEPanic \/ exists e', nstep e e') /\
  (* (g) Suspending-guard disjoint-scope epoch isolation *)
  (forall tag_v e0 arms,
     Forall (fun a => a.(ga_susp) = true ->
                      exists t, a.(ga_tag) = Some t /\ t <> tag_v) arms ->
     epoch_along_arms tag_v e0 arms = e0) /\
  (forall tag_v e0 prefix a suffix,
     (a.(ga_tag) = None \/ a.(ga_tag) = Some tag_v) ->
     a.(ga_susp) = true ->
     e0 < epoch_along_arms tag_v e0 (prefix ++ a :: suffix)).
Proof.
  repeat split; try reflexivity.
  - exact is_uninhabited_sound.
  - exact pure_cycle_conservatively_inhabited.
  - exact nty_fits_preserves_val.
  - exact matrix_exhaustive_sound.
  - exact opaque_uninhabited_empty_match_rejected.
  - exact impossible_arm_unreachable.
  - exact nexpr_preservation.
  - exact nexpr_progress.
  - exact never_expr_never_value.
  - exact suspending_guard_disjoint_tag_preserves_epoch.
  - exact suspending_guard_same_tag_advances_epoch.
Qed.

End KeelNeverExhaustiveness.

Export KeelNeverExhaustiveness.
