(** Iris 4.5.0 base logic & Proof Mode sanity check for KeelProofs.
    M2 (FV-1), M3 (FV-3a), and M4 (FV-2) build directly on this Iris setup. *)

From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import invariants.

Section KeelIrisSanity.
  Context `{!invGS Σ}.

  Lemma keel_iris_framing_sanity (P Q R : iProp Σ) :
    (P -∗ Q) -∗ (P ∗ R -∗ Q ∗ R).
  Proof.
    iIntros "Hpq [Hp Hr]".
    iSplitL "Hpq Hp".
    - by iApply "Hpq".
    - done.
  Qed.
End KeelIrisSanity.
