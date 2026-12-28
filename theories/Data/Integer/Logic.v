From Stdlib Require Import ZArith.ZArith.
From Cats.Data.Integer Require Export Spectrum.
From Cats.Logic.IPC Require Export Topology.

#[local]
Open Scope ipc_scope.

(** * Intuitionistic Logic on the Integer Spectrum

    Interpret the atom [p] by the basic open [D(2)]. At the
    even ideal it is not forced, but the generic point belongs
    to every neighborhood there and forces [p]. This one
    valuation separates [p], its negation and its double
    negation without any decision procedure on atom labels. *)

(** * 整数素谱上的直觉主义逻辑

    把原子命题 [p] 解释为基本开集 [D(2)]。偶数理想不强迫 [p]，
    但它的每个邻域都包含强迫 [p] 的泛点。用这一个赋值就能区分
    [p]、它的否定和双重否定，无需判定原子标签的相等。 *)

Section IntegerModel.
Context {V : Type} (p : V).

#[local]
Existing Instance Spectrum_HasBasis.

Definition IntegerValuation
  : V → OpenSet (Spectrum IntegerCommRing)
  := λ _, Distinguished IntegerCommRing 2%Z.

Lemma IntegerAtTwo_not_forced
  : ¬ forces IntegerValuation IntegerAtTwo (atom p).
Proof. exact (λ h, h eq_refl). Qed.

Lemma IntegerGeneric_forced
  : forces IntegerValuation IntegerGeneric (atom p).
Proof. intro h. discriminate. Qed.

(** Every point forces the double negation, including [(2)]. *)

(** 每个点都强迫双重否定，包括 [(2)]。 *)

Lemma IntegerValuation_double_neg (P : Spectrum IntegerCommRing)
  : forces IntegerValuation P (¬ᵢ ¬ᵢ atom p).
Proof.
  exact (generic_double_neg IntegerValuation (atom p) _
    IntegerGeneric_specializes IntegerGeneric_forced P).
Qed.

(** Neither classical principle has a derivation for an atom. *)

(** 对于原子命题，以下两条经典原则均不可导。 *)

Lemma not_excluded_middle
  : ¬ (⊢ᵢ atom p ∨ᵢ ¬ᵢ atom p).
Proof.
  exact (refute_excluded_middle IntegerValuation (atom p) _ _
    (IntegerGeneric_specializes IntegerAtTwo)
    IntegerAtTwo_not_forced IntegerGeneric_forced).
Qed.

Lemma not_double_neg_elim
  : ¬ (⊢ᵢ ¬ᵢ ¬ᵢ atom p ⇒ᵢ atom p).
Proof.
  intro d. apply IntegerAtTwo_not_forced.
  apply (forces_apply IntegerValuation IntegerAtTwo
    _ _ (forces_sound IntegerValuation d _)).
  exact (IntegerValuation_double_neg IntegerAtTwo).
Qed.

End IntegerModel.
