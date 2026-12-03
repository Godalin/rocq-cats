From Cats Require Export Instance.Set.Simplicial.Cocycle.Coefficients.
From Cats Require Import Cat.Core Cat.Functor.Core Cat.Natural.

(** * Coefficient Retractions Give Actual Retractions

    Retain a single pointwise split equation. No reverse equation or
    invertibility hypothesis is needed. *)

(** * 系数收缩给出实际收缩

    保留一条逐点分裂方程；无需反向方程或可逆前提。 *)

Section Split.
Universes u p.
Context {M : Monoid} {N : Monoid} (F : Fct B(M) B(N)) (G : Fct B(N) B(M))
  (H : ∀ x : M, @fmap _ _ G tt tt (@fmap _ _ F tt tt x) ≈S x).

(** The original coefficient maps induce the actual one-sided retraction. *)

(** 原系数映射诱导实际单侧收缩。 *)

Lemma cocycle_coefficient_retraction
  : ((CocycleCoefficientN G : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M)) ∘Nv
      CocycleCoefficientN F) ≈N IdN.
Proof.
  transitivity (CocycleCoefficientN (G ∘F F)).
  - symmetry. apply cocycle_coefficient_comp.
  - transitivity (CocycleCoefficientN (IdF : Fct B(M) B(M))).
    + apply (snd (cocycle_coefficient_eq_iff _ _)). intros x. cbn. destruct (F tt). exact (H x).
    + apply cocycle_coefficient_id.
Qed.

End Split.
