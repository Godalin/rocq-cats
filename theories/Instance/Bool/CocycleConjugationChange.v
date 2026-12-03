From Cats Require Export Instance.Bool.CocycleAutomorphismTransport
  Algebra.Monoid.ConjugationChange.
From Cats Require Import Cat.Core Cat.Groupoid.CoreGpd Cat.Functor.Core Cat.Natural.

Local Open Scope algebra_scope.

(** * A Nonidentity Comparison with Identity Conjugation

    Inner transport by the first Boolean swap is naturally isomorphic to
    the identity functor, but its comparison component is not the group unit.
    The existing second-swap counterexample still separates its native action. *)

(** * 与恒等共轭的非恒等比较

    沿第一 Boolean 交换的内运输与恒等函子自然同构，但比较分量不是群单位。
    已有第二交换反例仍区分其原生作用。 *)

(** Compose the general change comparison with the accepted identity comparison.
    Both selected reverse components remain computational. *)

(** 将一般改变比较与已接收的恒等比较复合；两个所选逆分量均保持可计算。 *)

Definition BoolTripleAutInnerIso
  : BoolTripleAutSwapTransportF ≅N IdF.
Proof.
  pose (C := CoreCat (CocycleModelCat@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _})).
  transitivity (EndMonoidConjugationF (@iso_refl C BoolTripleMonoid)).
  - exact (end_monoid_conjugation_change_iso
      (CocycleTransportCoreIso BoolTripleSwap12N bool_triple_swap12_equivalence)
      (@iso_refl C BoolTripleMonoid)).
  - exact (@end_monoid_conjugation_id_iso C BoolTripleMonoid).
Defined.

(** The actual comparison swaps coefficients; it is not the unit loop. *)

(** 实际比较交换系数，因此不是单位圈。 *)

Lemma bool_triple_inner_comparison_not_unit
  : ¬ (BoolTripleAutInnerIso.1 tt ≈S (1 : BoolTripleAutGroup)).
Proof.
  intro H.
  assert (E : @fmap _ _ BoolTripleAutActionF tt tt (BoolTripleAutInnerIso.1 tt)
      ((true, false), false) ≈S
    @fmap _ _ BoolTripleAutActionF tt tt (1 : BoolTripleAutGroup)
      ((true, false), false)).
  { setoid_rewrite H. reflexivity. }
  destruct (Bool.diff_false_true (fst (fst E))).
Qed.
