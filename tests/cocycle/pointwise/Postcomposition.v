From Cats Require Import Instance.Set.Simplicial.Cocycle.Pointwise Algebra.Monoid.Commutative
 Cat.Core Cat.Functor.Core Cat.Natural.
Section LowEquality.
Universes h e l k u p. Constraint e < h, h < l, l < k, k < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h k})
 (HC : IsCommMagma M) (HD : IsCommMagma N) (F : Fct B(M) B(N))
 (X : Fct (Δ^op) SetCat@{u p _ _}) (a a' b : X ⇒ Z²(M)) (E : a ≈N a').
Definition strict_low := cocycle_pointwise_mul_postcompose M N HC HD F a b.
Example actual_rewrite : (CocycleCoefficientN F ∘Nv CocyclePointwiseMulN M HC a b) ≈N
 (CocycleCoefficientN F ∘Nv CocyclePointwiseMulN M HC a' b).
Proof. setoid_rewrite E. reflexivity. Qed.
End LowEquality.
Section HighEquality.
Universes h e l k u p. Constraint h < e, e < l, l < k, k < p, p < u.
Context (M : Monoid@{h e l}) (N : Monoid@{e h k})
 (HC : IsCommMagma M) (HD : IsCommMagma N) (F : Fct B(M) B(N))
 (X : Fct (Δ^op) SetCat@{u p _ _}) (a b : X ⇒ Z²(M)).
Definition strict_high := cocycle_pointwise_mul_postcompose M N HC HD F a b.
End HighEquality.
