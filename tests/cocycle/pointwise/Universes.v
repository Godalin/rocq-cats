From Cats Require Import Instance.Set.Simplicial.Cocycle.Pointwise
 Algebra.Monoid.Commutative Cat.Core Cat.Functor.Core Cat.Natural.
Section LowEquality.
Universes h e l u p. Constraint e < h, h < l, l < u, u < p.
Context (M : Monoid@{h e l}) (HC : IsCommMagma M)
 (X : Fct (Δ^op) SetCat@{u p _ _}) (a b : X ⇒ Z²(M)).
Definition strict_low := CocyclePointwiseMulN M HC a b.
End LowEquality.
Section HighEquality.
Universes h e l u p. Constraint h < e, e < l, l < p, p < u.
Context (M : Monoid@{h e l}) (HC : IsCommMagma M)
 (X : Fct (Δ^op) SetCat@{u p _ _}) (a b : X ⇒ Z²(M)).
Definition strict_high := CocyclePointwiseMulN M HC a b.
End HighEquality.
