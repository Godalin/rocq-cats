From Cats.Set.Simplicial Require Import Cocycle.Pointwise.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.

Section GivenSource.
Universes u p.
Context (M : Monoid) (HC HC' : IsCommMagma M)
 (X Y : Fct (Δ^op) SetCat@{u p _ _}) (a a' b c : X ⇒ Z²(M))
 (E : a ≈N a') (h : Y ⇒ X).
Example actual_rewrite : CocyclePointwiseMulN M HC a b ≈N CocyclePointwiseMulN M HC a' b.
Proof. setoid_rewrite E. reflexivity. Qed.
Example original_precomposition := cocycle_pointwise_mul_precompose M HC a b h.
Example original_association := cocycle_pointwise_mul_assoc M HC a b c.
Example native_triangle (v : X 2)
  : two_cocycle_triangle_value_resp (CocyclePointwiseMulN M HC a b 2 v)
    = @bop M _ (two_cocycle_triangle_value_resp (a 2 v))
        (two_cocycle_triangle_value_resp (b 2 v)).
Proof. reflexivity. Qed.
Example independent_commutativity_witnesses
 : CocyclePointwiseMulN M HC a b ≈N CocyclePointwiseMulN M HC' a b.
Proof. intros n v. refine {|lower := _|}. intros x y z f g. reflexivity. Qed.
End GivenSource.
