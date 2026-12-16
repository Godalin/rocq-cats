From Cats Require Import
  Algebra.Ring.Preadditive.

Local Open Scope algebra_scope.

Section RingOperations.
Universes u e l.
Constraint u < e, e < l.
Context (R : Ring@{u e l}).
Let S := OneObjRing (RingOneObj R).
Context (a b : S).

Example recover_sum : a + b = @mul R (Ring_hasAdd R) a b
  := eq_refl.

Example recover_product
  : a ⋅ b = @mul R (Ring_hasMul R) a b
  := eq_refl.

Example recover_unit
  : (1 : OneObjRing (RingOneObj R)) = (1 : R)
  := eq_refl.

Example map_computes
  : (ring_one_obj_iso.1 R).1.1 a = a
  := eq_refl.

End RingOperations.

Section HomSets.
Context {C : PreadditiveCat} {X Y Z : C}
  (f g : Hom X Y) (h : Hom Y Z).

Example rewrite_sum (E : f ≈ g) : h ∘ (f +ₕ g) ≈ h ∘ g +ₕ h ∘ g.
Proof. rewrite comp_add_l, E. reflexivity. Qed.

End HomSets.
