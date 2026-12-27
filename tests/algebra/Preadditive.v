From Cats Require Import
  Algebra.Group.Product
  Algebra.Ring.Preadditive.

Local Open Scope ring_scope.

Section AbelianSums.
#[local]
Open Scope additive_scope.
Context (A B X : AbGroup).

Example pair_computes (f : MonoidMap X A) (g : MonoidMap X B)
    (x : X)
  : @Cat.Product.Core.pair AbGroupCat _ A B X f g x = (f x, g x)
  := eq_refl.

Example sum_computes (h : MonoidMap A X) (k : MonoidMap B X)
    (a : A) (b : B)
  : @copair AbGroupCat _ A B X h k (a, b) = h a + k b
  := eq_refl.

End AbelianSums.

Section OneObjectPacking.
Context (C : Cat) (O : HasSoleObj C) (A : HasHomAddition C).

Timeout 3 Fail Definition no_bilinearity : OneObjPreadditive := C.

Context (B : @IsBilinear C A).

Example flat_one_object
  : (C : OneObjPreadditive) = MakeOneObjPreadditive C O A B
  := eq_refl.

End OneObjectPacking.

(** With both operations in scope, a projection from a reconstructed
    group cannot supply its own missing inverse. *)

Timeout 15 Fail Definition missing_negative (R : CommSemiring)
  : HasAbGroup R
  := _.

Timeout 10 Definition additive_components (R : CommRing)
  : HasAbGroup R
  := _.

Example chosen_addition (R : CommRing)
  : additive_components R
    = MakeHasAbGroup R (CommRing_hasAdd R)
        (CommRing_isAddAssoc R) (CommRing_hasZero R)
        (CommRing_hasNeg R) (CommRing_isAddComm R)
  := eq_refl.

Section RingOperations.
Universes u e l.
Constraint u < e, e < l.
Context (R : Ring@{u e l}).
Let S := OneObjRing (RingOneObj R).
Context (a b : S).

Example recover_sum : a + b = @bop R (Ring_hasAdd R) a b
  := eq_refl.

Example recover_product
  : a ⋅ b = @bop R (Ring_hasMul R) a b
  := eq_refl.

Example recover_unit
  : (1 : OneObjRing (RingOneObj R)) = (1 : R)
  := eq_refl.

Example map_computes
  : (ring_one_obj_iso.1 R) a = a
  := eq_refl.

End RingOperations.

Section HomSets.
Context {C : PreadditiveCat} {X Y Z : C}
  (f g : Hom X Y) (h : Hom Y Z).

Example rewrite_sum (E : f ≈ g) : h ∘ (f +ₕ g) ≈ h ∘ g +ₕ h ∘ g.
Proof. rewrite comp_add_l, E. reflexivity. Qed.

End HomSets.
