From Cats.Set.Simplicial Require Import Cocycle.ProductUniversal.
From Cats Require Import Cat.Product.Core.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (A : Fct (Δ^op) SetCat@{u p _ _})
    (f f' : A ⇒ Z²(M)) (g : A ⇒ Z²(N)) (H : f ≈N f').
Definition full_product_property
  : @is_product (FctCat (Δ^op) SetCat@{u p _ _}) Z²(M) Z²(N)
      Z²(CocycleProductMonoid M N)
      (CocycleCoefficientN (CocycleProductFstF M N))
      (CocycleCoefficientN (CocycleProductSndF M N))
  := cocycle_model_product_universal M N.
Definition low_product_property
  : @is_product (FctCat (Δ^op) SetCat@{u o _ _}) Z²(M) Z²(N)
      Z²(CocycleProductMonoid M N)
      (CocycleCoefficientN (CocycleProductFstF M N))
      (CocycleCoefficientN (CocycleProductSndF M N))
  := cocycle_model_product_universal M N.
Definition arbitrary_source_pair := CocycleModelPairN M N f g.
Example pairing_rewrites
  : CocycleModelPairN M N f g ≈N CocycleModelPairN M N f' g.
Proof. setoid_rewrite H. reflexivity. Qed.
End IndependentSizes.
