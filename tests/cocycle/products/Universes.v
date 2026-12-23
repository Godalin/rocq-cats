From Cats.Set.Simplicial Require Import Cocycle.Product.
From Cats Require Import Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import Product.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l}).
Definition low_comparison
  : (Z²(CocycleProductMonoid M N) : Fct (Δ^op) SetCat@{u o _ _}) ≅N
      @PointwiseProductF _ _ SetCat_HasProduct
        (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}) Z²(N)
  := cocycle_product_iso M N.
Definition high_comparison
  : (Z²(CocycleProductMonoid M N) : Fct (Δ^op) SetCat@{u p _ _}) ≅N
      @PointwiseProductF _ _ SetCat_HasProduct
        (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) Z²(N)
  := cocycle_product_iso M N.
Example selected_inverse (n : nat)
  : (high_comparison.2 n).1 = CocycleProductJoinN M N n.
Proof. reflexivity. Qed.
Context (J : Cat) (c c' : TwoCocycle J M) (d : TwoCocycle J N)
    (H : TwoCocycleEq c c').
Example pair_rewrites : TwoCocycleEq (TwoCocyclePair c d) (TwoCocyclePair c' d).
Proof. setoid_rewrite H. reflexivity. Qed.
End IndependentSizes.
