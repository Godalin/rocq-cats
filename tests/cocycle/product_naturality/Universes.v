From Cats.Set.Simplicial Require Import Cocycle.ProductNaturality.
From Cats Require Import Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import Product.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (M' : Monoid@{e h l}) (N' : Monoid@{h e l})
    (F : Fct B(M) B(M')) (G : Fct B(N) B(N')).
Definition low_split_square
  : (CocycleProductSplitN M' N' ∘Nv
      (CocycleCoefficientN (CocycleProductMapF F G) :
        (Z²(CocycleProductMonoid M N) : Fct (Δ^op) SetCat@{u o _ _}) ⇒ _)) ≈N
      (PointwiseProductN (CocycleCoefficientN F) (CocycleCoefficientN G) ∘Nv
        CocycleProductSplitN M N)
  := cocycle_product_split_naturality F G.
Definition high_join_square
  : (CocycleCoefficientN (CocycleProductMapF F G) ∘Nv
      (CocycleProductJoinN M N :
        @PointwiseProductF _ SetCat@{u p _ _} SetCat_HasProduct Z²(M) Z²(N) ⇒ _)) ≈N
      (CocycleProductJoinN M' N' ∘Nv
        PointwiseProductN (CocycleCoefficientN F) (CocycleCoefficientN G))
  := cocycle_product_join_naturality F G.
Context (M'' N'' : Monoid) (F' : Fct B(M') B(M'')) (G' : Fct B(N') B(N'')).
Definition successive_action := cocycle_product_map_comp F G F' G'.
End IndependentSizes.
