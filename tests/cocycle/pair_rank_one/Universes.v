From Cats.Set.Simplicial Require Import Cocycle.Split.
From Cats Require Import
  Algebra.Monoid.Square
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
Section IndependentSizes.
Universes h e l k q m u p.
Constraint e < h, h < l, l < k, k < q, q < m, m < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{k q m})
  (F : Fct B(M) B(N)) (G : Fct B(N) B(M))
  (H : ∀ x : M, @fmap _ _ G tt tt (@fmap _ _ F tt tt x) ≈S x).
Definition selected_projection := MonoidSquareFstF M.
Definition selected_inclusion := MonoidSquareInlF M.
Definition actual_split
  : ((CocycleCoefficientN G : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M)) ∘Nv
      CocycleCoefficientN F) ≈N IdN
  := cocycle_coefficient_retraction F G H.

End IndependentSizes.

Section ReverseBounds.
Universes h e l q k m p u.
Constraint h < e, e < l, l < q, q < k, k < m, m < p, p < u.
Context (M : Monoid@{h e l}) (N : Monoid@{k q m})
  (F : Fct B(M) B(N)) (G : Fct B(N) B(M))
  (H : ∀ x : M, @fmap _ _ G tt tt (@fmap _ _ F tt tt x) ≈S x).
Definition reverse_actual_split
  : ((CocycleCoefficientN G : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M)) ∘Nv
      CocycleCoefficientN F) ≈N IdN
  := cocycle_coefficient_retraction F G H.
End ReverseBounds.
