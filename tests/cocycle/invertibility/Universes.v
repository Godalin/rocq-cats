From Cats Require Import Instance.Set.Simplicial.Cocycle.Invertibility.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (F : Fct B(M) B(N)) (H : is_fully_faithful F).
Definition native_inverse : Fct B(N) B(M) := CocycleFullInverseF F H.
Example selected_preimage_is_preserved (x : N)
  : @fmap _ _ native_inverse tt tt x = (fst H tt tt x).1.
Proof. reflexivity. Qed.
Example inverse_rewrites (x y : N) (E : x ≈S y)
  : @fmap _ _ native_inverse tt tt x ≈S @fmap _ _ native_inverse tt tt y.
Proof. setoid_rewrite E. reflexivity. Qed.
Definition low_equivalence
  : is_cocycle_homotopy_equiv
      (CocycleCoefficientN F : (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}) ⇒ Z²(N))
  := cocycle_fully_faithful_coefficient_equiv F H.
Definition high_equivalence
  : is_cocycle_homotopy_equiv
      (CocycleCoefficientN F : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  := cocycle_fully_faithful_coefficient_equiv F H.
Example same_model_inverse
  : high_equivalence.1 = CocycleCoefficientN native_inverse.
Proof. reflexivity. Qed.
Context (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)).
Definition all_map_criterion := cocycle_equiv_iff_recovered_fully_faithful a.
End IndependentSizes.
