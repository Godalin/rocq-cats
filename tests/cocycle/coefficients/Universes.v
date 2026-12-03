From Cats Require Import
  Instance.Set.Simplicial.Cocycle.Coefficients.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (F : Fct B(M) B(N)).

Definition lower_equality_map
  : (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}) ⇒ Z²(N)
  := CocycleCoefficientN F.

Definition higher_equality_map
  : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)
  := CocycleCoefficientN F.

Context (n : nat)
    (b : BoundaryS (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) (S (3 + n))).

Definition actual_filler_comparison
  : higher_equality_map (S (3 + n))
      (@coskeletal_fill_resp _ 3 (two_cocycle_IsCoskeletal M) n b) ≈S
    @coskeletal_fill_resp _ 3 (two_cocycle_IsCoskeletal N) n
      (higher_equality_map ∘Nv b)
  := cocycle_coefficient_fill F n b.

End IndependentSizes.

Section GenericShape.
Universes o h e l u v w.
Constraint h < e, e < o, o < l, l < u, u < v, v < w.
Context (J : Cat@{o h e l l}) (M : Monoid@{u v w})
    (N : Monoid@{v u w}) (F : Fct B(M) B(N)).

Definition native_shape_action : TwoCocycleS (J := J) (M := M) →r _
  := two_cocycle_map_resp F.

Context (c d : TwoCocycleS (J := J) (M := M)) (E : c ≈S d).

Example actual_cocycle_rewrite
  : native_shape_action c ≈S native_shape_action d.
Proof. rewrite E. reflexivity. Qed.

End GenericShape.
