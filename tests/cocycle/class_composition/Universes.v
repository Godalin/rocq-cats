From Cats Require Import
  Instance.Bool.CocycleClassComposition.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l}).

Definition low_equality_composition
  : HasMagma (CocycleHomotopyMapS (M := M)
      (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}))
  := cocycle_homotopy_HasMagma M.

Definition high_equality_composition
  : HasMagma (CocycleHomotopyMapS (M := N)
      (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}))
  := cocycle_homotopy_HasMagma N.

Definition low_unit
  : (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}) ⇒ Z²(M)
  := @bop_unit _ _ (Monoid_hasUnit (CocycleHomotopyMonoid M)).

Definition high_unit
  : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)
  := @bop_unit _ _ (Monoid_hasUnit (CocycleHomotopyMonoid N)).

Context (X Y : Fct (Δ^op) SetCat@{u p _ _})
    (a : X ⇒ Y) (b : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)).

Definition precomposition_action
  : CocycleHomotopyMapS (M := N) Y →r CocycleHomotopyMapS (M := N) X
  := cocycle_homotopy_precomp_resp a.

Definition postcomposition_action
  : CocycleHomotopyMapS (M := N) Y →r CocycleHomotopyMapS (M := N) Y
  := cocycle_homotopy_postcomp_resp b.

Context (f g : Y ⇒ (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}))
    (H : SimplicialHomotopy f g).

Definition precompose_whole_homotopy
  : ((f ∘Nv a) : CocycleHomotopyMapS (M := N) X) ≈S (g ∘Nv a)
  := func_proper precomposition_action _ _ (cocycle_homotopy_map_step H).

Definition postcompose_whole_homotopy
  : ((b ∘Nv f) : CocycleHomotopyMapS (M := N) Y) ≈S (b ∘Nv g)
  := func_proper postcomposition_action _ _ (cocycle_homotopy_map_step H).

End IndependentSizes.

Local Open Scope algebra_scope.

Section ActualRewriting.
Context (x x' y : BoolCoefficientMapClassS_Monoid) (E : x ≈S x').

Example product_class_rewrite : x ⋅ y ≈S x' ⋅ y.
Proof. rewrite E. reflexivity. Qed.

End ActualRewriting.
