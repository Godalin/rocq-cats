From Cats Require Import
  Instance.Bool.CocycleCoefficientClasses.

Section IndependentCoefficients.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (F G : Fct B(M) B(N)).

Definition low_equality_rigidity
  : ((CocycleCoefficientN F : CocycleHomotopyMapS (M := N)
      (Z²(M) : Fct (Δ^op) SetCat@{u o _ _})) ≈S CocycleCoefficientN G) ↔
    (∀ a : M, @fmap _ _ F tt tt a ≈S @fmap _ _ G tt tt a)
  := cocycle_coefficient_homotopy_iff F G.

Definition high_equality_rigidity
  : ((CocycleCoefficientN F : CocycleHomotopyMapS (M := N)
      (Z²(M) : Fct (Δ^op) SetCat@{u p _ _})) ≈S CocycleCoefficientN G) ↔
    (∀ a : M, @fmap _ _ F tt tt a ≈S @fmap _ _ G tt tt a)
  := cocycle_coefficient_homotopy_iff F G.

Context (H : SimplicialHomotopy
    (CocycleCoefficientN F : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (CocycleCoefficientN G)).

Definition actual_homotopy_forces_coefficients
  : ∀ a : M, @fmap _ _ F tt tt a ≈S @fmap _ _ G tt tt a
  := fst (cocycle_coefficient_homotopy_iff F G) (cocycle_homotopy_map_step H).

End IndependentCoefficients.

Section IndependentLifts.
Universes u p.
Constraint u < p.

Definition higher_lifted_equality
  : LiftS@{_ _ u p} BoolCoefficientMapClassS ≅[SetCat@{u p _ _}]
      LiftS@{_ _ u p} BoolS
  := bool_coefficient_class_iso.

Definition lower_lifted_equality
  : LiftS@{_ _ p u} BoolCoefficientMapClassS ≅[SetCat@{p u _ _}]
      LiftS@{_ _ p u} BoolS
  := bool_coefficient_class_iso.

End IndependentLifts.

Section ActualClassRewriting.
Context (x y : BoolCoefficientMapClassS) (E : x ≈S y).

Example class_invariant_rewrite
  : bool_coefficient_class_resp (bool_coefficient_class_value_resp x) ≈S
      bool_coefficient_class_resp (bool_coefficient_class_value_resp y).
Proof. rewrite E. reflexivity. Qed.

End ActualClassRewriting.
