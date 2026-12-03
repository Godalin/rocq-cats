From Cats Require Import
  Instance.Bool.CocycleAllMaps.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}) ⇒ Z²(N))
    (b c : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)).

Definition low_equality_recovery : Fct B(M) B(N) := CocycleRecoveredF a.
Definition high_equality_recovery : Fct B(M) B(N) := CocycleRecoveredF b.

Example low_recovery_roundtrip : CocycleCoefficientN low_equality_recovery ≈N a.
Proof. apply cocycle_map_recovery_η. Qed.

Example high_recovery_roundtrip : CocycleCoefficientN high_equality_recovery ≈N b.
Proof. apply cocycle_map_recovery_η. Qed.

Definition full_map_rigidity
  : ((b : CocycleHomotopyMapS (M := N) (Z²(M))) ≈S c) ↔ b ≈N c
  := cocycle_all_map_homotopy_iff b c.

Context (F : Fct B(M) B(N)).

Definition recovered_functor_comparison
  : (CocycleRecoveredF (CocycleCoefficientN F :
      (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))) ≅N F
  := cocycle_recovery_coefficient_iso F.

End IndependentSizes.

Section IndependentLifts.
Universes u p.
Constraint u < p.

Definition higher_equality_all_maps
  : LiftS@{_ _ u p} (CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel)
      ≅[SetCat@{u p _ _}] LiftS@{_ _ u p} BoolS
  := bool_cocycle_all_map_iso.

Definition lower_equality_all_maps
  : LiftS@{_ _ p u} (CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel)
      ≅[SetCat@{p u _ _}] LiftS@{_ _ p u} BoolS
  := bool_cocycle_all_map_iso.

End IndependentLifts.

Section ActualMapRewriting.
Context (a b : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel) (E : a ≈S b).

Example recovered_membership_rewrite
  : bool_cocycle_as_coefficient_class_resp a ≈S bool_cocycle_as_coefficient_class_resp b.
Proof. rewrite E. reflexivity. Qed.

End ActualMapRewriting.
