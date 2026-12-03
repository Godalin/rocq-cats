From Cats Require Import
  Instance.Bool.CocycleAllMaps.

Local Open Scope algebra_scope.

Definition PresentedCollapse : BoolCocycleModel ⇒ BoolCocycleModel
  := IdN ∘Nv (IdN ∘Nv BoolCocycleCollapseN).

Example recovered_identity_coefficient
  : @fmap _ _ (CocycleRecoveredF (IdN : BoolCocycleModel ⇒ BoolCocycleModel))
      tt tt true = true.
Proof. reflexivity. Qed.

Example recovered_composite_coefficient
  : @fmap _ _ (CocycleRecoveredF PresentedCollapse) tt tt true = false.
Proof. reflexivity. Qed.

Example recovered_identity_coefficient_false
  : @fmap _ _ (CocycleRecoveredF (IdN : BoolCocycleModel ⇒ BoolCocycleModel))
      tt tt false = false.
Proof. reflexivity. Qed.

Example recovery_preserves_original_representative
  : (bool_cocycle_as_coefficient_class_resp PresentedCollapse).1 = PresentedCollapse.
Proof. reflexivity. Qed.

Example recovered_membership_functor_computes
  : @fmap _ _ (bool_cocycle_as_coefficient_class_resp PresentedCollapse).2.1
      tt tt true = false.
Proof. reflexivity. Qed.

Example full_classifier_computes
  : (bool_cocycle_all_map_value_resp (IdN : BoolCocycleModel ⇒ BoolCocycleModel),
      bool_cocycle_all_map_value_resp PresentedCollapse) = (true, false).
Proof. reflexivity. Qed.

Example full_bundled_forward_computes
  : lower (bool_cocycle_all_map_iso.1 (Lift PresentedCollapse)) = false.
Proof. reflexivity. Qed.

Example full_bundled_inverse_computes (b : BoolS)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (lower (bool_cocycle_all_map_iso.2.1 (Lift b)) 2 bool_cocycle_triangle) = b.
Proof. destruct b; reflexivity. Qed.

Example coefficient_inverse_component_computes
  : ((cocycle_recovery_coefficient_iso BoolCollapseF).2 tt).1 = false.
Proof. reflexivity. Qed.

Example arbitrary_presentation_is_recovered
  : CocycleCoefficientN (CocycleRecoveredF PresentedCollapse) ≈N PresentedCollapse.
Proof. apply cocycle_map_recovery_η. Qed.

Example arbitrary_presentation_classifies
  : bool_cocycle_all_map_repr_resp (bool_cocycle_all_map_value_resp PresentedCollapse)
      ≈S PresentedCollapse.
Proof. apply bool_cocycle_all_map_η. Qed.

Example old_distinct_classes_still_distinct
  : ¬ ((IdN : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel) ≈S PresentedCollapse).
Proof.
  intro E.
  pose proof (@func_proper _ _ bool_cocycle_all_map_value_resp _ _ E) as H.
  change (true = false) in H. discriminate H.
Qed.
