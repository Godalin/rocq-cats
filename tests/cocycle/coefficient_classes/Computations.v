From Cats Require Import
  Instance.Bool.CocycleCoefficientClasses.

Example class_values_compute (b : BoolS)
  : bool_coefficient_class_value_resp (bool_coefficient_class_resp b) = b.
Proof. destruct b; reflexivity. Qed.

Example selected_functors_compute (b : BoolS)
  : @fmap _ _ (bool_coefficient_class_resp b).2.1 tt tt true = b.
Proof. destruct b; reflexivity. Qed.

Example actual_representative_maps_compute
  : (two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        ((bool_coefficient_class_resp true).1 2 bool_cocycle_triangle),
      two_cocycle_triangle_value_resp (M := BoolS_Monoid)
        ((bool_coefficient_class_resp false).1 2 bool_cocycle_triangle))
      = (true, false).
Proof. reflexivity. Qed.

Program Definition LoopWitnessRepresentative : BoolCoefficientMapClassS
  := (IdN; (IdF; _)).
Next Obligation.
  transitivity (IdN : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel).
  - apply cocycle_homotopy_map_eq. apply cocycle_coefficient_id.
  - apply cocycle_homotopy_map_step.
    exact (SimplicialConstantHomotopy (IdN : BoolCocycleModel ⇒ BoolCocycleModel)).
Qed.

Program Definition CompositeWitnessRepresentative : BoolCoefficientMapClassS
  := ((IdN ∘Nv IdN); ((IdF ∘F IdF); _)).
Next Obligation.
  apply cocycle_homotopy_map_eq.
  intros n c. refine {|lower := _|}. intros x y z f g. reflexivity.
Qed.

Example invariant_ignores_membership_paths
  : (bool_coefficient_class_value_resp LoopWitnessRepresentative,
      bool_coefficient_class_value_resp CompositeWitnessRepresentative) = (true, true).
Proof. reflexivity. Qed.

Example membership_records_are_not_compared
  : LoopWitnessRepresentative ≈S CompositeWitnessRepresentative.
Proof.
  change ((IdN : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel) ≈S
    (IdN ∘Nv IdN)).
  apply cocycle_homotopy_map_eq. intros n x. reflexivity.
Qed.

Example chosen_identity_roundtrip
  : bool_coefficient_class_resp
      (bool_coefficient_class_value_resp LoopWitnessRepresentative) ≈S
      LoopWitnessRepresentative.
Proof. apply bool_coefficient_class_η. Qed.

Example actual_classes_remain_distinct
  : ¬ (bool_coefficient_class_resp true ≈S bool_coefficient_class_resp false).
Proof.
  intro E.
  pose proof (@func_proper _ _ bool_coefficient_class_value_resp _ _ E) as H.
  change (true = false) in H. discriminate H.
Qed.

Example bundled_forward_computes (b : BoolS)
  : lower (bool_coefficient_class_iso.1 (Lift (bool_coefficient_class_resp b))) = b.
Proof. destruct b; reflexivity. Qed.

Example bundled_inverse_retains_functor (b : BoolS)
  : @fmap _ _ (lower (bool_coefficient_class_iso.2.1 (Lift b))).2.1 tt tt true = b.
Proof. destruct b; reflexivity. Qed.
