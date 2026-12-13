From Cats Require Import
  Instance.Bool.CocycleClassComposition.

Local Open Scope algebra_scope.

Definition Class (b : BoolS) : BoolCoefficientMapClassS_Monoid
  := bool_coefficient_class_resp b.

Example multiplication_table_computes (a b : BoolS)
  : bool_coefficient_class_value_resp (Class a ⋅ Class b) = andb a b.
Proof. destruct a, b; reflexivity. Qed.

Example retained_composite_functor_computes (a b : BoolS)
  : @fmap _ _ (Class a ⋅ Class b).2.1 tt tt true = andb a b.
Proof. destruct a, b; reflexivity. Qed.

Example raw_composite_maps_compute (a b : BoolS)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((Class a ⋅ Class b).1 2 bool_cocycle_triangle) = andb a b.
Proof. destruct a, b; reflexivity. Qed.

Example unit_representative_computes
  : @fmap _ _ (1 : BoolCoefficientMapClassS_Monoid).2.1 tt tt true = true.
Proof. reflexivity. Qed.

(** An actual coefficient model whose endomorphism monoid is noncommutative. *)

Definition PairMonoid := EndMonoid (B(BoolS_Monoid) ×C B(BoolS_Monoid)) (tt, tt).
Definition PairModel : Fct (Δ^op) SetCat@{Set Set _ _} := Z²(PairMonoid).

Program Definition PairProjectionF : Fct B(PairMonoid) B(PairMonoid)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := (fst f, false)
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros [a b] [c d] [H K]. split; [exact H | reflexivity].
Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

Program Definition PairSwapF : Fct B(PairMonoid) B(PairMonoid)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := (snd f, fst f)
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [a b] [c d] [H K]. split; [exact K | exact H]. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

Definition PairEndMonoid := CocycleHomotopyMonoid PairMonoid.
Definition ProjectMap : PairEndMonoid := (CocycleCoefficientN PairProjectionF : PairModel ⇒ PairModel).
Definition SwapMap : PairEndMonoid := (CocycleCoefficientN PairSwapF : PairModel ⇒ PairModel).
Definition PairTriangle : PairModel 2 := two_cocycle_triangle_resp (M := PairMonoid) (true, false).

Example composition_order_computes
  : (two_cocycle_triangle_value_resp (M := PairMonoid)
        ((SwapMap ⋅ ProjectMap) 2 PairTriangle),
      two_cocycle_triangle_value_resp (M := PairMonoid)
        ((ProjectMap ⋅ SwapMap) 2 PairTriangle)) = ((false, true), (false, false)).
Proof. reflexivity. Qed.

Example full_endomorphism_monoid_is_not_commutative
  : ¬ (SwapMap ⋅ ProjectMap ≈S ProjectMap ⋅ SwapMap).
Proof.
  intro E.
  pose proof (@func_proper _ _
    (cocycle_homotopy_evaluation_resp (M := PairMonoid)
      (two_cocycle_simplex_unit 0) (cocycle_two_sphere_resp (M := PairMonoid) (true, false))) _ _ E) as H.
  change (((false, true) : PairMonoid) ≈S (false, false)) in H.
  destruct H as [H0 H1]. discriminate H1.
Qed.

Fail Definition no_default_class_multiplication : HasMagma BoolCoefficientMapClassS
  := ltac:(typeclasses eauto).

Fail Definition no_default_class_commutativity
  : @IsCommMagma BoolCoefficientMapClassS bool_coefficient_class_HasMagma
  := ltac:(typeclasses eauto).

Program Definition WholeHomotopyClass : BoolCoefficientMapClassS_Monoid
  := (IdN; (IdF; _)).
Next Obligation.
  transitivity (IdN : CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel).
  - apply cocycle_homotopy_map_eq. apply cocycle_coefficient_id.
  - apply cocycle_homotopy_map_step.
    exact (SimplicialConstantHomotopy (IdN : BoolCocycleModel ⇒ BoolCocycleModel)).
Qed.

Example composition_retains_whole_homotopy_membership
  : bool_coefficient_class_value_resp (WholeHomotopyClass ⋅ Class false) = false.
Proof. reflexivity. Qed.
