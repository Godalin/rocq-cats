From Cats Require Import Algebra.Monoid.ConjugationComposition
  Instance.Bool.CocycleAutomorphismTransport Cat.Core Cat.Functor.Core Cat.Natural.

Definition I := CocycleTransportCoreIso BoolTripleSwap12N bool_triple_swap12_equivalence.
Definition J := CocycleTransportCoreIso BoolTripleSwap23N bool_triple_swap23_equivalence.
Definition K := iso_trans I J.
Definition Forward : Fct B(BoolTripleAutGroup) B(BoolTripleAutGroup)
  := EndMonoidConjugationF K.
Definition Successive : Fct B(BoolTripleAutGroup) B(BoolTripleAutGroup)
  := EndMonoidConjugationF J ∘F EndMonoidConjugationF I.
Definition Comparison := end_monoid_conjugation_comp_iso I J.
Definition Triangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, true), false).
Definition Conjugated := @fmap _ _ Forward tt tt BoolTripleSwap12Aut.

Example composite_conjugation_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (Conjugated.1 2 Triangle) = ((false, true), true).
Proof. reflexivity. Qed.
Example successive_conjugation_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((@fmap _ _ Successive tt tt BoolTripleSwap12Aut).1 2 Triangle)
      = ((false, true), true).
Proof. reflexivity. Qed.
Example chosen_reverse_order_computes
  : @fmap _ _ (CocycleRecoveredF K.2.1.1) tt tt ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Example comparison_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((Comparison.2 tt).1.1 2 Triangle) = ((true, true), false).
Proof. reflexivity. Qed.
Example comparison_forward_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((Comparison.1 tt).1 2 Triangle) = ((true, true), false).
Proof. reflexivity. Qed.
Example actual_composition (f : BoolTripleAutGroup)
  : @fmap _ _ Forward tt tt f ≈S @fmap _ _ Successive tt tt f.
Proof. exact (end_monoid_conjugation_comp I J f). Qed.
Example actual_assoc := end_monoid_conjugation_assoc_coherence I J I.
Example actual_left_unit := end_monoid_conjugation_id_l_coherence I.
Example actual_right_unit := end_monoid_conjugation_id_r_coherence J.
Fail Definition wrong_reverse_order
  : @fmap _ _ (CocycleRecoveredF K.2.1.1) tt tt ((true, false), false)
      = ((false, false), true) := eq_refl.
