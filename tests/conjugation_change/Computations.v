From Cats Require Import Instance.Bool.CocycleConjugationChange
  Cat.Core Cat.Functor.Core Cat.Natural.
Local Open Scope algebra_scope.
Definition I := CocycleTransportCoreIso BoolTripleSwap12N bool_triple_swap12_equivalence.
Definition J := CocycleTransportCoreIso BoolTripleSwap23N bool_triple_swap23_equivalence.
Definition Change := end_monoid_conjugation_change_iso I J.
Example nonunit_forward_computes
  : @fmap _ _ BoolTripleAutActionF tt tt (Change.1 tt) ((true, false), false)
      = ((false, false), true).
Proof. reflexivity. Qed.
Example selected_reverse_computes
  : @fmap _ _ BoolTripleAutActionF tt tt ((Change.2 tt).1) ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Example reverse_roundtrip_computes
  : @fmap _ _ BoolTripleAutActionF tt tt ((Change.2 tt).1)
      (@fmap _ _ BoolTripleAutActionF tt tt (Change.1 tt) ((true, false), false))
      = ((true, false), false).
Proof. reflexivity. Qed.
Example inner_component_computes
  : @fmap _ _ BoolTripleAutActionF tt tt (BoolTripleAutInnerIso.1 tt) ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Example inner_inverse_component_computes
  : @fmap _ _ BoolTripleAutActionF tt tt ((BoolTripleAutInnerIso.2 tt).1) ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Definition Triangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, false), false).
Example actual_triangle_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((Change.1 tt).1 2 Triangle) = ((false, false), true).
Proof. reflexivity. Qed.
Example native_actions_still_different
  : ¬ (@fmap _ _ BoolTripleAutSwapTransportF tt tt BoolTripleSwap23Aut ≈S BoolTripleSwap23Aut).
Proof. exact bool_triple_transport_not_identity. Qed.
Example comparison_still_not_unit
  : ¬ (BoolTripleAutInnerIso.1 tt ≈S (1 : BoolTripleAutGroup)).
Proof. exact bool_triple_inner_comparison_not_unit. Qed.
Fail Definition wrong_reverse
  : @fmap _ _ BoolTripleAutActionF tt tt ((Change.2 tt).1) ((true, false), false)
      = ((false, false), true) := eq_refl.
