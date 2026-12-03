From Cats Require Import Instance.Bool.CocycleAutomorphismAction Instance.Bool.CocycleEquivalences.
Local Open Scope algebra_scope.
Definition Cycle : BoolTripleAutGroup := BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut.

Example action_computes
  : @fmap _ _ BoolTripleAutActionF tt tt Cycle ((true, false), false)
      = ((false, false), true).
Proof. reflexivity. Qed.
Example inverse_action_computes
  : @fmap _ _ BoolTripleAutActionF tt tt Cycle⁻¹ ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Example selected_inverse_map_computes
  : (cocycle_aut_action_is_iso BoolTripleMonoid Cycle).1 ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Example inverse_roundtrip_computes
  : (cocycle_aut_action_is_iso BoolTripleMonoid Cycle).1
      (@fmap _ _ BoolTripleAutActionF tt tt Cycle ((true, false), false))
      = ((true, false), false).
Proof. reflexivity. Qed.
Example action_reflects_equality (f g : BoolTripleAutGroup)
    (H : @fmap _ _ BoolTripleAutActionF tt tt f ≈ @fmap _ _ BoolTripleAutActionF tt tt g)
  : f ≈S g.
Proof. exact (bool_triple_aut_action_faithful tt tt f g H). Qed.

Example inverse_action_rewrites (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleAutActionF tt tt BoolTripleSwap12Aut⁻¹ x ≈S
      @fmap _ _ BoolTripleAutActionF tt tt BoolTripleSwap12Aut x.
Proof. setoid_rewrite bool_triple_aut12_inverse. reflexivity. Qed.
