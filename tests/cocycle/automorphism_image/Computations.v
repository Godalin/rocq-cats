From Cats Require Import Instance.Bool.CocycleAutomorphismImage Instance.Bool.CocycleEquivalences.
Local Open Scope algebra_scope.
Definition Triangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, false), false).
Example constructed_forward_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (BoolTripleSwap12CoefficientAut.1 2 Triangle) = ((false, true), false).
Proof. reflexivity. Qed.
Example constructed_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((BoolTripleSwap12CoefficientAut⁻¹).1 2 Triangle) = ((false, true), false).
Proof. reflexivity. Qed.
Example representative_action_computes
  : @fmap _ _ BoolTripleAutActionF tt tt BoolTripleSwap12CoefficientAut ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Example reconstruction_rewrites
  : BoolTripleSwap12CoefficientAut ⋅ BoolTripleSwap23Aut ≈S
      BoolTripleSwap12Aut ⋅ BoolTripleSwap23Aut.
Proof. setoid_rewrite bool_triple_coefficient_swap_is_original. reflexivity. Qed.
Definition collapse_is_not_representable := bool_collapse_no_aut_action.
