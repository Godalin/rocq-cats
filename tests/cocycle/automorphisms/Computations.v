From Cats Require Import Instance.Bool.CocycleAutomorphisms Instance.Bool.CocycleEquivalences.
Local Open Scope algebra_scope.

Definition TripleTriangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, false), false).
Definition Cycle : BoolTripleAutGroup := BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut.

Example retained_map : BoolTripleSwap12Aut.1 = BoolTripleSwap12N.
Proof. reflexivity. Qed.
Example selected_inverse : (BoolTripleSwap12Aut⁻¹).1 = BoolTripleSwap12N.
Proof. reflexivity. Qed.
Example reverse_composite_is_preserved
  : (Cycle⁻¹).1 = BoolTripleSwap12N ∘Nv BoolTripleSwap23N.
Proof. reflexivity. Qed.
Example opposite_products_compute
  : (two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
        (Cycle.1 2 TripleTriangle),
      two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
        ((BoolTripleSwap12Aut ⋅ BoolTripleSwap23Aut).1 2 TripleTriangle))
      = (((false, false), true), ((false, true), false)).
Proof. reflexivity. Qed.
Example inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((Cycle⁻¹).1 2 TripleTriangle) = ((false, true), false).
Proof. reflexivity. Qed.
Example inverse_product_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((Cycle⁻¹ ⋅ Cycle).1 2 TripleTriangle) = ((true, false), false).
Proof. reflexivity. Qed.
Definition not_commutative := bool_triple_aut_not_commutative.
Example inverse_rewrites_under_multiplication
  : BoolTripleSwap12Aut⁻¹ ⋅ BoolTripleSwap23Aut ≈S
      BoolTripleSwap12Aut ⋅ BoolTripleSwap23Aut.
Proof. setoid_rewrite bool_triple_aut12_inverse. reflexivity. Qed.
