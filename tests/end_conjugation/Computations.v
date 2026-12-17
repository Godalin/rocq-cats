From Cats Require Import Algebra.Group.Conjugation Instance.Bool.CocycleAutomorphisms
  Instance.Bool.CocycleEquivalences Cat.Functor.Core Cat.Natural.
Local Open Scope algebra_scope.

Definition C := B(BoolTripleAutGroup).
Definition SwapIso : tt ≅[C] tt.
Proof.
  exists BoolTripleSwap12Aut, BoolTripleSwap12Aut. split.
  - change (BoolTripleSwap12Aut ⋅ BoolTripleSwap12Aut ≈S (1 : BoolTripleAutGroup)).
    transitivity (BoolTripleSwap12Aut⁻¹ ⋅ BoolTripleSwap12Aut).
    + rewrite bool_triple_aut12_inverse. reflexivity.
    + apply mul_inv_l.
  - change (BoolTripleSwap12Aut ⋅ BoolTripleSwap12Aut ≈S (1 : BoolTripleAutGroup)).
    transitivity (BoolTripleSwap12Aut ⋅ BoolTripleSwap12Aut⁻¹).
    + rewrite bool_triple_aut12_inverse. reflexivity.
    + apply mul_inv_r.
Defined.
Definition Forward := EndMonoidConjugationF SwapIso.
Definition Backward := EndMonoidConjugationF (iso_symm SwapIso).
Definition Conjugated := @fmap _ _ Forward tt tt BoolTripleSwap23Aut.
Definition Returned := @fmap _ _ Backward tt tt Conjugated.
Definition Triangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, true), false).
Example conjugation_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (Conjugated.1 2 Triangle) = ((false, true), true).
Proof. reflexivity. Qed.
Example reverse_conjugation_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (Returned.1 2 Triangle) = ((true, false), true).
Proof. reflexivity. Qed.
Example selected_comparison_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (((end_monoid_conjugation_unit_iso SwapIso).2 tt).1.1 2 Triangle)
      = ((true, true), false).
Proof. reflexivity. Qed.
Definition inverse_preservation
  := @end_group_conjugation_inv C tt tt SwapIso
      (@EndHasInverse C (MonoidOneObjCat_IsGpd BoolTripleAutGroup) tt)
      (@EndHasInverse C (MonoidOneObjCat_IsGpd BoolTripleAutGroup) tt)
      BoolTripleSwap23Aut.
Example actual_roundtrip : Returned ≈S BoolTripleSwap23Aut.
Proof. exact (end_monoid_conjugation_l SwapIso BoolTripleSwap23Aut). Qed.
