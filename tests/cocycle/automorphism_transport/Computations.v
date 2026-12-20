From Cats Require Import Instance.Bool.CocycleAutomorphismTransport.
Local Open Scope algebra_scope.

Definition Transported := @fmap _ _ BoolTripleAutSwapTransportF tt tt BoolTripleSwap23Aut.
Definition Comparison := cocycle_aut_transport_equivalence
  BoolTripleSwap12N bool_triple_swap12_equivalence.

Example conjugation_computes
  : @fmap _ _ BoolTripleAutActionF tt tt Transported ((true, true), false)
      = ((false, true), true).
Proof. reflexivity. Qed.

Example chosen_reverse_computes
  : @fmap _ _ BoolTripleAutActionF tt tt
      (@fmap _ _ Comparison.2.1 tt tt Transported) ((true, true), false)
      = ((true, false), true).
Proof. reflexivity. Qed.

Example selected_inverse_computes
  : @fmap _ _ BoolTripleAutActionF tt tt (@inv _ _ _
    (Group_hasInv BoolTripleAutGroup) Transported)
    ((true, true), false)
      = ((false, true), true).
Proof. reflexivity. Qed.

Example inverse_rewrites (f : BoolTripleAutGroup)
  : @fmap _ _ BoolTripleAutSwapTransportF tt tt (@inv _ _ _
    (Group_hasInv BoolTripleAutGroup) f)
    ≈S @inv _ _ _ (Group_hasInv BoolTripleAutGroup)
        (@fmap _ _ BoolTripleAutSwapTransportF tt tt f).
Proof. apply cocycle_aut_transport_inv. Qed.

Example multiplication_rewrites (f g : BoolTripleAutGroup)
  : @fmap _ _ BoolTripleAutSwapTransportF tt tt (f ⋅ g)
    ≈S (@fmap _ _ BoolTripleAutSwapTransportF tt tt f
          : BoolTripleAutGroup)
        ⋅ (@fmap _ _ BoolTripleAutSwapTransportF tt tt g).
Proof.
  exact (@fmap_comp _ _ _ _ (isFct BoolTripleAutSwapTransportF)
    tt tt tt f g).
Qed.

Example concrete_rewrite (x : BoolTripleMonoid)
  : @fmap _ _ BoolTripleAutActionF tt tt
      (@fmap _ _ BoolTripleAutSwapTransportF tt tt BoolTripleSwap23Aut) x ≈S
      @fmap _ _ BoolTripleAutActionF tt tt
        ((BoolTripleSwap12Aut ⋅ BoolTripleSwap23Aut) ⋅ BoolTripleSwap12Aut) x.
Proof. setoid_rewrite bool_triple_aut_transport_mul. reflexivity. Qed.

Fail Definition wrong_order
  : @fmap _ _ BoolTripleAutActionF tt tt Transported ((true, true), false)
      = ((true, false), true) := eq_refl.

Definition Triangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, true), false).

Example actual_triangle_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      (Transported.1 2 Triangle) = ((false, true), true).
Proof. reflexivity. Qed.

Example stored_unit_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((((fst Comparison.2.2).2 tt).1).1 2 Triangle) = ((true, true), false).
Proof. reflexivity. Qed.

Example stored_counit_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((((snd Comparison.2.2).2 tt).1).1 2 Triangle) = ((true, true), false).
Proof. reflexivity. Qed.
