From Cats Require Import Instance.Set.Simplicial.Cocycle.InverseCriterion.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (b : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(M))
    (L : ∀ x : M, @fmap _ _ (CocycleRecoveredF b) tt tt
      (@fmap _ _ (CocycleRecoveredF a) tt tt x) ≈S x)
    (R : ∀ x : N, @fmap _ _ (CocycleRecoveredF a) tt tt
      (@fmap _ _ (CocycleRecoveredF b) tt tt x) ≈S x).
Definition actual_inverse := cocycle_inverse_of_actions a b L R.
Example reverse_is_preserved : actual_inverse.1 = b.
Proof. reflexivity. Qed.
Definition action_criterion := cocycle_left_inverse_action_iff a b.
End IndependentSizes.
