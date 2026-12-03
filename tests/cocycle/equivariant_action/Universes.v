From Cats Require Import Instance.Set.Simplicial.Cocycle.EquivariantAction.

Section LargeCells.
Universes e h l u p.
Constraint e < h, h < l, l < u, u < p.
Context {M N : Monoid@{h e l}}
  (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  (H : is_cocycle_homotopy_equiv a).
Definition LargeCellsComparison := cocycle_aut_action_transport_iso a H.
Example LargeCells_native_forward (x : M)
  : LargeCellsComparison.1 tt x = @fmap _ _ (CocycleRecoveredF a) tt tt x.
Proof. reflexivity. Qed.
Example LargeCells_native_reverse (x : N)
  : (LargeCellsComparison.2 tt).1 x = @fmap _ _ (CocycleRecoveredF H.1) tt tt x.
Proof. reflexivity. Qed.
End LargeCells.

Section LargeEqualities.
Universes h e l p u.
Constraint h < e, e < l, l < p, p < u.
Context {M N : Monoid@{h e l}}
  (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  (H : is_cocycle_homotopy_equiv a).
Definition LargeEqualitiesComparison := cocycle_aut_action_transport_iso a H.
Example LargeEqualities_native_forward (x : M)
  : LargeEqualitiesComparison.1 tt x = @fmap _ _ (CocycleRecoveredF a) tt tt x.
Proof. reflexivity. Qed.
Example LargeEqualities_native_reverse (x : N)
  : (LargeEqualitiesComparison.2 tt).1 x = @fmap _ _ (CocycleRecoveredF H.1) tt tt x.
Proof. reflexivity. Qed.
End LargeEqualities.

