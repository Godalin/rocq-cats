From Cats Require Import Instance.Bool.CocycleEquivalences.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l})
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u o _ _}) ⇒ Z²(N))
    (b : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (H : is_cocycle_homotopy_equiv a)
    (K : b ⦂ Z²(M) ≅N Z²(N)).

Definition low_equivalence_comparison : a ⦂ Z²(M) ≅N Z²(N)
  := cocycle_homotopy_equiv_nat_iso a H.

Definition high_actual_inverse : is_cocycle_homotopy_equiv b
  := cocycle_nat_iso_homotopy_equiv b K.

Example original_inverse_is_preserved
  : (cocycle_homotopy_equiv_is_iso a H).1 = H.1.
Proof. destruct H as [g [L R]]. reflexivity. Qed.

Example inverse_roundtrip_preserves_map
  : (cocycle_is_iso_homotopy_equiv a (cocycle_homotopy_equiv_is_iso a H)).1 = H.1.
Proof. destruct H as [g [L R]]. reflexivity. Qed.

Example component_inverse_is_preserved (n : nat)
  : (low_equivalence_comparison n).1 = H.1 n.
Proof. unfold low_equivalence_comparison. destruct H as [g [L R]]. reflexivity. Qed.

Example specified_component_inverse_is_preserved (n : nat)
  : high_actual_inverse.1 n = (K n).1.
Proof. reflexivity. Qed.

End IndependentSizes.
