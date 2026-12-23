From Cats.Set.Simplicial Require Import Cocycle.Automorphisms.
From Cats Require Import Algebra.Group.Core.
Local Open Scope algebra_scope.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l}).
Definition low_aut := CocycleAutGroup@{h e l u o _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Definition high_aut := CocycleAutGroup@{e h l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} N.
Context (a : (Z²(N) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
    (H : is_cocycle_homotopy_equiv a).
Definition retained_aut : high_aut := CocycleAutOfHomotopy a H.
Example supplied_inverse_is_preserved : (retained_aut⁻¹).1 = H.1.
Proof. unfold retained_aut. destruct H as [b [L R]]. reflexivity. Qed.
Example inverse_native (f : low_aut) : (f⁻¹).1 = f.2.1.
Proof. reflexivity. Qed.
Definition generated_equality (f g : high_aut)
  : (f ≈S g) ↔ ((f.1 : CocycleHomotopyMapS (M := N) Z²(N)) ≈S g.1)
  := cocycle_aut_homotopy_iff f g.
End IndependentSizes.
