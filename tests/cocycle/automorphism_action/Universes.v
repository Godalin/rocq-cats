From Cats.Set.Simplicial Require Import Cocycle.AutomorphismAction.
From Cats Require Import Algebra.Group.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope algebra_scope.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Context (M : Monoid@{h e l}) (N : Monoid@{e h l}).
Definition LargeGroup := CocycleAutGroup@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _} M.
Definition SmallAction : Fct B(LargeGroup) SetCat@{h e _ _} := CocycleAutActionF M.
Definition ReverseSmallAction
  : Fct B(CocycleAutGroup@{e h l u o _ _ _ _ _ _ _ _ _ _ _ _ _ _} N) SetCat@{e h _ _}
  := CocycleAutActionF N.
Definition faithful_small : is_faithful SmallAction := cocycle_aut_action_faithful M.
Example native_target : SmallAction tt = M.
Proof. reflexivity. Qed.
Example inverse_is_stored_action (f : LargeGroup) (x : M)
  : (cocycle_aut_action_is_iso M f).1 x = @fmap _ _ SmallAction tt tt f⁻¹ x.
Proof. reflexivity. Qed.
End IndependentSizes.
