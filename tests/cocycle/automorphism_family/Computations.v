From Cats.Set.Simplicial Require Import Cocycle.AutomorphismFamily.
From Cats Require Import
  Data.Bool.CocycleAutomorphismTransport
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.

Definition Fam := CocycleAutFamF@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.
Definition I := CocycleCoreOfHomotopy BoolTripleSwap12N bool_triple_swap12_equivalence.
Definition J := CocycleCoreOfHomotopy BoolTripleSwap23N bool_triple_swap23_equivalence.
Definition Change := @fmap _ _ Fam BoolTripleMonoid BoolTripleMonoid I.
Definition Triangle : BoolTripleCocycleModel 2
  := two_cocycle_triangle_resp (M := BoolTripleMonoid) ((true, true), false).
Example family_action_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((@fmap _ _ Change tt tt BoolTripleSwap23Aut).1 2 Triangle)
      = ((false, true), true).
Proof. reflexivity. Qed.
Definition Composition := @fmap_comp _ _ _ _ (isFct Fam)
  BoolTripleMonoid BoolTripleMonoid BoolTripleMonoid J I.
Example comparison_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((Composition.2 tt).1.1 2 Triangle) = ((true, true), false).
Proof. reflexivity. Qed.
Definition Identity := @fmap_id _ _ _ _ (isFct Fam) BoolTripleMonoid.
Example identity_comparison_inverse_computes
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((Identity.2 tt).1.1 2 Triangle) = ((true, true), false).
Proof. reflexivity. Qed.
Example reverse_loop_computes
  : @fmap _ _ BoolTripleAutActionF tt tt
      (@fmap _ _ (@fmap _ _ Fam BoolTripleMonoid BoolTripleMonoid (J ∘ I))
        tt tt BoolTripleSwap12Aut) ((true, true), false) = ((false, true), true).
Proof. reflexivity. Qed.
Fail Definition wrong_identity_action
  : two_cocycle_triangle_value_resp (M := BoolTripleMonoid)
      ((@fmap _ _ Change tt tt BoolTripleSwap23Aut).1 2 Triangle)
      = ((true, false), true) := eq_refl.

Local Open Scope algebra_scope.
Definition Cycle : BoolTripleAutGroup := BoolTripleSwap23Aut ⋅ BoolTripleSwap12Aut.
Definition TransportedCycle := @fmap _ _ Change tt tt Cycle.
Example conjugated_cycle_computes
  : @fmap _ _ BoolTripleAutActionF tt tt TransportedCycle ((true, false), false)
      = ((false, true), false).
Proof. reflexivity. Qed.
Example selected_inverse_cycle_computes
  : @fmap _ _ BoolTripleAutActionF tt tt
      (@inv _ _ _ (Group_hasInv BoolTripleAutGroup) TransportedCycle)
        ((true, false), false)
      = ((false, false), true).
Proof. reflexivity. Qed.
