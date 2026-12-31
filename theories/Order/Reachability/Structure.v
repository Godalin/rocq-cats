From Cats Require Export
  Order.Reachability.Core
  Order.Bounds.
From Cats.Cat Require Import
  Core
  Terminal
  Product.Core
  Coproduct.Core.

#[local]
Open Scope order_scope.
#[local]
Open Scope ob_scope.
#[local]
Open Scope hom_scope.

(** Terminal objects and products supply finite meets.
    The opposite constructions supply finite joins. *)

(** 终对象与积给出有限交，对偶构造给出有限并。 *)

Definition ReachPoset_HasTop (C : Cat) `{!HasTerminal C}
  : HasTop (ReachPoset C)
  := @Build_HasTop (ReachPoset C) _ 1 (λ _, !).

Definition ReachPoset_HasMeet (C : Cat) `{!HasProduct C}
  : HasMeet (ReachPoset C).
Proof.
  refine (@Build_HasMeet (ReachPoset C) _ (λ x y : C, (x × y)%ob) _).
  intros x y. split.
  - exact (π1[x,y], π2[x,y]).
  - exact (λ z f g, ⟨f, g⟩).
Defined.

Definition ReachPoset_HasBottom (C : Cat) `{!HasInitial C}
  : HasBottom (ReachPoset C)
  := @BottomOfLeast (ReachPoset C) _ (@Init C _) (@init C _).

Definition ReachPoset_HasJoin (C : Cat) `{!HasCoproduct C}
  : HasJoin (ReachPoset C).
Proof.
  pose (m := @ReachPoset_HasMeet (C^op) _).
  exact (@JoinOfUniversal (ReachPoset C) _ (@meet _ _ m)
    (@meet_universal _ _ m)).
Defined.
