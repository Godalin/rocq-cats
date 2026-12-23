From Cats Require Import
  Cat.Computational.Arrow.Apply
  Data.Bool.Group.
From Cats.Set.Category Require Import
  Core
  Product.
From Cats.Set.Computational Require Import State.
From Cats.Set.Category Require Import Terminal.

Local Open Scope computation_scope.

(** Two Arrows on the same pure functor may choose different context
    actions. Each bundle must use its own selected action. *)

Section SelectedAction.
Context {C K : Cat} `{MC : !HasMonoidal C} (F : Fct C K)
  (chosen : HasArrow F) `{other : !HasArrow F}.
Context {X Y : C} (Z : C) (f : Hom (F X) (F Y)).

Let A : Arrow C K := MakeArrow F chosen.

Example selected_functor : ArrowToFct A = F := eq_refl.

Example selected_action
  : context[A; Z; f] = @arrow_context C K MC F chosen X Y Z f
  := eq_refl.

Example inferred_action_on_functor
  : arrow_context F Z f = @arrow_context C K MC F other X Y Z f
  := eq_refl.

Fail Definition confused_actions
  : context[A; Z; f] = @arrow_context C K MC F other X Y Z f := eq_refl.

Example context_rewrite (g : Hom (F X) (F Y)) (H : f ≈ g)
  : context[A; Z; f] ≈ context[A; Z; g].
Proof. rewrite H. reflexivity. Qed.

End SelectedAction.

(** Packing preserves the parent and its Hom universe bounds.
    Application must use the chosen extension even when a competing
    instance is in scope. *)

Section SelectedApplication.
Universes o u p.
Constraint p < u, u < o.
Context {K : Cat@{o u p _ _}} (A : Arrow (SetCat@{u p _ _}) K)
  (chosen : @HasArrowApply K A (Arrow_hasArrow A))
  `{other : !@HasArrowApply K A (Arrow_hasArrow A)}.

Let AA := ArrowApplyOfArrow A chosen.

Example selected_parent_functor
  : ArrowToFct (ArrowApplyToArrow AA) = ArrowToFct A
  := eq_refl.

Example selected_parent_action
  : Arrow_hasArrow (ArrowApplyToArrow AA) = Arrow_hasArrow A
  := eq_refl.

Example selected_application (X Y : SetC@{u p})
  : apply[AA; X; Y] = @arrow_apply _ _ _ chosen X Y := eq_refl.

Example inferred_application (X Y : SetC@{u p})
  : arrow_apply (F := A) (X := X) (Y := Y)
    = @arrow_apply _ _ _ other X Y
  := eq_refl.

Fail Definition confused_applications (X Y : SetC@{u p})
  : apply[AA; X; Y] = @arrow_apply _ _ _ other X Y := eq_refl.

End SelectedApplication.

(** Dynamic application runs the actual supplied state transition. *)

Example state_application_computes
    (f : BoolS →r StateF BoolS BoolS) (input state : bool)
  : apply[StateArrowApply BoolS; BoolS; BoolS] (f, input) state
    = f input state
  := eq_refl.
