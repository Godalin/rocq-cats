From Cats Require Export
  Cat.Core
  Cat.Terminal.

(** Well-Pointed Category: equality on all global points detects equality. *)

(** 良点范畴：在所有全局点上的相等能够检测态射相等。 *)

Minks.Mixin IsWellPointed {C : Cat}
  extends HasTerminal C
  :=
  { well_pointed_ext {X Y : C} {f g : Hom X Y}
    : (∀ x : Hom 1 X, f ∘ x ≈ g ∘ x) → f ≈ g
  }.

Arguments IsWellPointed {_} _.
