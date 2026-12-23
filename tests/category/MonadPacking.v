From Cats Require Import
  Cat.Monad.Strength
  Data.Bool.Group.
From Cats.Set.Computational Require Import State.

Local Open Scope monad_scope.

(** Packing over a fixed endofunctor keeps the chosen operations and
    strength, even with competing instances in scope. *)

Section Choices.
Context {C : Cat} `{MC : !HasMonoidal C} (T : Fct C C)
  (H : HasMonad T) (S : HasStrength T) (K : @IsStrongMonad C MC T H S).
Context `{otherMonad : !HasMonad T} `{otherStrength : !HasStrength T}.

Let M := MakeMonad T H.
Let strong : StrongMonad C := StrongMonadOfMonad M S K.

(** Inference on [T] uses the local operations. The packed value
    keeps [H] and [S], even with the other instances in scope. *)

Example inferred_unit : η[T]%monad_fct = @monad_unit _ T otherMonad
  := eq_refl.

Example inferred_mul : μ[T]%monad_fct = @monad_mul _ T otherMonad
  := eq_refl.

Example selected_parent : StrongMonadToMonad strong = M
  := eq_refl.

Example selected_unit : η[strong] = @monad_unit _ T H
  := eq_refl.

Example selected_mul : μ[strong] = @monad_mul _ T H
  := eq_refl.

Example selected_strength : StrongMonad_hasStrength strong = S
  := eq_refl.

Fail Definition wrong_monad
  := StrongMonadOfMonad (MakeMonad T otherMonad) S K.
Fail Definition wrong_strength
  := StrongMonadOfMonad M otherStrength K.

End Choices.

(** The concrete strong state's operations reduce through both generated
    parent views without opening any of the packed laws. *)

Example state_unit_computes (value state : bool)
  : η[StateStrongM BoolS] BoolS value state = (value, state)
  := eq_refl.

Example state_join_computes (value state : bool)
  : μ[StateStrongM BoolS] BoolS
      (η[StateM BoolS] (StateF BoolS BoolS)
        (η[StateM BoolS] BoolS value))
      state
    = (value, state)
  := eq_refl.
