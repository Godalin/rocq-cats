From Cats Require Import
  Cat.Computational.Freyd.RoundTrip
  Instance.Bool.Group
  Instance.Set.Cartesian
  Instance.Set.State.

Local Open Scope computation_scope.

(** Packing does not select another structure on the same native functor. *)

Section Choices.
Context {C K : Cat} (F : Fct C K) (chosen other : HasFreyd F).

Let packed := MakeFreydCat F chosen.

Example selected_functor : FreydCatToFct packed = F
  := eq_refl.

Example selected_product
  : @hasValueProduct C K packed (hasFreyd packed)
    = @hasValueProduct C K F chosen
  := eq_refl.

Example selected_boundary (X Y : C)
  : @freyd_tensor_objects C K packed (hasFreyd packed) X Y
    = @freyd_tensor_objects C K F chosen X Y
  := eq_refl.

Example transported_boundary (X Y : C)
  : (FreydTensorIso packed X Y).1
    = @eq_to_hom (FreydComputations F) _ _
        (@freyd_tensor_objects C K F chosen X Y)
  := eq_refl.

Fail Check (eq_refl : hasFreyd packed = other).

End Choices.

(** Reindexing the actual state computation and returning to an Arrow
    still runs the supplied state transition. *)

Example state_round_trip_context (f : BoolS →r StateF BoolS BoolS)
    (context_value input state : bool)
  : context[ArrowFreydRoundTrip (HC := SetCat_HasCartesian) (StateArrow BoolS); BoolS; f]
      (context_value,input) state
    = ((context_value, fst (f input state)), snd (f input state))
  := eq_refl.
