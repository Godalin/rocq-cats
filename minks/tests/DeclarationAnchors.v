From Minks Require Import all.

Set Universe Polymorphism.

(** Written field identifiers have their own locations; generated projections
    use the name of the packed structure. *)

Minks.Mixin HasMarker
  :=
  { marker : nat }.

Minks.Mixin HasFlag
  :=
  { flag : bool }.

Record NativeInput
  :=
  { run_input : nat -> nat }.

Minks.Struct MarkedInput
  over input : NativeInput
  with  inputMarker as selected_marker : HasMarker.

Minks.Struct FlaggedInput
  extends MarkedInput
  with  inputFlag : HasFlag.

Definition read_marker (x : FlaggedInput) : nat
  := @marker (FlaggedInput_inputMarker x).

Example inherited_choice (x : FlaggedInput)
  : selected_marker (FlaggedInputToMarkedInput x)
    = FlaggedInput_inputMarker x
  := eq_refl.

Example native_view (x : NativeInput) (m : HasMarker)
  : MarkedInputToNativeInput (MakeMarkedInput x m) = x
  := eq_refl.
