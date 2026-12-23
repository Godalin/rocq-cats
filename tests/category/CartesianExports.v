From Cats Require Import
  Cat.CCC.Core
  Cat.Computational.Arrow.Applicative
  Cat.Computational.Freyd
  Cat.Computational.Arrow.Static
  Cat.Exponential.Core.
From Cats.Set.Category Require Import
  Cartesian
  Core
  Product.

Local Open Scope monoidal_scope.

(** Packing and extraction keep both choices, including when competing
    components on the very same category are available. *)

Section Components.
Context {C : Cat} (T : HasTerminal C) (P : HasProduct C)
  `{otherT : !HasTerminal C} `{otherP : !HasProduct C}.

Let HC := MakeHasCart C T P.

Example selected_terminal
  : HasCart_hasTerminal HC = T
  := eq_refl.
Example selected_product
  : HasCart_hasProduct HC = P
  := eq_refl.

Fail Check (eq_refl : HasCart_hasProduct HC = otherP).

Context {K : Cat} (A : @Arrow C K (@CartCat_HasMonoidal C HC)).
Let F : FreydCat C K (HC := HC) := A.
Example freyd_selected_product (X Y : C)
  : tensor (C := FreydPremonoidal F) X Y = @Prod C P X Y
  := eq_refl.
Example freyd_selected_terminal
  : (𝐈 : FreydPremonoidal F) = @Term C T
  := eq_refl.

End Components.

(** With just the relative cartesian interface, the inferred monoidal
    structure must use its selected terminal object and product. *)

Section RelativeMonoidal.
Context {C : Cat} `{HC : !HasCart C}.

Example cart_eta
  : MakeHasCart C (HasCart_hasTerminal HC) (HasCart_hasProduct HC) = HC
  := eq_refl.

Definition inferred_monoidal : HasMonoidal C := _.
Example relative_tensor_selection
  : inferred_monoidal =
    @CartCat_HasMonoidal C (MakeHasCart C (HasCart_hasTerminal HC) (HasCart_hasProduct HC))
  := eq_refl.
End RelativeMonoidal.

Definition packed_cartesian (C : CartCat)
  : HasCart C
  := _.

Example packed_product (C : CartCat)
  : HasCart_hasProduct (packed_cartesian C) = CartCat_hasProduct C
  := eq_refl.

(** SetCat assembles from the existing terminal and product instances.
    Assembly alone cannot choose components on an arbitrary category. *)

Definition set_cartesian : HasCart SetCat := _.

Example set_cartesian_product
  : HasCart_hasProduct set_cartesian = SetCat_HasProduct
  := eq_refl.

Timeout 3 Fail Definition unchosen_cartesian (C : Cat) : HasCart C
  := ltac:(typeclasses eauto).

Section TerminalLevels.
Universes o h e l t.
Constraint l < t.
Context (C : Cat@{o h e l l}) (T : HasTerminal@{o h e l t} C) (P : HasProduct C).

Example large_terminal_witness
  : HasCart_hasTerminal (packed_cartesian (MakeCartCat C T P)) = T
  := eq_refl.

End TerminalLevels.

(** The closed export keeps exponentials on the original selected product. *)

Definition packed_closed (C : CCC) : HasCC C := _.

Example packed_exponentials (C : CCC)
  : HasCC_hasExponential (packed_closed C) = CCC_hasExponential C
  := eq_refl.

(** A relative closed interface cannot use exponentials chosen for other products. *)

Section ClosedSelection.
Context {C : Cat} `{CC : !HasCC C}.
Context (other : HasProduct C) (E : HasExponential other).

Fail Definition mismatched_product :=
  MakeHasCC C (HasCC_hasTerminal CC) (HasCC_hasProduct CC) E.

End ClosedSelection.

(** The Kleisli comparison takes the same packed choices as the Arrow laws. *)

Section KleisliComparison.
Context {C : Cat} `{HC : !HasCart C} (M : @StrongMonad C CartCat_HasMonoidal).

Check (@kleisli_arrow_fanout C HC M).

End KleisliComparison.

(** Assemble with separate components, including the product on which the
    exponentials depend. *)

Section ClosedAssembly.
Context {C : Cat} `{T : !HasTerminal C} `{P : !HasProduct C}
  `{E : !HasExponential P}.

Example assemble_closed : HasCC C := _.
Example assembled_closed_choices
  : assemble_closed = MakeHasCC C T P E
  := eq_refl.

Context (A : Applicative C).
Example static_from_components : Arrow C (StaticCat (C := C) A)
  := StaticArrow (C := C) A.
End ClosedAssembly.

Section ExtendCartesian.
Context {C : Cat} `{HC : !HasCart C}.

Timeout 3 Fail Definition missing_exponentials : HasCC C := _.

Context `{E : !HasExponential (HasCart_hasProduct HC)}.

Example extend_cartesian : HasCC C := _.
Example extended_product
  : HasCC_hasProduct extend_cartesian = HasCart_hasProduct HC
  := eq_refl.
Example extended_exponential
  : HasCC_hasExponential extend_cartesian = E
  := eq_refl.
End ExtendCartesian.
