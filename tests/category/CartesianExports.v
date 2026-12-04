From Cats Require Import
  Cat.CCC.Core
  Cat.Computational.Arrow.Applicative
  Cat.Computational.Arrow.Freyd
  Cat.Exponential.Core
  Instance.Set.Cartesian
  Instance.Set.Core.

(** Packing and extraction keep both choices, including when competing
    components on the very same category are available. *)

Section Components.
Context {C : Cat} (T : HasTerminal C) (P : HasProduct C)
  `{otherT : !HasTerminal C} `{otherP : !HasProduct C}.

Let HC := MakeHasCartesian C T P.

Example selected_terminal
  : HasCartesian_hasTerminal HC = T
  := eq_refl.
Example selected_product
  : HasCartesian_hasProduct HC = P
  := eq_refl.

Fail Check (eq_refl : HasCartesian_hasProduct HC = otherP).

Context {K : Cat} (A : @Arrow C K (@CartHasMonoidal C T P)).
Let F := ArrowFreyd (HC := HC) A.
Example freyd_selected_product
  : @hasValueProduct C K F (hasFreyd F) = P
  := eq_refl.

End Components.

Definition packed_cartesian (C : CartCat)
  : HasCartesian C
  := _.

Example packed_product (C : CartCat)
  : HasCartesian_hasProduct (packed_cartesian C) = hasProduct C
  := eq_refl.

(** Importing the setoid model does not implicitly choose the whole pack. *)

Fail Definition unchosen_set_cartesian : HasCartesian SetCat
  := ltac:(typeclasses eauto).

Section TerminalLevels.
Universes o h e l t.
Constraint l < t.
Context (C : Cat@{o h e l l}) (T : HasTerminal@{o h e l t} C) (P : HasProduct C).

Example large_terminal_witness
  : HasCartesian_hasTerminal (packed_cartesian (MakeCartCat C T P)) = T
  := eq_refl.

End TerminalLevels.

(** The closed export keeps exponentials on the original selected product. *)

Definition packed_closed (C : CCC) : HasCC C := _.

Example packed_exponentials (C : CCC)
  : HasCC_hasExponential (packed_closed C) = hasExponential C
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
Context {C : Cat} `{HC : !HasCartesian C} (M : @StrongMonad C CartHasMonoidal).

Check (@kleisli_arrow_fanout C HC M).

End KleisliComparison.
