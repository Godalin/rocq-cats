From Cats.Set Require Import Core.

(** * The Empty Setoid *)

(** * 空广集 *)

(** The empty carrier as a setoid. *)

(** 空载体所组成的广集。 *)

Program Definition EmptyS@{u r}
  : SetC@{u r}
  := MakeSetC Empty_set
    {|set_equiv _ _ := unit
    |}.
Next Obligation. split; repeat intro; exact tt. Qed.
