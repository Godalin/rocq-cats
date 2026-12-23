From Cats.Set Require Export Core.

(** Natural numbers with native equality as the specified setoid equality. *)

(** 以原生相等作为指定相等的自然数广集。 *)

Program Definition NatS@{u r}
  : SetC@{u r}
  := MakeSetC nat
    {|set_equiv := @eq nat
    ; set_equivalence := ltac:(split; red; intros; congruence)
    |}.
