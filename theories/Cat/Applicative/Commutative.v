From Cats Require Export
  Cat.Applicative.Core.

Local Open Scope monoidal_scope.

(** * Commutative Applicatives

    Exchanging the inputs before pairing has the same effect as exchanging
    the results afterwards. This square uses only the chosen products. *)

(** * 交换 Applicative

    配对前交换输入与配对后交换结果具有相同的效应。此方块只使用选定的积。 *)

Minks.Mixin IsCommApplicative {C : Cat}
    `{HT : !HasTerminal C} `{HP : !HasProduct C} (A : Applicative C)
  :=
  { applicative_pair_comm (X Y : C)
    : fmap A σₚ[X; Y] ∘ φ₂[A; X; Y]
      ≈ φ₂[A; Y; X] ∘ σₚ[A X; A Y]
  }.

Arguments applicative_pair_comm {_ _ _ _ _} _ _.
