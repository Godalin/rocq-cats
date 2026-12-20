From Cats.Set Require Export
  Core.

(** * Equality Induced by a Map *)

(** * 映射诱导的相等 *)

(** Compare elements of [A] by their images in [B]. *)

(** 用 [A] 中元素在 [B] 中的像来比较它们。 *)

#[program]
Definition InducedS (B : SetC) (A : Type) (p : A → B)
  : SetC
  := MakeSetC A {|set_equiv x y := p x ≈S p y|}.
Next Obligation.
  split.
  - intro x. reflexivity.
  - intros x y E. symmetry. exact E.
  - intros x y z E H. transitivity (p y); assumption.
Defined.
