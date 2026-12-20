From Cats Require Export
  Algebra.Magma.Core.

(** * Commutative Magmas

    Commutativity compares the two orders of multiplication in
    the chosen setoid equality. It needs only a magma. *)

(** * 交换原群

    交换律用选定的广集相等比较两种乘法次序，只需原群结构。 *)

Minks.Mixin IsCommMagma (S : SetC)
  extends HasMagma S
  :=
  { mul_comm (x y : S)
    : mul x y ≈S mul y x
  }.

Arguments mul_comm {_ _ _} _ _.

Minks.Struct CommMagma
  extends Magma
  with  isCommMagma : IsCommMagma
  exports HasCommMagma [baseSet].

(** In [additive_scope], [+] reads the operation of a commutative
    magma. On a bare setoid, the operation and its commutativity
    witness suffice to reconstruct the bundle. *)

(** 在 [additive_scope] 中，[+] 读取交换原群的运算。
    在裸广集上，给出运算和交换律见证即可重建交换原群。 *)

Declare Scope additive_scope.
Delimit Scope additive_scope with add.

Infix "+"
  := (@mul _ (CommMagma_hasMagma _))
  (at level 50, left associativity)
  : additive_scope.
