From Cats Require Export Algebra.Monoid.Commutative Algebra.Monoid.Category.
From Cats Require Import Cat.Core Cat.Product.Core Cat.Functor.Core.
Local Open Scope algebra_scope.

(** * Multiplication from a Commutative Monoid Square

    Use the original product category and its endomorphism monoid. The
    given commutativity witness makes the original multiplication functorial;
    no new structure, default or product choice is introduced. *)

(** * 交换幺半群平方上的乘法

    使用原积范畴及其自态射幺半群。给定交换性见证使原乘法成为函子；
    不引入新结构、默认或积选择。 *)

(** ** A Fixed Monoid and its Given Commutativity

    Keep the same selected multiplication and unit. The interchange law
    supplies composition preservation, with independent native sizes. *)

(** ** 固定幺半群及其给定交换性

    保留同一所选乘法及单位。中间因子交换律提供复合保持性，原生大小独立。 *)

Section Square.
Context (M : Monoid) `{HC : !IsCommMagma M}.
Let P := EndMonoid (B(M) ×C B(M)) (tt,tt).

(** Multiply the original two coordinates. Arrow data remain transparent,
    while all functor laws reuse the given monoid's existing laws. *)

(** 相乘原两个坐标。箭头数据保持透明，全部函子律复用给定幺半群的已有规律。 *)

Program Definition MonoidSquareMulF : Fct B(P) B(M)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := fst f ⋅ snd f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [a b] [c d] [H K]. apply mul_proper; assumption. Qed.
Next Obligation. apply mul_unit_l. Qed.
Next Obligation.
  destruct f as [a b], g as [c d].
  change ((a ⋅ c) ⋅ (b ⋅ d) ≈S (a ⋅ b) ⋅ (c ⋅ d)).
  exact (@mul_interchange M HC a c b d).
Qed.

End Square.
