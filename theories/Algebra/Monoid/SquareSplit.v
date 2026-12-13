From Cats Require Export Algebra.Monoid.Category.
From Cats Require Import Cat.Core Cat.Product.Core Cat.Functor.Core.
Local Open Scope algebra_scope.

(** * A Split Coordinate of the Monoid Square

    Use the existing product category and the selected monoid unit. No
    commutativity, inverses or additional product choice is required. *)

(** * 幺半群平方的分裂坐标

    使用已有积范畴及所选幺半群单位；无需交换性、逆或额外积选择。 *)

Section Square.
Context (M : Monoid).
Let P := EndMonoid (B(M) ×C B(M)) (tt,tt).

(** Project the original first coefficient. *)

(** 投影原第一系数。 *)

Program Definition MonoidSquareFstF : Fct B(P) B(M)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := fst f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [a b] [c d] [H K]. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Include a coefficient with the same selected unit in the second coordinate. *)

(** 在第二坐标使用同一所选单位来包含系数。 *)

Program Definition MonoidSquareInlF : Fct B(M) B(P)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := (f, (1 : M))
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros a b H. split; [exact H | reflexivity]. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; [reflexivity |]. symmetry. apply mul_unit_l. Qed.

(** The projection retracts the inclusion on the original coefficient data. *)

(** 投影在原系数数据上收缩包含。 *)

Lemma monoid_square_split (x : M)
  : @fmap _ _ MonoidSquareFstF tt tt (@fmap _ _ MonoidSquareInlF tt tt x) ≈S x.
Proof. reflexivity. Qed.

End Square.
