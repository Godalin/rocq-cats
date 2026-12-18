From Cats Require Export
  Algebra.Monoid.Category
  Algebra.Monoid.Commutative.
From Cats Require Import
  Algebra.Monoid.Action
  Cat.Core
  Cat.Functor.Core
  Cat.Product.Core.

#[local]
Open Scope algebra_scope.

(** * The Square of a Monoid

    Take the endomorphism monoid at the sole object of the product
    category. Projecting onto the first coordinate splits the inclusion
    that fills the second coordinate with the chosen unit. *)

(** * 幺半群的平方

    取积范畴唯一对象的自态射幺半群。在第二坐标填入所选单位元得到嵌入，
    再投影到第一坐标就恢复原元素。 *)

Section MonoidSquare.
Context (M : Monoid).
Let P := EndMonoid (B(M) ×C B(M)) (tt, tt).

(** ** Projection and Inclusion *)

(** ** 投影与嵌入 *)

#[program]
Definition MonoidSquareFstF
  : Fct B(P) B(M)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := fst f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros [a b] [c d] [H K]. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

#[program]
Definition MonoidSquareInlF
  : Fct B(M) B(P)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := (f, (1 : M))
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros a b H. split; [exact H | reflexivity]. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation.
  split; [reflexivity |]. symmetry. apply mul_unit_l.
Qed.

Lemma monoid_square_split (x : M)
  : act MonoidSquareFstF (act MonoidSquareInlF x) ≈S x.
Proof. reflexivity. Qed.

(** ** Multiplying the Coordinates

    Commutativity supplies the interchange law that makes
    multiplication preserve composition. *)

(** ** 两坐标相乘

    交换律给出中间因子交换律，从而乘法保持复合。 *)

Context `{HC : !IsCommMagma M}.

#[program]
Definition MonoidSquareMulF
  : Fct B(P) B(M)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := fst f ⋅ snd f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros [a b] [c d] [H K]. apply mul_proper; assumption.
Qed.
Next Obligation. apply mul_unit_l. Qed.
Next Obligation.
  destruct f as [a b], g as [c d].
  change ((a ⋅ c) ⋅ (b ⋅ d) ≈S (a ⋅ b) ⋅ (c ⋅ d)).
  apply mul_interchange.
Qed.

End MonoidSquare.
