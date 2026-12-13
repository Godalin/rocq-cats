From Cats Require Export Algebra.Monoid.Commutative Algebra.Group.Core.
From Cats Require Import Algebra.Monoid.Category Cat.Core Cat.Product.Core Cat.Functor.Core.

Local Open Scope algebra_scope.

(** * Shears on a Product of Commutative Coefficients

    Reuse the endomorphism monoid of the existing product category. Forward
    shear needs only a commutative monoid; reversing it uses the given group
    inverse. No product universal property or inverse operation is rebuilt. *)

(** * 交换系数积上的剪切

    复用已有积范畴的自态射幺半群。正向剪切只需交换幺半群；反向使用给定群逆。
    不重建积泛性质或逆运算。 *)

(** ** Forward Shear at the Monoid Layer

    Commutativity supplies the interchange law required by multiplication. *)

(** ** 幺半群层的正向剪切

    交换性提供乘法所需的交错律。 *)

Section Forward.
Context (M : Monoid) (HC : IsCommMagma M).
Local Existing Instance HC.
Let P := EndMonoid (B(M) ×C B(M)) (tt, tt).

(** Multiply the first coordinate by the second, retaining the second. *)

(** 将第一坐标乘以第二坐标，并保留第二坐标。 *)

Program Definition CommMonoidShearF : Fct B(P) B(P)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := (fst f ⋅ snd f, snd f)
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros [a b] [c d] [E F]. split; cbn.
  - apply mul_proper; assumption.
  - exact F.
Qed.
Next Obligation. split; [apply mul_unit_l | reflexivity]. Qed.
Next Obligation.
  split; [| reflexivity].
  exact (@mul_interchange (MonoidToSemigroup M) HC (fst f) (fst g) (snd f) (snd g)).
Qed.

End Forward.

(** ** Reversing Shear with the Given Group Inverse

    Both pointwise inverse laws use the same selected inverse of [G]. *)

(** ** 使用给定群逆反向剪切

    两个逐点逆律使用 [G] 的同一选定逆。 *)

Section Reverse.
Context (G : Group) (HC : IsCommMagma G).
Local Existing Instance HC.
Let P := EndMonoid (B(G) ×C B(G)) (tt, tt).

(** Remove the second coordinate using its stored inverse. *)

(** 用第二坐标的所存逆消去它。 *)

Program Definition CommGroupShearInvF : Fct B(P) B(P)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := (fst f ⋅ (snd f)⁻¹, snd f)
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros [a b] [c d] [E F]. split; cbn.
  - apply mul_proper; [exact E | exact (@inv_proper (GroupToMonoid G) _ (@isInverse _ _ _ (hasInverse G)) b d F)].
  - exact F.
Qed.
Next Obligation.
  split; [| reflexivity]. change (1 ⋅ (1 : G)⁻¹ ≈S 1).
  rewrite inv_unit, mul_unit_l. reflexivity.
Qed.
Next Obligation.
  split; [| reflexivity].
  change ((fst f ⋅ fst g) ⋅ (snd f ⋅ snd g)⁻¹ ≈S
    (fst f ⋅ (snd f)⁻¹) ⋅ (fst g ⋅ (snd g)⁻¹)).
  rewrite inv_mul, (mul_comm (snd g)⁻¹ (snd f)⁻¹).
  exact (@mul_interchange (MonoidToSemigroup (GroupToMonoid G)) HC
    (fst f) (fst g) (snd f)⁻¹ (snd g)⁻¹).
Qed.

(** The selected reverse cancels the forward shear pointwise. *)

(** 所选反向逐点消去正向剪切。 *)

Lemma comm_group_shear_l (x : P)
  : @fmap _ _ CommGroupShearInvF tt tt
      (@fmap _ _ (CommMonoidShearF (GroupToMonoid G) HC) tt tt x) ≈S x.
Proof.
  destruct x as [a b]. split; [| reflexivity].
  change ((a ⋅ b) ⋅ b⁻¹ ≈S a).
  rewrite mul_assoc, mul_inv_r, mul_unit_r. reflexivity.
Qed.

(** Forward shear cancels the same selected reverse pointwise. *)

(** 正向剪切逐点消去同一所选反向。 *)

Lemma comm_group_shear_r (x : P)
  : @fmap _ _ (CommMonoidShearF (GroupToMonoid G) HC) tt tt
      (@fmap _ _ CommGroupShearInvF tt tt x) ≈S x.
Proof.
  destruct x as [a b]. split; [| reflexivity].
  change ((a ⋅ b⁻¹) ⋅ b ≈S a).
  rewrite mul_assoc, mul_inv_l, mul_unit_r. reflexivity.
Qed.

End Reverse.
