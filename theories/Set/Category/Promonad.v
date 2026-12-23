From Cats Require Export
  Cat.Profunctor.Promonad.Arrow.
From Cats Require Import
  Algebra.Monoid.Core
  Cat.Core
  Cat.Diagram.Core.
From Cats.Set.Category Require Import
  Core
  Product.

Local Open Scope algebra_scope.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Constant Promonads from Setoid Monoids

    A monoid supplies the computations between every pair of value
    objects. Pure lifting forgets its input arrow and returns the selected
    unit; sequencing is the same selected multiplication. This model needs
    no coends or size comparison with the base category. *)

(** * 由广集幺半群得到常值 Promonad

    幺半群提供每对值对象之间的计算。纯提升忘却输入箭头并返回选定单位，顺序
    运算就是同一选定乘法。此模型不需要 coend 或与基范畴的大小比较。 *)

(** Package the original multiplication as a respectful map of pairs. *)

(** 将原乘法打包为值对上的保相等映射。 *)

Local Program Definition const_promonad_seq_resp (M : Monoid)
  : (M ×S M) →r M
  := MakeFunS_resp {|resp_func xy := fst xy ⋅ snd xy|}.
Next Obligation.
  intros [x y] [x' y'] [Ex Ey]. exact (bop_proper x x' Ex y y' Ey).
Qed.

(** The complete presentation stores the original monoid operations once.
    Neither a monoidal structure on the base nor a strength is needed. *)

(** 完整呈现只存储一次原幺半群运算，此处不需要基范畴上的幺半结构或强度。 *)

Program Definition ConstPromonadOps (C : Cat) (M : Monoid)
  : PromonadOps C
  := MakePromonadOps (ConstF ((C^op) ×C C) (C := SetCat) M)
      {|promonad_pure X Y f := @bop_unit _ _ (Monoid_hasUnit M)
      ; promonad_seq_resp X Y Z := const_promonad_seq_resp M
      ; isPromonadOps :=
          {|promonad_unit_l X Y Z f y := _
          ; promonad_unit_r X Y Z x g := _
          ; promonad_assoc W X Y Z x y z := _
          |}
      |}.
Next Obligation. apply unit_l. Qed.
Next Obligation. apply unit_r. Qed.
Next Obligation. apply assoc. Qed.

(** ** Context and Computational Arrow

    Fix a monoidal structure on the base. Identity action on the same
    computation value gives a coherent strength. Its compatibility with
    the stored monoid operations is immediate; the general reconstruction
    supplies every computational Arrow law. All choices remain explicit. *)

(** ** 上下文与计算 Arrow

    固定基范畴上的幺半结构。同一计算值上的恒等作用给出相干强度，与存储幺半群
    运算的相容性直接成立；一般重建提供全部计算 Arrow 定律。全部选择保持显式。 *)

Section Context.
Context {C : Cat} (MC : HasMonoidal C) (M : Monoid).

(** Context changes the value objects but keeps the computation value. *)

(** 上下文改变值对象，但保留计算值。 *)

Program Definition ConstPromonadStrength
  : HasProfStrength (MC := MC) (ConstPromonadOps C M)
  :=
  {|prof_strengthN Z := MakeNat {|nt XY := id_resp|} {|nat_naturality := _|}
  |}.
Next Obligation. intros x. reflexivity. Qed.
Next Obligation. intros x. reflexivity. Qed.
Next Obligation. intros x. reflexivity. Qed.
Next Obligation. intros x. reflexivity. Qed.

(** The chosen identity strength preserves those same stored operations. *)

(** 选定恒等强度保持同一存储运算。 *)

Program Definition ConstPromonadIsStrength
  : IsPromonadStrength MC
    (PromonadOps_hasPromonadOps (ConstPromonadOps C M))
      ConstPromonadStrength
  :=
  {|promonad_strength_pure X Y Z f := _
  ; promonad_strength_seq X Y W Z x y := _
  |}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Reconstruct the Arrow on the actual monoid-valued computation category. *)

(** 在实际幺半群值计算范畴上重建 Arrow。 *)

Definition ConstPromonadArrow
  : @Arrow C (PromonadCompCat (ConstPromonadOps C M)
      (PromonadOps_hasPromonadOps (ConstPromonadOps C M))) MC
  := ArrowOfPromonadOps MC (ConstPromonadOps C M)
      (PromonadOps_hasPromonadOps (ConstPromonadOps C M))
      ConstPromonadStrength ConstPromonadIsStrength.

End Context.
