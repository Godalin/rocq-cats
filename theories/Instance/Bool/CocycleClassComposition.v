From Cats Require Export
  Instance.Bool.CocycleCoefficientClasses
  Instance.Set.Simplicial.Cocycle.MapComposition.
From Cats Require Import
  Algebra.Monoid.Core.

Local Open Scope algebra_scope.

(** * Composition on Boolean Coefficient Classes

    Compose the actual representatives and retain the composite inducing
    functor. General homotopy composition proves closure and respectfulness;
    its endomorphism monoid supplies associativity and units. *)

(** * Boolean 系数类上的复合

    复合实际代表，并保留复合的诱导函子。一般同伦复合证明封闭性与保相等性；
    其自映射幺半群提供结合律与单位律。 *)

(** Multiplication keeps both raw composite maps and their inducing functors. *)

(** 乘法保留原生复合映射及其诱导函子。 *)

Program Definition bool_coefficient_class_HasMagma
  : HasMagma BoolCoefficientMapClassS
  :=
  {|mul g f := (g.1 ∘Nv f.1; (g.2.1 ∘F f.2.1; _))
  |}.
Next Obligation.
  transitivity (CocycleCoefficientN g.2.1 ∘Nv CocycleCoefficientN f.2.1).
  - apply cocycle_homotopy_map_eq. apply cocycle_coefficient_comp.
  - exact (cocycle_homotopy_comp_proper (M := BoolS_Monoid)
      _ _ g.2.2 _ _ f.2.2).
Qed.
Next Obligation.
  intros g g' Eg f f' Ef.
  exact (cocycle_homotopy_comp_proper (M := BoolS_Monoid) _ _ Eg _ _ Ef).
Qed.

(** The selected multiplication inherits the general associative law. *)

(** 选定乘法继承一般结合律。 *)

Program Definition bool_coefficient_class_IsSemigroup
  : @IsSemigroup BoolCoefficientMapClassS bool_coefficient_class_HasMagma
  := {|mul_assoc f g h := _|}.
Next Obligation.
  exact (@mul_assoc _ _
    (Semigroup_isSemigroup (CocycleHomotopyMonoid BoolS_Monoid))
    f.1 g.1 h.1).
Qed.

(** The true class contains the actual identity and is the selected unit. *)

(** true 类包含实际恒等映射，并为选定单位元。 *)

Program Definition bool_coefficient_class_HasUnit
  : @HasUnit BoolCoefficientMapClassS bool_coefficient_class_HasMagma
  :=
  {|mul_unit := bool_coefficient_class_resp true
  ; isUnit := {|mul_unit_l := _; mul_unit_r := _|}
  |}.
Next Obligation.
  exact (@mul_unit_l _ _ _
    (@isUnit _ _
      (Monoid_hasUnit (CocycleHomotopyMonoid BoolS_Monoid))) x.1).
Qed.
Next Obligation.
  exact (@mul_unit_r _ _ _
    (@isUnit _ _
      (Monoid_hasUnit (CocycleHomotopyMonoid BoolS_Monoid))) x.1).
Qed.

(** Package the same subset carrier and selected composition components. *)

(** 包装同一个子集载体及选定复合组件。 *)

Definition BoolCoefficientMapClassS_Monoid : Monoid
  := MonoidOfSemigroup
      (SemigroupOfMagma (MakeMagma BoolCoefficientMapClassS
        bool_coefficient_class_HasMagma) bool_coefficient_class_IsSemigroup)
      bool_coefficient_class_HasUnit.

(** ** Conjunction Classification

    Work with the explicitly selected monoid. Sphere evaluation reflects
    equality by the existing beta/eta classification, so it also detects
    the multiplication and its further algebraic laws. *)

(** ** 合取分类

    使用显式选定的幺半群。已有 beta/eta 分类使球面求值反映相等，因此也检测
    乘法及其进一步的代数定律。 *)

Section ConjunctionClassification.
Local Existing Instance bool_coefficient_class_HasMagma.
Local Existing Instance bool_coefficient_class_IsSemigroup.
Local Existing Instance bool_coefficient_class_HasUnit.

(** Equal invariants imply the specified class equality. *)

(** 相等不变量蕴含指定的类相等。 *)

Lemma bool_coefficient_class_value_reflects (x y : BoolCoefficientMapClassS)
    (E : bool_coefficient_class_value_resp x = bool_coefficient_class_value_resp y)
  : x ≈S y.
Proof.
  transitivity (bool_coefficient_class_resp (bool_coefficient_class_value_resp x)).
  - symmetry. apply bool_coefficient_class_η.
  - transitivity (bool_coefficient_class_resp (bool_coefficient_class_value_resp y)).
    + exact (func_proper bool_coefficient_class_resp _ _ E).
    + apply bool_coefficient_class_η.
Qed.

(** Evaluation sends actual composition to Boolean conjunction. *)

(** 求值将实际复合送到 Boolean 合取。 *)

Lemma bool_coefficient_class_mul_value (g f : BoolCoefficientMapClassS_Monoid)
  : bool_coefficient_class_value_resp (g ⋅ f) =
      andb (bool_coefficient_class_value_resp g) (bool_coefficient_class_value_resp f).
Proof.
  transitivity (bool_coefficient_class_value_resp
    (@mul BoolCoefficientMapClassS bool_coefficient_class_HasMagma
      (bool_coefficient_class_resp (bool_coefficient_class_value_resp g))
      (bool_coefficient_class_resp (bool_coefficient_class_value_resp f)))).
  - apply (func_proper bool_coefficient_class_value_resp).
    apply (@mul_proper _ bool_coefficient_class_HasMagma);
      symmetry; apply bool_coefficient_class_η.
  - destruct (bool_coefficient_class_value_resp g),
      (bool_coefficient_class_value_resp f); reflexivity.
Qed.

(** The selected identity class has the conjunction unit value. *)

(** 选定恒等类具有合取单位值。 *)

Lemma bool_coefficient_class_unit_value
  : bool_coefficient_class_value_resp (1 : BoolCoefficientMapClassS_Monoid) = true.
Proof. reflexivity. Qed.

(** Composition is commutative on these classes; general model self-map
    monoids need not be commutative. *)

(** 复合在这些类上交换；一般模型的自映射幺半群未必交换。 *)

Lemma bool_coefficient_class_mul_comm (x y : BoolCoefficientMapClassS_Monoid)
  : x ⋅ y ≈S y ⋅ x.
Proof.
  apply bool_coefficient_class_value_reflects.
  rewrite !bool_coefficient_class_mul_value.
  destruct (bool_coefficient_class_value_resp x),
    (bool_coefficient_class_value_resp y); reflexivity.
Qed.

(** Every coefficient class is idempotent under composition. *)

(** 每个系数类在复合下均幂等。 *)

Lemma bool_coefficient_class_mul_idem (x : BoolCoefficientMapClassS_Monoid)
  : x ⋅ x ≈S x.
Proof.
  apply bool_coefficient_class_value_reflects.
  rewrite bool_coefficient_class_mul_value.
  destruct (bool_coefficient_class_value_resp x); reflexivity.
Qed.

(** Collapse is a left absorbing element. *)

(** 塌缩是左吸收元。 *)

Lemma bool_coefficient_class_zero_l (x : BoolCoefficientMapClassS_Monoid)
  : (bool_coefficient_class_resp false : BoolCoefficientMapClassS_Monoid) ⋅ x ≈S bool_coefficient_class_resp false.
Proof.
  apply bool_coefficient_class_value_reflects.
  rewrite bool_coefficient_class_mul_value. reflexivity.
Qed.

(** Collapse is also right absorbing. *)

(** 塌缩也是右吸收元。 *)

Lemma bool_coefficient_class_zero_r (x : BoolCoefficientMapClassS_Monoid)
  : x ⋅ (bool_coefficient_class_resp false : BoolCoefficientMapClassS_Monoid) ≈S bool_coefficient_class_resp false.
Proof.
  rewrite bool_coefficient_class_mul_comm. apply bool_coefficient_class_zero_l.
Qed.

End ConjunctionClassification.

(** Enable commutativity explicitly on the same selected multiplication. *)

(** 在同一选定乘法上显式启用交换性。 *)

Program Definition BoolCoefficientMapClassS_IsCommMagma
  : @IsCommMagma BoolCoefficientMapClassS bool_coefficient_class_HasMagma
  := {|mul_comm x y := bool_coefficient_class_mul_comm x y|}.
