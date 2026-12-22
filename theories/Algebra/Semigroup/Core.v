From Cats Require Export
  Algebra.Magma.Commutative.

#[local]
Open Scope algebra_scope.

(** * Semigroups on Sets

    A semigroup adds associativity to one selected magma. Its operation
    and equality are inherited unchanged; no unit is required. *)

(** * 广集上的半群

    半群为一个选定原群增加结合律，原样继承其运算与相等，
    不要求单位元。 *)

(** Associativity refers to the selected multiplication and setoid. *)

(** 结合律依赖选定的乘法及广集。 *)

Minks.Mixin IsSemigroup (S : SetC)
  extends HasMagma S
  :=
  { assoc (x y z : S)
    : bop (bop x y) z ≈S bop x (bop y z)
  }.

(** Pack one setoid, its multiplication and its
    associativity witness. *)

(** 将一份广集、乘法及结合律见证平铺打包。 *)

Minks.Struct Semigroup@{u p l}
  extends Magma@{u p l}
  with  isSemigroup : IsSemigroup.

(** ** Associative Multiplication

    Fix a setoid with its selected semigroup structure; derive
    equations for repeated multiplication from
    its associative operation. *)

(** ** 结合乘法

    固定广集及其选定半群结构，从结合运算导出重复乘法的方程。 *)

Section Multiplication.
Context {S : Semigroup}.

(** Left multiplication sends a product to composition of respectful
    maps. This is the unit-free part of the left regular action. *)

(** 左乘将乘积送到保相等映射的复合，
    这是左正则作用中不依赖单位元的部分。 *)

Lemma bop_l_comp (x y : S)
  : ((x ⋅ y) ⋅−) ≈f ((x ⋅−) ∘r (y ⋅−)).
Proof. intro z. cbn. apply assoc. Qed.

(** Right multiplication reverses the order in
    the corresponding composition law. *)

(** 右乘在相应复合律中反转次序。 *)

Lemma bop_r_comp (x y : S)
  : (−⋅ (x ⋅ y)) ≈f ((−⋅ y) ∘r (−⋅ x)).
Proof. intro z. cbn. symmetry. apply assoc. Qed.

(** Left and right multiplication commute as maps, without requiring a
    commutative multiplication operation. *)

(** 左乘与右乘作为映射交换，无须乘法运算本身满足交换律。 *)

Lemma bop_lr_comm (x y : S)
  : ((x ⋅−) ∘r (−⋅ y)) ≈f ((−⋅ y) ∘r (x ⋅−)).
Proof. intro z. cbn. symmetry. apply assoc. Qed.

End Multiplication.

(** ** Exchanging the Middle Factors

    Fix the selected semigroup [M] and a commutativity witness.
    Associativity changes the brackets;
    commutativity exchanges only the middle pair. *)

(** ** 交换中间两个因子

    固定选定半群 [M] 及其交换性见证。结合律改变括号，交换律只交换中间
    的一对因子。 *)

Lemma comm_l {S : SetC} `{hasMagma : !HasMagma S}
    `{!IsSemigroup S} `{!IsCommMagma S} (x y z : S)
  : bop x (bop y z) ≈S bop y (bop x z).
Proof.
  rewrite <- assoc, (comm x y), assoc. reflexivity.
Qed.

(** In a commutative semigroup this also exchanges the two inner
    factors of a product of pairs. *)

(** 在交换半群中，还可交换两对元素乘积的中间两个因子。 *)

Section Interchange.
Context {M : Semigroup} `{HC : !IsCommMagma M}.

(** Multiplying two pairs can be regrouped by
    their first and second entries. *)

(** 两对元素的乘积可以按各自的第一、第二分量重新分组。 *)

Lemma interchange (a b c d : M)
  : (a ⋅ b) ⋅ (c ⋅ d) ≈S (a ⋅ c) ⋅ (b ⋅ d).
Proof.
  rewrite assoc, (comm_l b c d), <- (assoc a c (b ⋅ d)).
  reflexivity.
Defined.

End Interchange.
