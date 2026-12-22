From Cats Require Export
  Algebra.Ring.Division.
From Cats Require Import
  Algebra.Group.Morphism.

Declare Scope linear_scope.
Delimit Scope linear_scope with lin.
#[local]
Open Scope ring_scope.
#[local]
Open Scope additive_scope.
#[local]
Open Scope linear_scope.

(** * Left Modules and Vector Spaces

    Fix the ring of scalars. Its addition and the addition of
    vectors may live on different setoids at unrelated sizes.
    In [a • x], read the whole scalar expression in ring notation
    and the whole vector expression in additive notation. *)

(** * 左模与向量空间

    固定标量环。标量加法和向量加法可以定义在大小互不相关的两个广集上。
    [a • x] 的整个标量表达式使用环记号，整个向量表达式使用加法记号。 *)

Reserved Infix "•"
  (at level 40, left associativity).

Minks.Mixin HasScalarAction
    (R : Ring) (V : AbGroup)
  :=
  { scale : R → V → V
    where "a • x"
      := (scale a%ring x%add)
      : linear_scope
  ; scale_proper
    :: Proper ([≈S] ==> [≈S] ==> [≈S]) scale
  ; scale_one (x : V) : 1 • x ≈S x
  ; scale_mul (a b : R) (x : V)
    : (a ⋅ b) • x ≈S a • (b • x)
  ; scale_add (a b : R) (x : V)
    : (a + b) • x ≈S a • x + b • x
  ; scale_sum (a : R) (x y : V)
    : a • (x + y) ≈S a • x + a • y
  }.

Arguments scale {_ _ _} _%_ring _%_add.
Arguments scale_one {_ _ _} _.
Arguments scale_mul {_ _ _} _ _ _.
Arguments scale_add {_ _ _} _ _ _.
Arguments scale_sum {_ _ _} _ _ _.

Notation "a • x"
  := (scale a%ring x%add)
  : linear_scope.

Minks.Struct LModule@{u e l v p k +}
    (R : Ring@{u e l})
  over  vectors : AbGroup@{v p k}
  with  hasScalarAction
        : HasScalarAction [R, vectors].

(** A field supplies the scalar ring. There is no
    extra operation on the vectors. *)

(** 域提供标量环，向量上无需增加运算。 *)

Definition VectorSpace (K : Field)
  := LModule K.

(** Left multiplication acts on the additive group of the ring.
    The order of the factors works for noncommutative rings. *)

(** 左乘作用于环的加法群，乘法次序也适用于非交换环。 *)

#[program]
Definition RegularModule (R : Ring)
  : LModule R
  := MakeLModule R (AbGroupOfHasAbGroup R)
    {|scale a x := a ⋅ x
    ; scale_proper := _
    ; scale_one := _
    ; scale_mul := _
    ; scale_add := _
    ; scale_sum := _
    |}.
Next Obligation. apply bop_proper. Qed.
Next Obligation. apply unit_l. Qed.
Next Obligation. apply assoc. Qed.
Next Obligation. apply mul_add_r. Qed.
Next Obligation. apply mul_add_l. Qed.

Definition SelfSpace (K : Field)
  : VectorSpace K
  := RegularModule K.

(** ** Fixing One Argument

    Both partial applications are additive. This gives both zero
    laws and both sign rules without additional action fields. *)

(** ** 固定一个参数

    分别固定数乘的两个参数都得到加法映射。
    因此两条零元律和两条符号律均无需增加作用字段。 *)

Section PartialActions.
Context {R : Ring} {V : LModule R}.

#[program]
Definition scale_resp (a : R)
  : V →r V
  := MakeFunS_resp {|resp_func x := a • x|}.
Next Obligation.
  intros x y H. apply scale_proper;
    [reflexivity|exact H].
Qed.

#[program]
Definition orbit_resp (x : V)
  : R →r V
  := MakeFunS_resp {|resp_func a := a • x|}.
Next Obligation.
  intros a b H. apply scale_proper; [exact H|reflexivity].
Qed.

#[global, program]
Instance scale_resp_IsMagmaMap (a : R)
  : IsMagmaMap V V (scale_resp a)
  := {|map_bop := scale_sum a|}.

#[global, program]
Instance orbit_resp_IsMagmaMap (x : V)
  : IsMagmaMap (AbGroupOfHasAbGroup R) V (orbit_resp x)
  := {|map_bop := _|}.
Next Obligation. apply scale_add. Qed.

Lemma scale_zero_l (x : V)
  : 0 • x ≈S 0.
Proof. exact (additive_zero (orbit_resp_IsMagmaMap x)). Qed.

Lemma scale_zero_r (a : R)
  : a • 0 ≈S 0.
Proof. exact (map_unit (f := scale_resp a)). Qed.

Lemma scale_neg_l (a : R) (x : V)
  : (- a) • x ≈S - (a • x).
Proof. exact (additive_neg (orbit_resp_IsMagmaMap x) a). Qed.

Lemma scale_neg_r (a : R) (x : V)
  : a • (- x) ≈S - (a • x).
Proof. exact (group_map_inv (scale_resp a) x). Qed.

End PartialActions.

(** Cancellation only uses a left inverse of the scalar.
    The scalar ring need not be commutative. *)

(** 消去非零标量只用到它的左逆，无需标量环满足交换律。 *)

Lemma scale_cancel {D : DivRing} {V : LModule D}
    (a : D) (h : nonzero a)
    (x y : V) (H : a • x ≈S a • y)
  : x ≈S y.
Proof.
  transitivity (recip a h • (a • x)).
  - rewrite <- scale_mul, (mul_recip_l a h).
    symmetry. apply scale_one.
  - rewrite H, <- scale_mul, (mul_recip_l a h).
    apply scale_one.
Qed.
