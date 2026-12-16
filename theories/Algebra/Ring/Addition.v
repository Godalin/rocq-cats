From Cats Require Export
  Algebra.Group.Abelian.

Local Open Scope algebra_scope.

(** * Addition on a Setoid

    Reuse the components of a commutative monoid with distinct keys.
    A ring can then store addition and multiplication on one setoid.
    Only the multiplicative view is implicit as a [Monoid]. *)

(** * 广集上的加法

    用独立的键复用交换幺半群的组件，使环能在同一广集上保存加法和乘法。
    只有乘法视图隐式转换为 [Monoid]。 *)

Minks.Struct AddMonoid@{u p l}
  over baseSet : SetC@{u p}
  with  hasAdd : HasMagma@{l u p},
        isAddAssoc : IsSemigroup,
        hasZero : HasUnit,
        isAddComm : IsCommMagma.

Minks.Struct AddGroup@{u p l}
  extends AddMonoid@{u p l}
  with  hasNeg : HasInverse
  exports HasAddGroup [baseSet].

Infix "+" := (@mul _ (AddMonoid_hasAdd _))
  (at level 50, left associativity)
  : algebra_scope.

Notation "0" := (@mul_unit _ _ (AddMonoid_hasZero _))
  : algebra_scope.

Notation "- x" := (@inv _ _ _ (AddGroup_hasNeg _) x)
  (at level 35)
  : algebra_scope.

(** Changing the notation preserves each operation and law witness. *)

(** 改变记号保留每个运算及定律见证。 *)

Definition AddMonoidToCommMonoid (A : AddMonoid) : CommMonoid
  := MakeCommMonoid A (AddMonoid_hasAdd A) (AddMonoid_isAddAssoc A)
       (AddMonoid_hasZero A) (AddMonoid_isAddComm A).

Definition AddMonoidOfCommMonoid (M : CommMonoid) : AddMonoid
  := MakeAddMonoid M (hasMagma M) (isSemigroup M)
       (hasUnit M) (CommMonoid_isCommMagma M).

Definition AddGroupToAbGroup (A : AddGroup) : AbGroup
  := AbGroupOfCommMonoid (AddMonoidToCommMonoid A) (AddGroup_hasNeg A).

Definition AddGroupOfAbGroup (G : AbGroup) : AddGroup
  := AddGroupOfAddMonoid (AddMonoidOfCommMonoid G) (hasInverse G).

(** ** The Additive Laws

    Associativity, commutativity and the unit laws use the additive
    components alone. Cancellation additionally needs negatives. *)

(** ** 加法律

    结合律、交换律与单位律只用加法幺半群的组件。
    消去律还需相反数。 *)

Section Addition.
Context {A : AddMonoid}.

Lemma add_assoc (x y z : A) : x + y + z ≈S x + (y + z).
Proof. apply mul_assoc. Qed.

Lemma add_comm (x y : A) : x + y ≈S y + x.
Proof. apply mul_comm. Qed.

Lemma add_zero_l (x : A) : 0 + x ≈S x.
Proof. apply mul_unit_l. Qed.

Lemma add_zero_r (x : A) : x + 0 ≈S x.
Proof. apply mul_unit_r. Qed.

End Addition.

(** ** Additive Inverses

    Use the inverse of the additive group, independently of any
    multiplicative inverse. *)

(** ** 相反数

    使用加法群的逆运算，与乘法逆元无关。 *)

Section Negatives.
Context {A : AddGroup}.

Global Instance neg_proper
  : Proper ([≈S] ==> [≈S]) (@inv A _ _ (AddGroup_hasNeg A)).
Proof.
  exact (@inv_proper (AddGroupToAbGroup A) _
    (isInverse (HasInverse := AddGroup_hasNeg A))).
Qed.

Lemma add_neg_l (x : A) : - x + x ≈S 0.
Proof. apply mul_inv_l. Qed.

Lemma add_neg_r (x : A) : x + - x ≈S 0.
Proof. apply mul_inv_r. Qed.

Lemma neg_neg (x : A) : - (- x) ≈S x.
Proof. exact (@inv_inv (AddGroupToAbGroup A) x). Qed.

Lemma neg_unique (x y : A) (H : y + x ≈S 0) : y ≈S - x.
Proof. exact (@inv_unique (AddGroupToAbGroup A) x y H). Qed.

Lemma add_cancel_l (x y z : A) (H : x + y ≈S x + z) : y ≈S z.
Proof.
  transitivity (- x + (x + y)).
  - rewrite <- add_assoc, add_neg_l, add_zero_l. reflexivity.
  - rewrite H, <- add_assoc, add_neg_l, add_zero_l. reflexivity.
Qed.

End Negatives.

(** ** Additive Maps

    A respectful map preserving sums preserves zero by cancellation.
    It then takes negatives to negatives by uniqueness. *)

(** ** 加法映射

    保持和的保相等映射由消去律保持零元，再由唯一性保持相反数。 *)

Section AdditiveMaps.
Context {A B : AddGroup}.

Definition is_additive (f : A →r B)
  := ∀ x y, f (x + y) ≈S f x + f y.

Context {f : A →r B} (H : is_additive f).

Lemma additive_zero : f 0 ≈S 0.
Proof.
  apply (add_cancel_l (f 0)).
  rewrite <- (H 0 0), add_zero_l, add_zero_r. reflexivity.
Qed.

Lemma additive_neg (x : A) : f (- x) ≈S - (f x).
Proof.
  apply neg_unique. rewrite <- (H (- x) x), add_neg_l.
  apply additive_zero.
Qed.

End AdditiveMaps.
