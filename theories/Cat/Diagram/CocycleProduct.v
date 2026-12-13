From Cats Require Export Cat.Diagram.CocycleMap.
From Cats Require Import Cat.Product.Core.

Local Open Scope algebra_scope.

(** * Coordinate Products of Cocycle Coefficients

    Use the existing product category and its endomorphism monoid. No new
    algebra product structure or default choice is introduced. *)

(** * Cocycle 系数的坐标积

    使用已有积范畴及其自态射幺半群，不引入新的代数积结构或默认选择。 *)

(** The coordinate coefficient monoid, built by the existing construction. *)

(** 由已有构造得到的坐标系数幺半群。 *)

Definition CocycleProductMonoid (M N : Monoid)
  := EndMonoid (B(M) ×C B(N)) (tt, tt).

(** ** Coefficient Projections

    Fix two monoids. The native coordinate maps preserve their given
    multiplication and unit componentwise. *)

(** ** 系数投影

    固定两个幺半群，原生坐标映射逐分量保持其给定乘法与单位。 *)

Section CoefficientProjections.
Context (M N : Monoid).

(** First coordinate on the one-object coefficient categories. *)

(** 单对象系数范畴上的第一坐标。 *)

Program Definition CocycleProductFstF : Fct B(CocycleProductMonoid M N) B(M)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := fst f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [x y] [z w] [H K]. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Second coordinate on the same coefficient category. *)

(** 同一系数范畴上的第二坐标。 *)

Program Definition CocycleProductSndF : Fct B(CocycleProductMonoid M N) B(N)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := snd f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros [x y] [z w] [H K]. exact K. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

End CoefficientProjections.

(** ** Pairing over an Arbitrary Shape

    Fix a shape category and two coefficient monoids. Pairing reads the
    same two supplied cocycles, with both original equality witnesses. *)

(** ** 任意形状上的配对

    固定形状范畴及两个系数幺半群。配对读取同两份给定 cocycle，保留两种原有相等见证。 *)

Section Pairing.
Context {J : Cat} {M N : Monoid}.

(** Pair triangle labels and prove the existing laws componentwise. *)

(** 配对三角形标签，逐分量证明已有定律。 *)

Program Definition TwoCocyclePair (c : TwoCocycle J M) (d : TwoCocycle J N)
  : TwoCocycle J (CocycleProductMonoid M N)
  := {|two_cocycle_triangle x y z f g := (c⟦f, g⟧₂, d⟦f, g⟧₂)|}.
Next Obligation.
  intros f f' H g g' K. split.
  - exact (@two_cocycle_triangle_proper J M c x y z f f' H g g' K).
  - exact (@two_cocycle_triangle_proper J N d x y z f f' H g g' K).
Qed.
Next Obligation. split; [exact (@two_cocycle_unit_l J M c x y f) | exact (@two_cocycle_unit_l J N d x y f)]. Qed.
Next Obligation. split; [exact (@two_cocycle_unit_r J M c x y f) | exact (@two_cocycle_unit_r J N d x y f)]. Qed.
Next Obligation. split; [exact (@two_cocycle_tetrahedron J M c x y z w f g h) | exact (@two_cocycle_tetrahedron J N d x y z w f g h)]. Qed.

(** Pairing is respectful in both selected cocycles. *)

(** 配对保持两份选定 cocycle 的相等。 *)

Lemma two_cocycle_pair_proper (c c' : TwoCocycle J M) (d d' : TwoCocycle J N)
    (H : TwoCocycleEq c c') (K : TwoCocycleEq d d')
  : TwoCocycleEq (TwoCocyclePair c d) (TwoCocyclePair c' d').
Proof. intros x y z f g. split; [apply H | apply K]. Qed.

(** The derived instance enables rewriting either coordinate. *)

(** 派生实例允许在任一坐标中改写。 *)

#[export] Instance two_cocycle_pair_Proper
  : Proper (TwoCocycleEq ==> TwoCocycleEq ==> TwoCocycleEq) TwoCocyclePair.
Proof. intros c c' H d d' K. exact (two_cocycle_pair_proper c c' d d' H K). Qed.

(** Projection after pairing recovers the first supplied cocycle. *)

(** 配对后投影恢复第一份给定 cocycle。 *)

Lemma two_cocycle_pair_β1 (c : TwoCocycle J M) (d : TwoCocycle J N)
  : TwoCocycleEq (TwoCocycleMap (CocycleProductFstF M N) (TwoCocyclePair c d)) c.
Proof. intros x y z f g. reflexivity. Qed.

(** Projection after pairing recovers the second supplied cocycle. *)

(** 配对后投影恢复第二份给定 cocycle。 *)

Lemma two_cocycle_pair_β2 (c : TwoCocycle J M) (d : TwoCocycle J N)
  : TwoCocycleEq (TwoCocycleMap (CocycleProductSndF M N) (TwoCocyclePair c d)) d.
Proof. intros x y z f g. reflexivity. Qed.

(** The two coordinate views reconstruct every product-valued cocycle. *)

(** 两个坐标视图重构每份积值 cocycle。 *)

Lemma two_cocycle_pair_η (c : TwoCocycle J (CocycleProductMonoid M N))
  : TwoCocycleEq
      (TwoCocyclePair (TwoCocycleMap (CocycleProductFstF M N) c)
        (TwoCocycleMap (CocycleProductSndF M N) c)) c.
Proof. intros x y z f g. cbn. destruct (c⟦f, g⟧₂). split; reflexivity. Qed.

End Pairing.

(** Pullback commutes with pairing on any shape functor. *)

(** 沿任意形状函子的拉回与配对交换。 *)

Lemma two_cocycle_pair_pullback {I J : Cat} {M N : Monoid}
    (F : Fct I J) (c : TwoCocycle J M) (d : TwoCocycle J N)
  : TwoCocycleEq (TwoCocyclePullback F (TwoCocyclePair c d))
      (TwoCocyclePair (TwoCocyclePullback F c) (TwoCocyclePullback F d)).
Proof. intros x y z f g. split; reflexivity. Qed.
