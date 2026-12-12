From Cats Require Export
  Instance.Set.Arrow.
From Cats Require Import
  Cat.Applicative.Morphism
  Cat.Computational.Arrow.Static
  Cat.Exponential.Laws
  Cat.Isomorphism
  Cat.Natural
  Cat.Product.Transport
  Instance.Set.Core
  Instance.Set.CCC
  Instance.Set.Terminal
  Instance.Set.Product
  Instance.Set.Exponential.
From Cats.Set Require Import
  Constant.

Local Open Scope computation_scope.
Local Open Scope monoidal_scope.
Local Open Scope applicative_scope.

(** * Recovering an Applicative from Its Static Arrow

    Fix an Applicative on the existing closed setoid model,
    whose ambient carrier and equality share one level.
    Recover its values through the static Arrow, then compare
    the functors by a transparent natural isomorphism preserving
    pure values and ordered binary operations in both directions.
    This does not reconstruct arbitrary dynamic Arrows. *)

(** * 从静态 Arrow 回收 Applicative

    固定已有闭广集模型上的 Applicative，其所在载体与相等使用同一层级。
    经静态 Arrow 回收值，再以透明自然同构比较两个函子；双向保持纯值与
    有序二元运算。这里不重建任意动态 Arrow。 *)

Section Recovery.
Universe u.
Let C : Cat := SetCat@{u u _ _}.
Local Existing Instance SetCat_HasCC.
Context (B : Applicative C).

(** Recover Applicative values from the static Arrow of the original
    Applicative, with all model choices explicit. *)

(** 从原 Applicative 的静态 Arrow 回收 Applicative 值，
    全部模型选择显式给出。 *)

Definition StaticRecoveredA
  : Applicative C
  := ArrowA (StaticCat B) (StaticArrow B).

(** First evaluate the outer global element, then map
    terminal-argument evaluation through the original Applicative.
    Both stages reuse the selected exponential-unit
    isomorphism and retain explicit inverses. *)

(** 先求值外层全局元素，再通过原 Applicative 映射终参数求值。两步均复用
    选定指数单位同构，并保留显式逆。 *)

Definition StaticRecoveryIso (X : C)
  : StaticRecoveredA X ≅[C] B X
  := iso_trans (exp_unit_iso (B (X ^ 1)%ob))
    (fmap B (exp_unit_iso X).1;
      fct_is_iso B (exp_unit_iso X).1 (exp_unit_iso X).2).

(** The recovery maps are natural by the existing static result-map law. *)

(** 回收映射的自然性来自已有静态结果映射定律。 *)

Program Definition StaticRecoveryN
  : StaticRecoveredA ⇒ B
  := MakeNat {|nt X := (StaticRecoveryIso X).1|} {|nat_naturality := _|}.
Next Obligation.
  intros h. exact (static_value_map B f h tt).
Qed.

(** The recovered and original functors are naturally isomorphic,
    without equality of functor or law records. *)

(** 回收与原函子自然同构，不要求函子或定律记录相等。 *)

Definition StaticRecoveryNatIso
  : StaticRecoveredA ≅N B
  := (StaticRecoveryN; λ X, (StaticRecoveryIso X).2).

(** Recovery preserves pure values pointwise
    in the original setoid equality. *)

(** 回收在原有广集相等下逐点保持纯值。 *)

Lemma static_recovery_pure (X : C)
  : StaticRecoveryN X ∘ pure[StaticRecoveredA] X ≈ pure[B] X.
Proof. intros x. exact (static_value_pure B (const[UnitS] x) tt). Qed.

(** Recovery preserves the original ordered Applicative tensorator.
    Apply the functor identity law directly to the computed value,
    keeping the effectful computation opaque to rewriting. *)

(** 回收保持原有有序 Applicative tensorator；
    将函子恒等律直接应用于所得值，避免重写展开带效应计算。 *)

Lemma static_recovery_pair (X Y : C)
  : StaticRecoveryN (X × Y)%ob ∘ φ₂[StaticRecoveredA; X; Y]
    ≈ φ₂[B; X; Y] ∘ (StaticRecoveryN X × StaticRecoveryN Y).
Proof.
  intros [f g].
  etransitivity; [exact (static_value_fanout B f g tt) |].
  exact (fmap_id (obj := B)
    (φ₂[B; X; Y] (static_value B f tt, static_value B g tt))).
Qed.

(** The shared interface uses a common Applicative
    universe. The separate operation laws keep
    the two Applicative levels independent. *)

(** 共用接口使用同一 Applicative 宇宙。
    单独的运算保持律保留两个 Applicative 层级的独立性。 *)

Lemma static_recovery_applicative_hom
  : is_applicative_hom StaticRecoveredA B StaticRecoveryN.
Proof.
  split; [exact static_recovery_pure | exact static_recovery_pair].
Qed.

(** Recovery preserves every lifted ordinary binary operation. *)

(** 回收保持每个提升后的通常二元运算。 *)

Lemma static_recovery_lift2 {X Y Z : C} (h : X ×S Y →r Z)
  : StaticRecoveryN Z ∘ lift₂[StaticRecoveredA; h]
    ≈ lift₂[B; h] ∘ (StaticRecoveryN X × StaticRecoveryN Y).
Proof. intros [f g]. exact (static_value_fanout_map B h f g tt). Qed.

(** The inverse transformation reuses the general natural-isomorphism
    inversion theorem and the same chosen inverse components. *)

(** 逆变换复用一般自然同构求逆定理及同一组选定逆分量。 *)

Definition StaticRecoveryInvN
  : B ⇒ StaticRecoveredA
  := StaticRecoveryN ^-1N StaticRecoveryNatIso.2.

(** Abstract left round trip, so clients need not reduce the chosen
    inverse witness on a large computation. *)

(** 抽象的左往返定律，使客户端无需在大计算上归约选定逆见证。 *)

Lemma static_recovery_inv_l (X : C) (v : StaticRecoveredA X)
  : StaticRecoveryInvN X (StaticRecoveryN X v) ≈S v.
Proof. exact (fst (StaticRecoveryIso X).2.2 v). Qed.

(** The forward map also cancels the inverse on every original value. *)

(** 对每个原有值，正向映射也消去逆映射。 *)

Lemma static_recovery_inv_r (X : C) (v : B X)
  : StaticRecoveryN X (StaticRecoveryInvN X v) ≈S v.
Proof. exact (snd (StaticRecoveryIso X).2.2 v). Qed.

(** The general inverse law transfers both
    operations to the chosen inverse. *)

(** 由一般求逆定理，选定逆也保持两种运算。 *)

Lemma static_recovery_applicative_inverse_hom
  : is_applicative_hom B StaticRecoveredA StaticRecoveryInvN.
Proof.
  exact (applicative_hom_inverse _ _ _ static_recovery_applicative_hom
    StaticRecoveryNatIso.2).
Qed.

(** The inverse transformation also preserves pure values. *)

(** 逆变换也保持纯值。 *)

Lemma static_recovery_inverse_pure (X : C)
  : StaticRecoveryInvN X ∘ pure[B] X ≈ pure[StaticRecoveredA] X.
Proof.
  apply (iso_cancel_l (StaticRecoveryIso X)). intros x.
  transitivity (pure[B] X x).
  - exact (static_recovery_inv_r X _).
  - symmetry. exact (static_recovery_pure X x).
Qed.

(** Invert the pairing square using the product
    of the recovery isomorphisms. *)

(** 用两个回收同构的积对配对交换方块取逆。 *)

Lemma static_recovery_inverse_pair (X Y : C)
  : StaticRecoveryInvN (X × Y)%ob ∘ φ₂[B; X; Y]
    ≈ φ₂[StaticRecoveredA; X; Y]
      ∘ (StaticRecoveryInvN X × StaticRecoveryInvN Y).
Proof.
  exact (iso_square_inv
    (product_iso (StaticRecoveryIso X) (StaticRecoveryIso Y))
    (StaticRecoveryIso (X × Y)%ob)
    φ₂[StaticRecoveredA; X; Y] φ₂[B; X; Y]
    (static_recovery_pair X Y)).
Qed.

(** The inverse also preserves every lifted ordinary binary operation. *)

(** 逆变换也保持每个提升后的通常二元运算。 *)

Lemma static_recovery_inverse_lift2 {X Y Z : C} (h : X ×S Y →r Z)
  : StaticRecoveryInvN Z ∘ lift₂[B; h]
    ≈ lift₂[StaticRecoveredA; h]
      ∘ (StaticRecoveryInvN X × StaticRecoveryInvN Y).
Proof.
  exact (iso_square_inv
    (product_iso (StaticRecoveryIso X) (StaticRecoveryIso Y))
    (StaticRecoveryIso Z) lift₂[StaticRecoveredA; h] lift₂[B; h]
    (static_recovery_lift2 h)).
Qed.

(** Recovering global computations from the static Arrow preserves and
    reflects commutativity through the same Applicative isomorphism. *)

(** 从静态 Arrow 回收全局计算时，
    通过同一个 Applicative 同构保持并反映交换性。 *)

Lemma static_recovery_comm
  : IsCommApplicative StaticRecoveredA ↔ IsCommApplicative B.
Proof.
  exact (applicative_iso_comm StaticRecoveredA B StaticRecoveryNatIso
    static_recovery_applicative_hom).
Qed.

End Recovery.
