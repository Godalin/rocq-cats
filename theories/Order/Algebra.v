From Cats Require Export
  Algebra.Group.Abelian
  Order.Core.
From Cats Require Import
  Algebra.Group.Equation.

#[local]
Open Scope algebra_scope.
#[local]
Open Scope order_scope.

(** * Ordered Algebraic Structures

    The operation and the order act on the same setoid. Joint
    monotonicity already makes sense before associativity or
    a unit is available. *)

(** * 有序代数结构

    运算和序作用于同一个广集。即使还没有结合律和单位元，
    也可以要求运算对两个参数同时单调。 *)

Minks.Mixin IsMonotoneMagma (S : SetC)
  extends HasMagma S, HasOrder S
  :=
  { bop_monotone (x x' y y' : S)
    : x ≤ x' → y ≤ y' → bop x y ≤ bop x' y'
  }.

Minks.Struct OrderedMagma@{u p l r}
  extends Magma@{u p l}, Poset@{u p r}
  with  isMonotoneMagma : IsMonotoneMagma.

Minks.Struct OrderedSemigroup@{u p l r}
  extends Semigroup@{u p l}, OrderedMagma@{u p l r}.

Minks.Struct OrderedMonoid@{u p l r}
  extends Monoid@{u p l}, OrderedSemigroup@{u p l r}.

Minks.Struct OrderedGroup@{u p l r}
  extends Group@{u p l}, OrderedMonoid@{u p l r}.

Minks.Struct OrderedAbGroup@{u p l r}
  extends AbGroup@{u p l}, OrderedGroup@{u p l r}.

(** ** Translations

    Fixing either argument gives a monotone map. Conversely,
    comparing the two arguments in turn gives joint monotonicity. *)

(** ** 平移

    固定任一参数都得到单调映射。反过来，依次比较两个参数
    就得到联合单调性。 *)

Definition IsMonotoneMagmaOfTranslations (M : Magma)
    `{!HasOrder M} `{!IsPreorder M}
    (L : ∀ a x y : M, x ≤ y → a ⋅ x ≤ a ⋅ y)
    (R : ∀ a x y : M, x ≤ y → x ⋅ a ≤ y ⋅ a)
  : IsMonotoneMagma M.
Proof.
  constructor. intros x x' y y' h k.
  transitivity (x' ⋅ y); [apply R | apply L]; assumption.
Defined.

Section Translations.
Context {M : OrderedMagma}.

Definition bop_l_monotone (a : M)
  : is_monotone M M (a ⋅−).
Proof.
  intros x y h. apply bop_monotone; [reflexivity | exact h].
Defined.

Definition bop_r_monotone (a : M)
  : is_monotone M M (−⋅ a).
Proof.
  intros x y h. apply bop_monotone; [exact h | reflexivity].
Defined.

End Translations.

(** ** Order Cancellation

    In a group each translation has a monotone inverse.
    Translating a comparison to the unit also shows that
    inversion reverses the order. *)

(** ** 序消去律

    群中的每个平移都有单调的逆映射。把比较平移到单位元处，
    还可以看出取逆会反转序。 *)

Section OrderCancellation.
Context {G : OrderedGroup}.

Definition leq_bop_l_iff (a x y : G)
  : a ⋅ x ≤ a ⋅ y ↔ x ≤ y.
Proof.
  split.
  - intro h. rewrite <- (bop_l_solution a⁻¹ x),
      <- (bop_l_solution a⁻¹ y), inv_inv.
    exact (bop_l_monotone a⁻¹ _ _ h).
  - exact (bop_l_monotone a x y).
Defined.

Definition leq_bop_r_iff (a x y : G)
  : x ⋅ a ≤ y ⋅ a ↔ x ≤ y.
Proof.
  split.
  - intro h. rewrite <- (bop_r_solution a⁻¹ x),
      <- (bop_r_solution a⁻¹ y), inv_inv.
    exact (bop_r_monotone a⁻¹ _ _ h).
  - exact (bop_r_monotone a x y).
Defined.

Definition leq_iff_unit_leq (x y : G)
  : x ≤ y ↔ 1 ≤ x⁻¹ ⋅ y.
Proof.
  rewrite <- (leq_bop_l_iff x⁻¹ x y), inv_l. reflexivity.
Defined.

Definition inv_antitone (x y : G) (h : x ≤ y)
  : y⁻¹ ≤ x⁻¹.
Proof.
  apply (fst (leq_bop_r_iff y _ _)).
  rewrite inv_l. exact (fst (leq_iff_unit_leq x y) h).
Defined.

End OrderCancellation.
