From Cats.Set.Simplicial Require Export Cocycle.Product.
From Cats Require Import
  Algebra.Monoid.Square
  Cat.Core
  Cat.Functor.Core
  Cat.Functor.FiniteProducts
  Cat.Natural.
From Cats.Set.Category Require Import Product.
Local Open Scope algebra_scope.

(** * Pointwise Multiplication of Actual Cocycle Maps

    Use the existing pair and selected join, followed by the original
    coefficient multiplication functor. No new product or algebra structure
    is selected. Coefficient and ambient equality sizes remain independent. *)

(** * 实际 Cocycle 映射的点态乘法

    使用已有配对及所选合并，再复合原系数乘法函子。不选择新积或代数结构，
    系数与环境相等大小保持独立。 *)

(** ** A Given Commutative Coefficient Monoid

    Fix its existing multiplication and commutativity witness, and an
    arbitrary simplicial source. *)

(** ** 给定交换系数幺半群

    固定其已有乘法及交换性见证，以及任意单纯源。 *)

Section Pointwise.
Universes u p.
Context (M : Monoid) (HC : IsCommMagma M).
Context {X : Fct (Δ^op) SetCat@{u p _ _}}.

(** Pair the supplied maps without replacing their native components. *)

(** 配对给定映射，不替换其原生分量。 *)

Definition CocyclePointwiseMulN (a b : X ⇒ Z²(M)) : X ⇒ Z²(M)
  := CocycleCoefficientN (@MonoidSquareMulF M HC) ∘Nv
      (CocycleProductJoinN M M ∘Nv PointwisePairN (Δ^op) SetCat a b).

(** Respectfulness follows pointwise from the original multiplication. *)

(** 保相等性逐点由原乘法导出。 *)

Global Instance cocycle_pointwise_mul_proper
  : Proper (NatEq ==> NatEq ==> NatEq) CocyclePointwiseMulN.
Proof.
  intros a a' E b b' K n v. refine {|lower := _|}. intros x y z f g.
  change ((lower (a n v))⟦f,g⟧₂ ⋅ (lower (b n v))⟦f,g⟧₂ ≈S
    (lower (a' n v))⟦f,g⟧₂ ⋅ (lower (b' n v))⟦f,g⟧₂).
  apply bop_proper.
  - exact (lower (E n v) x y z f g).
  - exact (lower (K n v) x y z f g).
Qed.

(** The triangle coefficient computes to the original product. *)

(** 三角系数计算为原乘积。 *)

Lemma cocycle_pointwise_mul_triangle (a b : X ⇒ Z²(M)) (v : X 2)
  : two_cocycle_triangle_value_resp (CocyclePointwiseMulN a b 2 v) =
    two_cocycle_triangle_value_resp (a 2 v) ⋅ two_cocycle_triangle_value_resp (b 2 v).
Proof. reflexivity. Qed.

(** Commutativity compares actions, not the natural-transformation records. *)

(** 交换律比较作用，而非自然变换记录。 *)

Lemma cocycle_pointwise_mul_comm (a b : X ⇒ Z²(M))
  : CocyclePointwiseMulN a b ≈N CocyclePointwiseMulN b a.
Proof.
  intros n v. refine {|lower := _|}. intros x y z f g.
  change ((lower (a n v))⟦f,g⟧₂ ⋅ (lower (b n v))⟦f,g⟧₂ ≈S
    (lower (b n v))⟦f,g⟧₂ ⋅ (lower (a n v))⟦f,g⟧₂).
  exact (@comm M _ HC _ _).
Qed.

(** Associativity inherits the same selected coefficient multiplication. *)

(** 结合律继承同一所选系数乘法。 *)

Lemma cocycle_pointwise_mul_assoc (a b c : X ⇒ Z²(M))
  : CocyclePointwiseMulN (CocyclePointwiseMulN a b) c ≈N
    CocyclePointwiseMulN a (CocyclePointwiseMulN b c).
Proof.
  intros n v. refine {|lower := _|}. intros x y z f g.
  change (((lower (a n v))⟦f,g⟧₂ ⋅ (lower (b n v))⟦f,g⟧₂) ⋅ (lower (c n v))⟦f,g⟧₂ ≈S
    (lower (a n v))⟦f,g⟧₂ ⋅ ((lower (b n v))⟦f,g⟧₂ ⋅ (lower (c n v))⟦f,g⟧₂)).
  apply assoc.
Qed.

End Pointwise.

(** ** Changing the Simplicial Source

    Keep the coefficient choices fixed while precomposing both factors. *)

(** ** 改变单纯源

    保持系数选择固定，同时预复合两个因子。 *)

Section Precomposition.
Universes u p.
Context (M : Monoid) (HC : IsCommMagma M)
  {X Y : Fct (Δ^op) SetCat@{u p _ _}}.

(** Precomposition retains the supplied source map on both factors. *)

(** 预复合在两个因子上保留给定源映射。 *)

Lemma cocycle_pointwise_mul_precompose (a b : X ⇒ Z²(M)) (h : Y ⇒ X)
  : (CocyclePointwiseMulN M HC a b ∘Nv h) ≈N
    CocyclePointwiseMulN M HC (a ∘Nv h) (b ∘Nv h).
Proof. intros n v. refine {|lower := _|}. intros x y z f g. reflexivity. Qed.

End Precomposition.

(** ** Changing the Coefficients

    A supplied coefficient functor preserves the original multiplication;
    no comparison of commutativity witnesses or inverse is required. *)

(** ** 改变系数

    给定系数函子保持原乘法，无需比较交换性见证或要求逆。 *)

Section Postcomposition.
Universes u p.
Context (M N : Monoid) (HC : IsCommMagma M) (HD : IsCommMagma N)
  (F : Fct B(M) B(N)) {X : Fct (Δ^op) SetCat@{u p _ _}}.

(** Coefficient postcomposition distributes over pointwise multiplication. *)

(** 系数后复合分配于点态乘法。 *)

Lemma cocycle_pointwise_mul_postcompose (a b : X ⇒ Z²(M))
  : (CocycleCoefficientN F ∘Nv CocyclePointwiseMulN M HC a b) ≈N
    CocyclePointwiseMulN N HD (CocycleCoefficientN F ∘Nv a) (CocycleCoefficientN F ∘Nv b).
Proof.
  intros n v. refine {|lower := _|}. intros x y z f g.
  change (@fmap _ _ F tt tt ((lower (a n v))⟦f,g⟧₂ ⋅ (lower (b n v))⟦f,g⟧₂) ≈S
    @fmap _ _ F tt tt (lower (a n v))⟦f,g⟧₂ ⋅ @fmap _ _ F tt tt (lower (b n v))⟦f,g⟧₂).
  exact (@fmap_comp _ _ _ _ (isFct F) tt tt tt _ _).
Qed.

End Postcomposition.
