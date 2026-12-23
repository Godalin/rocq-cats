From Cats Require Export
  Algebra.Monoid.Category
  Order.Algebra
  Order.Reflection.
From Cats Require Import
  Algebra.Group.Equation
  Order.Semilattice.

#[local]
Open Scope algebra_scope.
#[local]
Open Scope order_scope.

(** * The Natural Preorder of a Monoid

    A comparison carries an actual right factor. In additive
    notation it gives a solution of [x + d ≈S y]. No cancellation
    or commutativity is needed to compose comparisons. *)

(** * 幺半群的自然预序

    比较见证携带一个实际的右因子。用加法记号写，
    它给出 [x + d ≈S y] 的一个解。复合比较无须消去律或交换律。 *)

Definition divides {M : Magma} (x y : M)
  := ∃ d : M, x ⋅ d ≈S y.

Infix "∣"
  := divides
  (at level 70, no associativity)
  : algebra_scope.

Definition divides_trans {M : Semigroup} (x y z : M)
    (h : x ∣ y) (k : y ∣ z)
  : x ∣ z.
Proof.
  exists (h.1 ⋅ k.1). rewrite <- assoc, h.2. exact k.2.
Defined.

(** ** The Selected Preorder

    The unit witnesses comparisons induced by equality.
    The unit itself divides every element. *)

(** ** 选定预序

    单位元见证相等诱导的比较，而它本身整除每个元素。 *)

Section NaturalOrder.
Universes u p l r.
Context (M : Monoid@{u p l}).

#[program]
Definition DivisibilityPreorder
  : Preorder@{u p r}
  := MakePreorder M {|leq := divides|}
    {|leq_of_equiv := _
    ; leq_trans := divides_trans
    |}.
Next Obligation.
  exists 1. rewrite unit_r. assumption.
Defined.

Definition unit_bottom
  : @is_bottom DivisibilityPreorder _ 1.
Proof. intro x. exists x. apply unit_l. Defined.

(** Mutual divisibility is always a valid equality on the
    same representatives, even in the presence of units. *)

(** 即使存在非平凡可逆元，双向整除也总能作为原代表上的相等。 *)

Definition DivisibilityPoset
  : Poset
  := ReflectedPoset DivisibilityPreorder.

End NaturalOrder.

(** ** Multiplication and Maps

    Left multiplication retains the factor. In a commutative
    monoid the product of two factors witnesses monotonicity
    in both arguments at once. *)

(** ** 乘法与映射

    左乘保留右因子。交换幺半群中，两个右因子的乘积同时见证
    乘法在两个参数上的单调性。 *)

Definition divides_bop_l {M : Semigroup} (a x y : M) (h : x ∣ y)
  : a ⋅ x ∣ a ⋅ y.
Proof.
  exists h.1. rewrite assoc, h.2. reflexivity.
Defined.

Definition divides_bop {M : Semigroup} `{!IsCommMagma M}
    {x x' y y' : M} (h : x ∣ x') (k : y ∣ y')
  : x ⋅ y ∣ x' ⋅ y'.
Proof.
  exists (h.1 ⋅ k.1). rewrite interchange, h.2, k.2. reflexivity.
Defined.

(** Where mutual divisibility already implies equality, the
    natural order needs no change of representatives or equality.
    The product of the factors remains the comparison witness. *)

(** 若双向整除已蕴含相等，则自然序直接沿用原代表与相等关系。
    比较见证仍携带两个因子的乘积。 *)

Definition DivisibilityOrderedMonoid (M : CommMonoid)
    `{!IsPoset (DivisibilityPreorder M)}
  : OrderedMonoid.
Proof.
  refine (OrderedMonoidOfMonoid M
    (Preorder_hasOrder (DivisibilityPreorder M))
    (Preorder_isPreorder (DivisibilityPreorder M)) _ _).
  constructor. intros x x' y y'. apply divides_bop.
Defined.

(** A map preserving just the operation sends a comparison
    witness to the image of its factor. *)

(** 仅保持运算的映射就能把比较见证送到相应因子的像。 *)

Definition map_divides {M N : Magma} (f : MagmaMap M N)
    (x y : M) (h : x ∣ y)
  : f x ∣ f y.
Proof.
  exists (f h.1). rewrite <- map_bop. exact (func_proper f _ _ h.2).
Defined.

(** Keep a comparison universe large enough to hold a factor
    and its equation, independently of the equality universe. *)

(** 比较宇宙须容纳因子与等式，允许它高于相等宇宙。 *)

#[program]
Definition DivisibilityF@{r +}
  : Fct MonoidCat PreorderCat
  := MakeFct
    {|fobj := (DivisibilityPreorder : Monoid → Preorder@{_ _ r})
    ; fmap _ _ f := (f; map_divides f)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** ** When Does Divisibility Separate Elements?

    A composite step returning to [x] must already fix [x]
    after its first factor. This criterion needs no cancellation.
    For a cancellative monoid it suffices to test the unit. *)

(** ** 整除何时能分离元素

    若两步之后回到 [x]，则第一步就应当固定 [x]。
    这个判据无须消去律。若满足消去律，则只须检查单位元。 *)

Section Separation.
Context (M : Monoid).

Definition divides_antisym_iff
  : IsPoset (DivisibilityPreorder M)
    ↔ (∀ x a b : M, x ⋅ a ⋅ b ≈S x → x ⋅ a ≈S x).
Proof.
  split.
  - intros H x a b E.
    apply (@leq_antisym (DivisibilityPreorder M) _ _ H).
    + exists b. exact E.
    + exists a. reflexivity.
  - intro H. constructor. intros x y [a E] [b F].
    transitivity (x ⋅ a).
    + symmetry. apply (H x a b). rewrite E. exact F.
    + exact E.
Defined.

Definition divides_antisym_cancel
    (cancel : ∀ x a b : M, x ⋅ a ≈S x ⋅ b → a ≈S b)
  : IsPoset (DivisibilityPreorder M)
    ↔ (∀ a b : M, a ⋅ b ≈S 1 → a ≈S 1).
Proof.
  split.
  - intros H a b E. transitivity (1 ⋅ a).
    + symmetry. apply unit_l.
    + apply (fst divides_antisym_iff H 1 a b).
      rewrite unit_l. exact E.
  - intro H. apply (snd divides_antisym_iff).
    intros x a b E. assert (K : a ⋅ b ≈S 1).
    { apply (cancel x). rewrite <- assoc, E, unit_r. reflexivity. }
    rewrite (H a b K). apply unit_r.
Defined.

End Separation.

(** ** Multiplication on the Reflection

    Mutual divisibility is a congruence in a commutative
    monoid. The reflected monoid keeps the representatives
    and multiplication, with an antisymmetric natural order. *)

(** ** 反射上的乘法

    在交换幺半群中双向整除是同余。反射后的幺半群保留原代表
    与乘法，其自然序满足反对称性。 *)

Section ReflectedProduct.
Context (M : CommMonoid).
Let P := DivisibilityPoset M.
Let project := (reflection_unit (DivisibilityPreorder M)).1.

#[program]
Definition ReflectedCommMonoid
  : CommMonoid
  := MakeCommMonoid P
    {|bop x y := (x : M) ⋅ (y : M)
    ; bop_proper := _
    |}
    {|assoc := _|}
    {|bop_unit := (1 : M)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    {|comm := _|}.
Next Obligation.
  intros x x' [h k] y y' [s t].
  exact (divides_bop h s, divides_bop k t).
Qed.
Next Obligation. apply (func_proper project). apply assoc. Qed.
Next Obligation. apply (func_proper project). apply unit_l. Qed.
Next Obligation. apply (func_proper project). apply unit_r. Qed.
Next Obligation. apply (func_proper project). apply comm. Qed.

(** The projection sends each element to its own representative. *)

(** 投影把每个元素送到它自身所代表的类。 *)

#[program]
Definition DivisibilityProjection
  : MonoidMap M ReflectedCommMonoid
  := MakeMonoidMap project
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. apply (func_proper project). reflexivity. Qed.
Next Obligation. apply (func_proper project). reflexivity. Qed.

(** A factor modulo mutual divisibility becomes a genuine
    factor by composing with the forward comparison. *)

(** 若因子等式仅在双向整除意义下成立，沿正向比较复合便得到
    原幺半群中的实际因子。 *)

Definition reflected_divides (x y : M)
  : @divides ReflectedCommMonoid x y ↔ x ∣ y.
Proof.
  split.
  - intros [d [h _]]. apply (divides_trans x (x ⋅ d) y).
    + exists d. reflexivity.
    + exact h.
  - exact (map_divides DivisibilityProjection x y).
Defined.

#[global]
Instance ReflectedCommMonoid_IsPoset
  : IsPoset (DivisibilityPreorder ReflectedCommMonoid).
Proof.
  constructor. intros x y h k.
  split.
  - exact (fst (reflected_divides x y) h).
  - exact (fst (reflected_divides y x) k).
Qed.

End ReflectedProduct.

(** ** Maps Out of the Reflection

    If divisibility separates the target, a monoid map
    identifies mutually divisible elements. Its unique
    factorization through the projection acts by the same map. *)

(** ** 从反射出发的映射

    若目标中的整除关系反对称，幺半群同态就将双向整除的元素
    识别为相等。经投影的唯一分解沿用原函数。 *)

Section Factorization.
Context {M : CommMonoid} {N : Monoid}
  `{!IsPoset (DivisibilityPreorder N)} (f : MonoidMap M N).

Let target := PosetOfPreorder (DivisibilityPreorder N) _.

#[program]
Definition divisibility_lift
  : MonoidMap (ReflectedCommMonoid M) N
  := MakeMonoidMap
    (reflection_lift (DivisibilityPreorder M) (Q := target)
      f (map_divides f)).1
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. exact (map_bop (f := f) x y). Qed.
Next Obligation. exact (map_unit (f := f)). Qed.

Lemma divisibility_lift_β
  : divisibility_lift ∘r DivisibilityProjection M ≈f f.
Proof. intro x. reflexivity. Qed.

Lemma divisibility_lift_unique
    (g : MonoidMap (ReflectedCommMonoid M) N)
    (H : g ∘r DivisibilityProjection M ≈f f)
  : g ≈f divisibility_lift.
Proof. exact H. Qed.

End Factorization.

(** ** Idempotent Operations

    When [x] is idempotent, any right multiple of [x] is
    fixed by multiplying on the left by [x]. Conversely,
    that fixed point supplies its own right factor. *)

(** ** 幂等运算

    若 [x] 幂等，则 [x] 左乘它的任意右倍元都保持该倍元不变。
    反之，这个不动点本身就可以作为右因子。 *)

Definition divides_iff_bop_leq {M : Semigroup}
    `{!IsIdemMagma M} (x y : M)
  : x ∣ y ↔ bop_leq x y.
Proof.
  unfold bop_leq. split.
  - intros [d E]. rewrite <- E, <- assoc, idem. reflexivity.
  - intro H. exists y. exact H.
Defined.

(** For a commutative idempotent monoid the natural preorder
    therefore recovers the join order on the original setoid. *)

(** 因而交换幂等幺半群的自然预序在原广集上就恢复了并序。 *)

#[global]
Instance IdemCommMonoid_IsPoset (M : CommMonoid)
    `{!IsIdemMagma M}
  : IsPoset (DivisibilityPreorder M).
Proof.
  constructor. intros x y h k.
  pose (A := MakeSemilattice M _ _ _ _).
  apply (@leq_antisym (BopPoset A) _ _ _).
  - exact (fst (divides_iff_bop_leq x y) h).
  - exact (fst (divides_iff_bop_leq y x) k).
Qed.

(** ** Groups

    In a group every comparison has a solution. Consequently
    all representatives become equal in the reflection. *)

(** ** 群

    群中任意比较都有解。因此反射之后所有代表都相等。 *)

Definition group_divides {G : Group} (x y : G)
  : x ∣ y.
Proof. exists (x⁻¹ ⋅ y). apply bop_l_solution. Defined.

Lemma group_reflection_equiv (G : Group)
    (x y : DivisibilityPoset G)
  : x ≈S y.
Proof. exact (@group_divides G x y, @group_divides G y x). Qed.
