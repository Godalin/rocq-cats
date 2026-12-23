From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CatCat.
From Cats.Set.Category Require Import
  Core
  Product
  Terminal.
From Cats Require Import Cat.Monoidal.Cartesian.
From Cats Require Export
  Cat.Day.Morphism.

Local Open Scope monoidal_scope.

(** * The Day Monoid and Lax Functor Equivalence *)

(** * Day 幺半群与 Lax 函子的等价 *)

(** ** Functors on Operation-Preserving Transformations

    Fix a monoidal base and explicit uniform Day choices. Both existing
    object conversions keep their underlying functor. Transfer the two
    preservation predicates to act on the same natural transformations. *)

(** ** 保持运算的变换上的函子

    固定幺半基及显式统一 Day 选择。已有两个对象转换均保持底层函子；运输
    两个保持性谓词，在同一自然变换上定义作用。 *)

Section Comparison.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}
  `{HD : !HasDayFamily (tensorF (C := C))}.

(** Extend lax functors and their monoidal transformations to Day monoids. *)

(** 将 lax 函子及其幺半变换延拓为 Day 幺半群。 *)

Program Definition LaxDayMonoidF
  : Fct (LaxMonoidalFctCat C (SetCat@{u p _ _}))
      (MonoidObjCat (FctCat C (SetCat@{u p _ _})))
  := MakeFct
    {|fobj := LaxDayMonoid
    ; fmap L K α := (α.1; fst (lax_day_monoid_hom L K α.1) α.2)
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros α β E. exact E. Qed.
Next Obligation. intros Q x. reflexivity. Qed.
Next Obligation. intros Q x. reflexivity. Qed.

(** Restrict Day monoids and homomorphisms to the native lax presentation. *)

(** 将 Day 幺半群及同态限制为原生 lax 呈现。 *)

Program Definition DayMonoidLaxF
  : Fct (MonoidObjCat (FctCat C (SetCat@{u p _ _})))
      (LaxMonoidalFctCat C (SetCat@{u p _ _}))
  := MakeFct
    {|fobj := DayMonoidLax
    ; fmap M N α := (α.1; fst (day_monoid_hom_laws M N α.1) α.2)
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros α β E. exact E. Qed.
Next Obligation. intros Q x. reflexivity. Qed.
Next Obligation. intros Q x. reflexivity. Qed.

(** ** Identity Components Preserve the Recovered Operations

    Retain those choices and reuse the proved unit/multiplication round
    trips. Identity components are homomorphisms between the two structures;
    this does not identify either the structures or their law witnesses. *)

(** ** 恒等分量保持恢复所得运算

    保持上述选择并复用已证明的单位／乘法往返。恒等分量是两结构之间的同态，
    不识别结构或其定律见证。 *)

(** The lax round-trip comparison preserves unit and tensorator. *)

(** Lax 往返比较保持单位与张量子。 *)

Lemma day_lax_roundtrip_hom (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : is_lax_monoidal_hom (DayMonoidLax (LaxDayMonoid L)) L IdN.
Proof.
  split.
  - intros []. exact (day_lax_unit_roundtrip L tt).
  - intros X Y [x y]. exact (day_lax_tensor_roundtrip L (X,Y) (x,y)).
Defined.

(** Use the general chosen-inverse preservation theorem for its inverse. *)

(** 对其逆复用一般的指定逆保持性定理。 *)

Lemma day_lax_roundtrip_inv_hom (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : is_lax_monoidal_hom L (DayMonoidLax (LaxDayMonoid L)) IdN.
Proof.
  exact (lax_monoidal_hom_inverse
    (DayMonoidLax (LaxDayMonoid L)) L IdN
    (day_lax_roundtrip_hom L)
    (nat_id_iso L)).
Defined.

(** The Day round trip preserves both operations in designated equality. *)

(** Day 往返按指定相等保持两项运算。 *)

Lemma day_monoid_roundtrip_hom (M : MonoidObj (FctCat C (SetCat@{u p _ _})))
  : is_monoid_hom (LaxDayMonoid (DayMonoidLax M)) M IdN.
Proof.
  split.
  - intros X x. exact (day_monoid_unit_roundtrip M X x).
  - rewrite tensor_map_id.
    intros X x. exact (day_monoid_mul_roundtrip M X x).
Defined.

(** The reverse identity component uses the same round-trip equations. *)

(** 反向恒等分量使用相同的往返方程。 *)

Lemma day_monoid_roundtrip_inv_hom (M : MonoidObj (FctCat C (SetCat@{u p _ _})))
  : is_monoid_hom M (LaxDayMonoid (DayMonoidLax M)) IdN.
Proof.
  split.
  - intros X x. symmetry. exact (day_monoid_unit_roundtrip M X x).
  - rewrite tensor_map_id.
    intros X x. symmetry. exact (day_monoid_mul_roundtrip M X x).
Defined.

(** ** Natural Round Trips and Category Equivalence

    At both presentations identity components commute with every underlying
    transformation. Store the chosen comparisons and their transparent
    inverses, then package the ordinary equivalence in [CatCat]. *)

(** ** 自然往返与范畴等价

    在两种呈现中，恒等分量均与所有底层变换交换。保存选定比较及其透明逆，
    再将通常范畴等价打包在 [CatCat] 中。 *)

(** The lax round trip is naturally compared with identity. *)

(** Lax 往返与恒等之间具有自然比较。 *)

Program Definition DayLaxRoundtripN
  : (DayMonoidLaxF ∘F LaxDayMonoidF) ⇒ IdF
  := MakeNat {|nt L := (IdN; day_lax_roundtrip_hom L)|} {|nat_naturality := _|}.
Next Obligation. intros Q x. reflexivity. Qed.

(** Its reverse comparison keeps the same identity components. *)

(** 其反向比较保持相同恒等分量。 *)

Program Definition DayLaxRoundtripInvN
  : IdF ⇒ (DayMonoidLaxF ∘F LaxDayMonoidF)
  := MakeNat
    {|nt L := (IdN; day_lax_roundtrip_inv_hom L)|}
    {|nat_naturality := _|}.
Next Obligation. intros Q x. reflexivity. Qed.

(** Both chosen comparisons are inverse by the underlying identity laws. *)

(** 由底层恒等律，两个选定比较互逆。 *)

Definition day_lax_roundtrip_iso
  : (DayMonoidLaxF ∘F LaxDayMonoidF) ≅N IdF.
Proof.
  exists DayLaxRoundtripN. intros L.
  exists (DayLaxRoundtripInvN L). split; intros X x; reflexivity.
Defined.

(** The Day monoid round trip is naturally compared with identity. *)

(** Day 幺半群往返与恒等之间具有自然比较。 *)

Program Definition DayMonoidRoundtripN
  : (LaxDayMonoidF ∘F DayMonoidLaxF) ⇒ IdF
  := MakeNat
    {|nt M := (IdN; day_monoid_roundtrip_hom M)|}
    {|nat_naturality := _|}.
Next Obligation. intros Q x. reflexivity. Qed.

(** The reverse comparison preserves the same chosen Day operations. *)

(** 反向比较保持相同选定 Day 运算。 *)

Program Definition DayMonoidRoundtripInvN
  : IdF ⇒ (LaxDayMonoidF ∘F DayMonoidLaxF)
  := MakeNat
    {|nt M := (IdN; day_monoid_roundtrip_inv_hom M)|}
    {|nat_naturality := _|}.
Next Obligation. intros Q x. reflexivity. Qed.

(** The Day monoid comparison is a natural isomorphism, not record equality. *)

(** Day 幺半群比较是自然同构，不是记录相等。 *)

Definition day_monoid_roundtrip_iso
  : (LaxDayMonoidF ∘F DayMonoidLaxF) ≅N IdF.
Proof.
  exists DayMonoidRoundtripN. intros M.
  exists (DayMonoidRoundtripInvN M). split; intros X x; reflexivity.
Defined.

(** Lax monoidal setoid-valued functors are equivalent to Day monoids on
    objects and monoidal transformations, under the stated Day choices. *)

(** 在所述 Day 选择下，广集值 lax 幺半函子与 Day 幺半群在对象及幺半变换上
    范畴等价。 *)

Definition day_lax_monoid_equiv
  : LaxMonoidalFctCat C (SetCat@{u p _ _})
    ≃C MonoidObjCat (FctCat C (SetCat@{u p _ _}))
  := (LaxDayMonoidF; (DayMonoidLaxF;
      (day_lax_roundtrip_iso,day_monoid_roundtrip_iso))).

(** The chosen unit and counit satisfy the forward comparison triangle. *)

(** 选定单位与余单位满足正向比较三角形。 *)

Lemma day_comparison_triangle_lax (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : DayMonoidRoundtripN (LaxDayMonoidF L) ∘
      fmap LaxDayMonoidF (DayLaxRoundtripInvN L) ≈ id.
Proof. intros X x. change (x ≈S x). reflexivity. Defined.

(** The reverse triangle likewise compares only underlying transformations. *)

(** 反向三角形同样只比较底层变换。 *)

Lemma day_comparison_triangle_monoid (M : MonoidObj (FctCat C (SetCat@{u p _ _})))
  : fmap DayMonoidLaxF (DayMonoidRoundtripN M) ∘
      DayLaxRoundtripInvN (DayMonoidLaxF M) ≈ id.
Proof. intros X x. change (x ≈S x). reflexivity. Defined.

End Comparison.
