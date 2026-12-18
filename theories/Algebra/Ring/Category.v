From Cats Require Export
  Algebra.Ring.Division
  Algebra.Ring.Morphism
  Algebra.Group.Category.
From Cats Require Import
  Cat.Groupoid.CoreGpd
  Cat.Restricted.

#[local]
Open Scope ring_scope.

(** * The Category of Rings

    Restrict multiplicative monoid maps to additive ones.
    Each hom-setoid is [RingMapS R S]. *)

(** * 环范畴

    将乘法幺半群同态限制为保加法的同态，
    得到态射广集 [RingMapS R S]。 *)

Definition RingCat
  : Cat
  := @RestrictedCat MonoidCat Ring RingToMonoid
       is_ring_map is_ring_map_id is_ring_map_comp.

(** * Units and Automorphisms

    For any monoid, its units are the automorphisms of the sole
    object of its one-object category. The core keeps the chosen
    inverses and compares just the underlying arrows. *)

(** * 可逆元与自同构

    任意幺半群的可逆元就是其单对象范畴中唯一对象的自同构。
    核心群胚保留选定的逆，只比较底层箭头。 *)

Definition UnitGroup (M : Monoid)
  : Group
  := EndGroup (CoreGpd B(M)) tt.

(** In the one-object category of multiplication, the invertible
    arrows are precisely the nonzero elements. The forward map
    chooses the same inverse as the nonzero group. *)

(** 在乘法的单对象范畴中，可逆箭头恰为非零元素。
    正向映射使用与非零乘法群相同的逆元。 *)

Definition nonzero_iff_iso {D : DivRing} (x : D)
  : nonzero x ↔ @is_iso B(D) tt tt x.
Proof.
  split.
  - intro h. exact (recip x h; (mul_recip_l x h, mul_recip_r x h)).
  - intros [y [L R]] E.
    apply (@one_ne_zero D).
    transitivity (x ⋅ y).
    + symmetry. exact R.
    + rewrite E, mul_zero_l. reflexivity.
Defined.

(** ** The Group Comparison

    For a division ring, changing between a nonzero witness and
    inverse data leaves both the element and its products intact. *)

(** ** 群的比较

    在除环中，非零见证与逆元数据之间的转换保留元素及其乘积。 *)

Section Comparison.
Context (D : DivRing).

#[program]
Definition NonzeroToUnit
  : MonoidMapS (NonzeroGroup D) (UnitGroup D)
  := (MakeFunS_resp
        {|resp_func x := (x.1; fst (nonzero_iff_iso x.1) x.2)|}; _).
Next Obligation. intros x y H. exact H. Qed.
Next Obligation.
  split.
  - change ((1 : D) ≈S 1). reflexivity.
  - intros x y. change (x.1 ⋅ y.1 ≈S x.1 ⋅ y.1). reflexivity.
Qed.

#[program]
Definition UnitToNonzero
  : MonoidMapS (UnitGroup D) (NonzeroGroup D)
  := (MakeFunS_resp
        {|resp_func x := (x.1; snd (nonzero_iff_iso x.1) x.2)|}; _).
Next Obligation. intros x y H. exact H. Qed.
Next Obligation.
  split.
  - change ((1 : D) ≈S 1). reflexivity.
  - intros x y. change (x.1 ⋅ y.1 ≈S x.1 ⋅ y.1). reflexivity.
Qed.

#[program]
Definition NonzeroUnitIso
  : NonzeroGroup D ≅[GroupCat] UnitGroup D
  := (NonzeroToUnit; (UnitToNonzero; (_, _))).
Next Obligation. intro x. change (x.1 ≈S x.1). reflexivity. Qed.
Next Obligation. intro x. change (x.1 ≈S x.1). reflexivity. Qed.

End Comparison.
