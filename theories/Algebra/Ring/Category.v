From Cats Require Export
  Algebra.Ring.Division
  Algebra.Ring.Morphism
  Algebra.Group.Category.
From Cats Require Import
  Cat.Groupoid.CoreGpd
  Cat.Induced
  Cat.Restricted.
From Cats.Set.Category Require Import Core.

#[local]
Open Scope ring_scope.

(** * The Category of Rings

    Restrict multiplicative monoid maps by requiring the same
    preservation law on the additive magmas. *)

(** * 环范畴

    对乘法幺半群同态再要求同一条原群同态律作用于加法。 *)

#[program]
Definition RingRestriction
  : HomRestriction MonoidCat Ring RingToMonoid
  :=
  {|arrow := RingMap
  ; underlying := RingMapToMonoidMap
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition RingCat
  : Cat
  := RestrictedCat RingRestriction.

(** Commutative rings form a full subcategory. No extra
    preservation law is required of their homomorphisms. *)

(** 交换环构成满子范畴，环同态无须满足额外的保持律。 *)

Definition CommRingCat
  : Cat
  := @InducedCat RingCat CommRing CommRingToRing.

Definition CommRingToRingF
  : Fct CommRingCat RingCat
  := InducedInclusionF CommRing CommRingToRing.

Definition RingToMonoidF
  : Fct RingCat MonoidCat
  := RestrictedInclusionF RingRestriction.

Definition RingForgetF
  : Fct RingCat SetCat
  := MonoidForgetF ∘F RingToMonoidF.

#[global]
Instance ring_map_proper (R S : Ring)
  : Proper (@HomEq RingCat R S ==> [≈S]) (RingMapToFunS_resp R S)
  := fmap_proper (IsFct := isFct RingForgetF).

(** The other forgetful functor retains addition. *)

(** 另一个忘却函子保留加法。 *)

#[program]
Definition RingToAbGroupF
  : Fct RingCat AbGroupCat
  := MakeFct
    {|fobj R := AbGroupOfHasAbGroup R
    ; fmap _ _ := ring_add_map
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E x. apply E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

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
    + rewrite E.
      apply mul_zero_l.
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
  : MonoidMap (NonzeroGroup D) (UnitGroup D)
  := MakeMonoidMap
    (MakeFunS_resp
      {|resp_func x := (x.1; fst (nonzero_iff_iso x.1) x.2)|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. intros x y H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

#[program]
Definition UnitToNonzero
  : MonoidMap (UnitGroup D) (NonzeroGroup D)
  := MakeMonoidMap
    (MakeFunS_resp
      {|resp_func x := (x.1; snd (nonzero_iff_iso x.1) x.2)|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. intros x y H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

#[program]
Definition NonzeroUnitIso
  : NonzeroGroup D ≅[GroupCat] UnitGroup D
  := (NonzeroToUnit; (UnitToNonzero; (_, _))).
Next Obligation. intro x. change (x.1 ≈S x.1). reflexivity. Qed.
Next Obligation. intro x. change (x.1 ≈S x.1). reflexivity. Qed.

End Comparison.
