From Cats Require Export
  Algebra.Ring.Core
  Algebra.Group.Morphism.
From Cats Require Import
  Algebra.Ring.Division.

(** * Ring Homomorphisms

    One respectful map preserves two magma operations. Its
    monoid parent uses multiplication. The second magma law
    uses the additive groups, so preservation of zero follows. *)

(** * 环同态

    同一个保相等映射保持两种原群运算。幺半群父结构选取乘法，
    第二份原群同态律选取加法群的运算，由此可推出保零性。 *)

Section RingMaps.
Context (R S : Ring).
Let addR := MakeMagma R (Ring_hasAdd R).
Let addS := MakeMagma S (Ring_hasAdd S).

Minks.Struct RingMap
  extends MonoidMap R S
  with  isAdditive : IsMagmaMap [addR, addS, underlyingMap].

End RingMaps.

Arguments RingMap_isAdditive {_ _} _.
Arguments MakeRingMap {_ _} & _ _ _ _.
Arguments RingMapOfMonoidMap {_ _} & _ _.

(** Compose the additive laws of the two ring maps. *)

(** 将两个环同态的加法保持律复合。 *)

#[global]
Instance add_comp_IsMagmaMap {R S T : Ring}
    (g : RingMap S T) (f : RingMap R S)
  : IsMagmaMap (MakeMagma R (Ring_hasAdd R))
      (MakeMagma T (Ring_hasAdd T)) (g ∘r f)
  := comp_resp_IsMagmaMap
      (RingMap_isAdditive g)
      (RingMap_isAdditive f).

(** ** Additive Laws

    Select the additive key of a ring map. Its additive group
    homomorphism preserves zero and negatives. *)

(** ** 加法定律

    选取环同态的加法分量。对应的加法群同态保持零元和相反数。 *)

Section AdditiveLaws.
#[local]
Open Scope ring_scope.
Context {R S : Ring} (f : RingMap R S).

Definition ring_add_map
  : MonoidMap (AbGroupOfHasAbGroup R) (AbGroupOfHasAbGroup S)
  := MakeMagmaMap f (RingMap_isAdditive f).

Lemma map_add (x y : R)
  : f (x + y) ≈S f x + f y.
Proof. exact (map_bop (f := ring_add_map) x y). Qed.

Lemma map_zero
  : f 0 ≈S 0.
Proof. exact (map_unit (f := ring_add_map)). Qed.

Lemma map_neg (x : R)
  : f (- x) ≈S - (f x).
Proof. exact (group_map_inv ring_add_map x). Qed.

End AdditiveLaws.

(** ** Maps of Division Rings

    A unital ring map sends a nonzero element to a nonzero
    element because it preserves the product with its reciprocal.
    The restricted map is a group homomorphism. *)

(** ** 除环之间的同态

    保幺环同态保持元素与倒数的乘积，因此把非零元送到非零元。
    限制到非零元后就得到乘法群的同态。 *)

Section DivisionMaps.
#[local]
Open Scope ring_scope.
Context {D E : DivRing} (f : RingMap D E).

Lemma map_nonzero (x : D) (h : nonzero x)
  : nonzero (f x).
Proof.
  intro H. apply (@one_ne_zero E).
  transitivity (f (1 : D)).
  - symmetry. exact (map_unit (f := f)).
  - rewrite <- (mul_recip_r x h).
    transitivity (f x ⋅ f (recip x h)).
    + exact (map_bop (f := f) x (recip x h)).
    + rewrite H. apply mul_zero_l.
Qed.

#[program]
Definition NonzeroMap
  : MonoidMap (NonzeroGroup D) (NonzeroGroup E)
  := MakeMonoidMap
    (MakeFunS_resp
      {|resp_func x := (f x.1; map_nonzero x.1 x.2)|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. intros x y H. apply (func_proper f). exact H. Qed.
Next Obligation. exact (map_bop (f := f) x.1 y.1). Qed.
Next Obligation. exact (map_unit (f := f)). Qed.

Lemma map_recip (x : D) (h : nonzero x)
  : f (recip x h) ≈S recip (f x) (map_nonzero x h).
Proof. exact (group_map_inv NonzeroMap (x; h)). Qed.

End DivisionMaps.
