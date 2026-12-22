From Cats Require Export
  Algebra.Ring.Core
  Algebra.Group.Morphism.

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
