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
Let addR : Magma := MakeMagma R (Ring_hasAdd R).
Let addS : Magma := MakeMagma S (Ring_hasAdd S).

Minks.Struct RingMap
  extends MonoidMap R S
  with  isAdditive : IsMagmaMap [addR, addS, underlyingMap].

End RingMaps.

Arguments RingMap_isAdditive {_ _} _.
Arguments MakeRingMap {_ _} _ {_ _ _}.
Arguments RingMapOfMonoidMap {_ _} _ _.

(** The additive view fixes another multiplication on the same
    setoid. Reuse the magma laws with that choice. *)

(** 加法视图为同一广集选定另一种运算，按此选择复用原群同态律。 *)

#[global]
Instance add_id_IsMagmaMap (R : Ring)
  : IsMagmaMap (MakeMagma R (Ring_hasAdd R))
      (MakeMagma R (Ring_hasAdd R)) id_resp
  := id_resp_IsMagmaMap (MakeMagma R (Ring_hasAdd R)).

#[global]
Instance add_comp_IsMagmaMap {R S T : Ring}
    (g : RingMap S T) (f : RingMap R S)
  : IsMagmaMap (MakeMagma R (Ring_hasAdd R))
      (MakeMagma T (Ring_hasAdd T)) (g ∘r f)
  := comp_resp_IsMagmaMap (RingMap_isAdditive g)
       (RingMap_isAdditive f).

(** Select the additive key explicitly. Multiplication remains
    the default interpretation of [map_mul]. *)

(** 显式选取加法键，保留 [map_mul] 默认的乘法解释。 *)

Lemma map_add {R S : Ring} (f : RingMap R S) (x y : R)
  : f (x + y)%ring ≈S (f x + f y)%ring.
Proof. exact (map_mul (IsMagmaMap := RingMap_isAdditive f) x y). Qed.

Definition ring_add_map {R S : Ring} (f : RingMap R S)
  : MonoidMap (AbGroupOfHasAbGroup R) (AbGroupOfHasAbGroup S)
  := AddMapOfSums (RingMap_isAdditive f).
