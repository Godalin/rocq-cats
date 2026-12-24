From Cats Require Import
  Algebra.Linear.Zero
  Algebra.Ring.Initial
  Algebra.Ring.Terminal.

(** A chosen zero object supplies both choices, even at
    distinct carrier, equality and law levels. *)

Section ZeroChoices.
Universes u p l.
Constraint u < p, p < l.

Example group_initial
  : @Init GroupCat _ = (TrivialGroup : Group@{u p l})
  := eq_refl.

Example group_terminal
  : @Term GroupCat _ = (TrivialGroup : Group@{u p l})
  := eq_refl.

Example monoid_zero (M N : Monoid@{u p l}) (x : M)
  : @zero_arrow MonoidCat _ M N x = (1 : N)%alg
  := eq_refl.

Example ab_group_zero (A B : AbGroup@{u p l}) (x : A)
  : @zero_arrow AbGroupCat _ A B x = (0 : B)%add
  := eq_refl.

Example module_zero (R : Ring) (V W : LModule R) (x : V)
  : @zero_arrow (ModuleCat R) _ V W x = (0 : W)%add
  := eq_refl.

Example group_opposite_sizes
  : @ZeroObj GroupCat _ = (TrivialGroup : Group@{p u l})
  := eq_refl.

End ZeroChoices.

(** The terminal ring does not replace the integer ring. *)

Example ring_initial
  : @Init RingCat _ = IntegerRing
  := eq_refl.

Example ring_terminal (R : Ring) (x : R)
  : @term RingCat _ R x = tt
  := eq_refl.

Example no_map_to_integers (f : RingMap ZeroRing IntegerRing)
  : False.
Proof.
  pose proof (ZeroRing_map_trivial f (1 : IntegerRing)%ring) as E.
  discriminate E.
Qed.
