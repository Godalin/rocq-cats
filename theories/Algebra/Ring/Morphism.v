From Cats Require Export
  Algebra.Ring.Core
  Algebra.Group.Morphism.
From Cats.Set Require Import
  Subset.

(** * Ring Homomorphisms

    A map of multiplicative monoids already preserves one.
    Requiring additivity also gives preservation of zero
    and negatives. *)

(** * 环同态

    乘法幺半群同态已经保持一。再要求它保持加法，
    就能推出它保持零和相反数。 *)

Definition is_ring_map (R S : Ring)
    (f : MonoidMapS R S)
  := @is_additive (RngToAbGroup R) (RngToAbGroup S) f.1.

#[global]
Instance is_ring_map_proper (R S : Ring)
  : Proper (carrier_equiv (MonoidMapS R S) ==> iffT)
      (is_ring_map R S).
Proof.
  intros f g E.
  exact (is_magma_map_proper
    (RngToAbGroup R) (RngToAbGroup S) f.1 g.1 E).
Qed.

Definition RingMapS (R S : Ring)
  : SetC
  := SubsetS (MonoidMapS R S) (is_ring_map R S).

Lemma is_ring_map_id (R : Ring)
  : is_ring_map R R (monoid_map_id R).
Proof. exact (is_magma_map_id (RngToAbGroup R)). Qed.

Lemma is_ring_map_comp (R S T : Ring)
    (g : MonoidMapS S T) (f : MonoidMapS R S)
    (Hg : is_ring_map S T g) (Hf : is_ring_map R S f)
  : is_ring_map R T (monoid_map_comp g f).
Proof.
  exact (is_magma_map_comp
    (RngToAbGroup R) (RngToAbGroup S) (RngToAbGroup T)
    g.1 f.1 Hg Hf).
Qed.
