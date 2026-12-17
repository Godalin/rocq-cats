From Cats Require Export
  Algebra.Group.Core
  Algebra.Monoid.Morphism.
From Cats Require Import
  Cat.Induced.

Local Open Scope algebra_scope.

(** * Homomorphisms of Setoid Groups

    A homomorphism of the underlying monoids sends a left inverse to
    a left inverse. Uniqueness in the target identifies it with the
    chosen inverse, using only the specified equality. *)

(** * 广集群的同态

    底层幺半群的同态把左逆送到左逆。目标群中逆的唯一性保证它与选定
    的逆按指定相等关系相等。 *)

Lemma group_map_inv {G H : Group} (f : MonoidMapS G H) (x : G)
  : f.1 (x⁻¹) ≈S (f.1 x)⁻¹.
Proof.
  apply inv_unique.
  rewrite <- (snd f.2), mul_inv_l. exact (fst f.2).
Qed.

(** Groups therefore inherit the entire hom-setoid of monoid maps. *)

(** 因此群可以直接沿用幺半群同态的整个 Hom 广集。 *)

Definition GroupCat : Cat
  := @InducedCat MonoidCat Group GroupToMonoid.

Definition GroupForgetF : Fct GroupCat MonoidCat
  := @InducedInclusionF MonoidCat Group GroupToMonoid.

Definition group_forget_fully_faithful
  : is_fully_faithful GroupForgetF
  := @induced_inclusion_fully_faithful MonoidCat Group GroupToMonoid.
