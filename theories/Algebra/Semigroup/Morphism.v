From Cats Require Export
  Algebra.Magma.Morphism
  Algebra.Semigroup.Core.
From Cats Require Import
  Cat.Induced.

(** * Semigroups and Their Homomorphisms

    Associativity adds no condition on a multiplication-preserving
    map. The forgetful functor keeps the entire hom-setoid. *)

(** * 半群及其同态

    结合律不给保乘法映射增加条件，忘却函子保留整个 Hom 广集。 *)

Definition SemigroupCat
  : Cat
  := @InducedCat MagmaCat Semigroup SemigroupToMagma.

Definition SemigroupForgetF
  : Fct SemigroupCat MagmaCat
  := @InducedInclusionF MagmaCat Semigroup SemigroupToMagma.

Definition semigroup_forget_fully_faithful
  : is_fully_faithful SemigroupForgetF
  := @induced_inclusion_fully_faithful
       MagmaCat Semigroup SemigroupToMagma.
