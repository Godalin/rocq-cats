From Cats Require Export
  Algebra.Semigroup.Core
  Algebra.Magma.Category.
From Cats Require Import
  Cat.Induced.

(** * Endomorphism Semigroups

    Composition yields a semigroup before using the category's identity
    arrows. The monoid construction extends this same chosen parent. *)

(** * 自态射半群

    在使用范畴恒等箭头之前，复合已经给出半群；幺半群构造扩展同一个选定
    父结构。 *)

(** Associativity of category composition extends the same magma. *)

(** 范畴复合的结合律扩展同一个原群。 *)

#[global, program]
Instance EndMagma_IsSemigroup
    (C : Cat) (X : C)
  : IsSemigroup (EndMagma C X)
  := {|mul_assoc := comp_assoc|}.

Definition EndSemigroup (C : Cat) (X : C)
  : Semigroup
  := SemigroupOfMagma (EndMagma C X) _.

(** * Semigroups and Their Homomorphisms

    Associativity adds no condition on a multiplication-preserving
    map. The forgetful functor keeps the entire hom-setoid. *)

(** * 半群及其同态

    结合律不给保乘法映射增加条件，忘却函子保留整个 Hom 广集。 *)

Definition SemigroupCat
  : Cat
  := @InducedCat MagmaCat Semigroup
      SemigroupToMagma.

Definition SemigroupForgetF
  : Fct SemigroupCat MagmaCat
  := @InducedInclusionF MagmaCat Semigroup
      SemigroupToMagma.

Definition semigroup_forget_fully_faithful
  : is_fully_faithful SemigroupForgetF
  := @induced_inclusion_fully_faithful
      MagmaCat Semigroup SemigroupToMagma.
