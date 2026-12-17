From Cats Require Export
  Algebra.Semigroup.Core
  Algebra.Magma.Category.
From Cats Require Import
  Cat.Core.

(** * Endomorphism Semigroups

    Composition yields a semigroup before using the category's identity
    arrows. The monoid construction extends this same chosen parent. *)

(** * 自态射半群

    在使用范畴恒等箭头之前，复合已经给出半群；幺半群构造扩展同一个选定
    父结构。 *)

(** Associativity of category composition extends the same magma. *)

(** 范畴复合的结合律扩展同一个原群。 *)

Global Program Instance EndMagma_IsSemigroup
    (C : Cat) (X : C)
  : IsSemigroup (EndMagma C X)
  := {|mul_assoc := comp_assoc|}.

Definition EndSemigroup (C : Cat) (X : C)
  : Semigroup
  := SemigroupOfMagma (EndMagma C X) _.
