From Cats Require Export
  Algebra.Magma.Morphism
  Cat.Core
  Cat.Functor.Core.
From Cats Require Import
  Cat.Restricted
  Instance.Set.Core.

(** * Endomorphism Magmas *)

(** * 自态射原群 *)

(** Composition respects equality of endomorphisms.
    This construction needs no associativity or identities. *)

(** 复合保持自态射的相等。此构造无须结合律或恒等箭头。 *)

#[program]
Definition EndMagma (C : Cat) (X : C)
  : Magma
  := MakeMagma (HomSet X X)
    {|mul g f := g ∘ f
    ; mul_proper := comp_proper
    |}.

(** * The Category of Magmas

    Restrict setoid maps to homomorphisms. The forgetful
    functor keeps each underlying map. *)

(** * 原群范畴

    将广集映射限制为原群同态，忘却函子保留底层映射。 *)

Definition MagmaCat
  : Cat
  := @RestrictedCat SetCat Magma MagmaToSetC
       is_magma_map is_magma_map_id is_magma_map_comp.

Definition MagmaForgetF
  : Fct MagmaCat SetCat
  := @RestrictedInclusionF SetCat Magma MagmaToSetC
       is_magma_map is_magma_map_id is_magma_map_comp.

Lemma magma_forget_faithful
  : is_faithful MagmaForgetF.
Proof. apply restricted_inclusion_faithful. Qed.
