From Cats Require Export
  Algebra.Magma.Commutative
  Algebra.Magma.Morphism
  Cat.Core
  Cat.Functor.Core.
From Cats Require Import
  Cat.Induced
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

#[program]
Definition MagmaRestriction
  : HomRestriction SetCat Magma MagmaToSetC
  :=
  {|arrow := MagmaMap
  ; underlying := MagmaMapToFunS_resp
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition MagmaCat
  : Cat
  := RestrictedCat MagmaRestriction.

Definition MagmaForgetF
  : Fct MagmaCat SetCat
  := RestrictedInclusionF MagmaRestriction.

(** In [f x], rewriting [f] sees the generated coercion.
    Register the forgetful functor's law on that projection. *)

(** 改写 [f x] 中的 [f] 时会遇到生成的自动转换。
    在该投影上登记忘却函子的保相等律。 *)

#[global]
Instance magma_map_proper (M N : Magma)
  : Proper (@HomEq MagmaCat M N ==> [≈S]) (MagmaMapToFunS_resp M N)
  := fmap_proper (IsFct := isFct MagmaForgetF).

Lemma magma_forget_faithful
  : is_faithful MagmaForgetF.
Proof. apply restricted_inclusion_faithful. Qed.

(** ** Commutative Magmas

    Commutativity imposes no further condition on a magma map.
    The forgetful functor therefore keeps the entire hom-setoid. *)

(** ** 交换原群

    交换律不对原群同态提出额外要求，因此忘却函子保留整个态射广集。 *)

Definition CommMagmaCat
  : Cat
  := @InducedCat MagmaCat CommMagma
      CommMagmaToMagma.

Definition CommMagmaForgetF
  : Fct CommMagmaCat MagmaCat
  := @InducedInclusionF MagmaCat CommMagma CommMagmaToMagma.

Definition comm_magma_forget_fully_faithful
  : is_fully_faithful CommMagmaForgetF
  := @induced_inclusion_fully_faithful
      MagmaCat CommMagma CommMagmaToMagma.
