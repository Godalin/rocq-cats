From Cats Require Export
  Algebra.Magma.Core
  Cat.Core
  Cat.Functor.Core.
From Cats Require Import
  Cat.Restricted
  Instance.Set.Core.
From Cats.Set Require Import
  Subset.

Local Open Scope algebra_scope.

(** * Magmas and Their Homomorphisms

    Restrict setoid maps to those preserving multiplication.
    Pointwise equality ignores the preservation witness. *)

(** * 原群及其同态

    将广集映射限制为保持乘法的映射，逐点相等忽略保乘法见证。 *)

Global Instance is_magma_map_proper (M N : Magma)
  : Proper (carrier_equiv (M →S N) ==> iffT) (is_magma_map M N).
Proof.
  intros f g E. split; intros H x y.
  - rewrite <- (E (x ⋅ y)), <- (E x), <- (E y). apply H.
  - rewrite (E (x ⋅ y)), (E x), (E y). apply H.
Qed.

Definition MagmaMapS (M N : Magma)
  : SetC
  := SubsetS (M →S N) (is_magma_map M N).

Lemma is_magma_map_id (M : Magma)
  : is_magma_map M M id_resp.
Proof. intros x y. reflexivity. Qed.

Lemma is_magma_map_comp (M N P : Magma)
    (g : N →r P) (f : M →r N)
    (Hg : is_magma_map N P g) (Hf : is_magma_map M N f)
  : is_magma_map M P (g ∘r f).
Proof.
  intros x y. transitivity (g (f x ⋅ f y)).
  - exact (func_proper g _ _ (Hf x y)).
  - apply Hg.
Qed.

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
