From Cats Require Export
  Algebra.Magma.Morphism
  Algebra.Monoid.Core.
From Cats.Set Require Import
  Subset.

#[local]
Open Scope algebra_scope.

(** * Homomorphisms of Setoid Monoids

    Add preservation of the unit to the magma law. Keep both witnesses
    on the same setoid map so its first projection is still the map. *)

(** * 广集幺半群的同态

    在原群同态条件上增加保单位元条件。两个见证附在同一个广集映射上，
    第一投影仍直接给出映射。 *)

Definition is_monoid_map (M N : Monoid)
    (f : M →r N)
  := f 1 ≈S 1 ∧ is_magma_map M N f.

#[global]
Instance is_monoid_map_proper
    (M N : Monoid)
  : Proper (carrier_equiv (M →S N) ==> iffT)
      (is_monoid_map M N).
Proof.
  intros f g E. split; intros [Hu Hm]; split.
  - rewrite <- (E 1). exact Hu.
  - exact (fst (is_magma_map_proper M N f g E) Hm).
  - rewrite (E 1). exact Hu.
  - exact (snd (is_magma_map_proper M N f g E) Hm).
Qed.

Definition MonoidMapS (M N : Monoid)
  : SetC
  := SubsetS (M →S N) (is_monoid_map M N).

Lemma is_monoid_map_id (M : Monoid)
  : is_monoid_map M M id_resp.
Proof. split; [reflexivity | apply is_magma_map_id]. Qed.

Lemma is_monoid_map_comp (M N P : Monoid)
    (g : N →r P) (f : M →r N)
    (Hg : is_monoid_map N P g)
    (Hf : is_monoid_map M N f)
  : is_monoid_map M P (g ∘r f).
Proof.
  split.
  - transitivity (g 1).
    + exact (func_proper g _ _ (fst Hf)).
    + exact (fst Hg).
  - exact (is_magma_map_comp M N P g f (snd Hg) (snd Hf)).
Qed.

Definition monoid_map_id (M : Monoid)
  : MonoidMapS M M
  := (id_resp; is_monoid_map_id M).

(** Composition retains both preservation laws. *)

(** 复合保留两条保持律。 *)

Definition monoid_map_comp {M N P : Monoid}
    (g : MonoidMapS N P) (f : MonoidMapS M N)
  : MonoidMapS M P
  := (g.1 ∘r f.1;
      is_monoid_map_comp M N P g.1 f.1 g.2 f.2).

(** Forgetting the unit drops only its preservation witness.
    Forgetting multiplication as well recovers the setoid map. *)

(** 忘掉单位元只删除保单位元见证。再忘掉乘法便得到底层广集映射。 *)

Definition monoid_map_to_magma {M N : Monoid}
    (f : MonoidMapS M N)
  : MagmaMapS M N
  := (f.1; snd f.2).
