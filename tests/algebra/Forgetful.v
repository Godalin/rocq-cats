From Cats Require Import
  Algebra.Group.Morphism
  Algebra.Ring.Core
  Instance.Bool.Commutative
  Instance.Bool.Field
  Instance.Set.Core.
From Cats.Set Require Import
  Constant.

(** The same two-element set carries xor and conjunction.
    A constant true map does not preserve xor. A constant false map
    preserves conjunction but does not preserve its unit. *)

Definition xor_true
  := const[BoolS_Group] (true : BoolS_Group).

Example magma_forget_not_full : ¬ is_full MagmaForgetF.
Proof.
  intro H.
  destruct (H BoolS_Group BoolS_Group xor_true) as [g E].
  change (carrier_equiv (BoolS_Group →S BoolS_Group) g.1 xor_true) in E.
  assert (K : is_magma_map BoolS_Group BoolS_Group xor_true).
  { rewrite <- E. exact g.2. }
  specialize (K false false). discriminate.
Qed.

Definition and_zero
  : MagmaMapS BoolCommRing BoolCommRing.
Proof.
  exists (const[BoolCommRing] (false : BoolCommRing)).
  intros x y. reflexivity.
Defined.

Lemma and_zero_not_unital (g : MonoidMapS BoolCommRing BoolCommRing)
  : ¬ carrier_equiv (BoolCommRing →S BoolCommRing) g.1 and_zero.1.
Proof.
  intro E.
  assert (K : is_monoid_map BoolCommRing BoolCommRing and_zero.1).
  { rewrite <- E. exact g.2. }
  destruct K as [K _]. discriminate.
Qed.

Example unit_forget_not_full : ¬ is_full MonoidToSemigroupF.
Proof.
  intro H.
  destruct (H BoolCommRing BoolCommRing and_zero) as [g E].
  exact (and_zero_not_unital g E).
Qed.

Example comm_unit_forget_not_full : ¬ is_full CommMonoidToCommMagmaF.
Proof.
  intro H.
  destruct (H BoolCommRing BoolCommRing and_zero) as [g E].
  exact (and_zero_not_unital g E).
Qed.

(** The full preimage on groups computes to the supplied map. *)

Definition xor_zero
  : MagmaMapS BoolS_Group BoolS_Group.
Proof.
  exists (const[BoolS_Group] (false : BoolS_Group)).
  intros x y. reflexivity.
Defined.

Example recovered_group_map
  : (fst group_to_semigroup_fully_faithful
      BoolS_Group BoolS_Group xor_zero).1.1 true = false
  := eq_refl.
