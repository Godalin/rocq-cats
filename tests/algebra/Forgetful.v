From Cats Require Import
  Algebra.Group.Category
  Algebra.Ring.Core
  Data.Bool.Commutative
  Data.Bool.Field.
From Cats.Set.Category Require Import Core.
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
  change (carrier_equiv (BoolS_Group →S BoolS_Group) g xor_true) in E.
  assert (K : IsMagmaMap BoolS_Group BoolS_Group xor_true).
  { rewrite <- E. apply MagmaMap_isMultiplicative. }
  pose proof (map_bop (IsMagmaMap := K) false false) as Hmul.
  discriminate.
Qed.

#[program]
Definition and_zero
  : MagmaMap BoolCommRing BoolCommRing
  := MakeMagmaMap (const[BoolCommRing] (false : BoolCommRing))
    {|map_bop := _|}.
Next Obligation. reflexivity. Qed.

Lemma and_zero_not_unital (g : MonoidMap BoolCommRing BoolCommRing)
  : ¬ carrier_equiv (BoolCommRing →S BoolCommRing) g and_zero.
Proof.
  intro E.
  pose proof (map_unit (IsUnital := MonoidMap_isUnital _ _ g)) as U.
  specialize (E (1 : BoolCommRing)%alg).
  rewrite E in U. discriminate.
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

#[program]
Definition xor_zero
  : MagmaMap BoolS_Group BoolS_Group
  := MakeMagmaMap (const[BoolS_Group] (false : BoolS_Group))
    {|map_bop := _|}.
Next Obligation. reflexivity. Qed.

Example recovered_group_map
  : (fst group_to_semigroup_fully_faithful
      BoolS_Group BoolS_Group xor_zero).1 true = false
  := eq_refl.
