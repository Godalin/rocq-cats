From Stdlib Require Import ZArith.ZArith.
From Cats Require Export
  Data.Integer.Core
  Algebra.Ring.Core.

(** * The Integer Ring

    Multiplication distributes over the same addition used by
    the ordered group of integers. *)

(** * 整数环

    乘法对整数有序群所用的同一加法满足分配律。 *)

#[program]
Definition IntegerRng@{u p l}
  : Rng@{u p l}
  := let A := IntegerAddition in
     RngOfSemigroup
       (MakeSemigroup IntegerS {|bop := Z.mul|} {|assoc := _|})
       (AbGroup_hasMagma A) (AbGroup_isSemigroup A)
       (AbGroup_hasUnit A) (AbGroup_hasInv A)
       (AbGroup_isCommMagma A)
       {|mul_add_l := Z.mul_add_distr_l
       ; mul_add_r := Z.mul_add_distr_r
       |}.
Next Obligation. intros x y E a b H. subst. reflexivity. Qed.
Next Obligation. symmetry. apply Z.mul_assoc. Qed.

#[program]
Definition IntegerRing@{u p l}
  : Ring@{u p l}
  := RingOfRng IntegerRng
    {|bop_unit := 1%Z
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}.
Next Obligation. apply Z.mul_1_l. Qed.
Next Obligation. apply Z.mul_1_r. Qed.

#[program]
Definition IntegerCommRing@{u p l}
  : CommRing@{u p l}
  := CommRingOfRing IntegerRing {|comm := _|}.
Next Obligation. apply Z.mul_comm. Qed.
