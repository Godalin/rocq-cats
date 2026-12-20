From Cats Require Import
  Algebra.Ring.Division
  Instance.Bool.Commutative.

(** * The Two-Element Field

    Keep the xor group for addition. Conjunction distributes over
    xor and has unit [true]. *)

(** * 二元域

    加法沿用异或群。合取对异或满足分配律，以 [true] 为单位元。 *)

Program Definition BoolRng : Rng
  := let A := BoolS_AbGroup in
     RngOfSemigroup
       (MakeSemigroup BoolS {|mul := andb|} {|mul_assoc := _|})
       (AbGroup_hasMagma A) (AbGroup_isSemigroup A)
       (AbGroup_hasUnit A) (AbGroup_hasInv A)
       (AbGroup_isCommMagma A)
       {|mul_add_l := _
       ; mul_add_r := _
       |}.
Next Obligation. destruct x, y, z; reflexivity. Qed.
Next Obligation. destruct x, y, z; reflexivity. Qed.
Next Obligation. destruct x, y, z; reflexivity. Qed.

Program Definition BoolRing : Ring
  := RingOfRng BoolRng
    {|mul_unit := true
    ; isUnit :=
        {|mul_unit_l := _
        ; mul_unit_r := _
        |}
    |}.
Next Obligation. reflexivity. Qed.
Next Obligation. destruct x; reflexivity. Qed.

Program Definition BoolCommRing : CommRing
  := CommRingOfRing BoolRing {|mul_comm := _|}.
Next Obligation. destruct x, y; reflexivity. Qed.

(** The only nonzero element is its own reciprocal. *)

(** 唯一的非零元素自逆。 *)

Program Definition BoolField : Field
  := FieldOfCommRing BoolCommRing
    {|one_nonzero := _
    ; recip x _ := x
    ; mul_recip_r := _
    |}.
Next Obligation. discriminate. Qed.
Next Obligation. destruct x; [reflexivity|destruct (h eq_refl)]. Qed.
