From Cats Require Export
  Algebra.Group.Category
  Algebra.Monoid.Zero.

(** * Trivial Groups

    Group homomorphisms already preserve the unit. Both
    induced categories inherit the two universal arrows. *)

(** * 平凡群

    群同态已经保持单位元，两个诱导范畴直接继承两种泛箭头。 *)

#[program]
Definition TrivialGroup
  : Group
  := GroupOfMonoid TrivialMonoid
    {|inv _ := tt
    ; isInv := _
    |}.
Next Obligation. constructor; intros; exact tt. Qed.

#[global]
Instance GroupCat_HasZeroObj
  : HasZeroObj GroupCat
  := Build_HasZeroObj GroupCat TrivialGroup
    (InducedCat_zero GroupToMonoid TrivialGroup
      TrivialMonoid_zero).

#[program]
Definition TrivialAbGroup
  : AbGroup
  := AbGroupOfGroup TrivialGroup _.
Next Obligation. constructor. intros. exact tt. Qed.

#[global]
Instance AbGroupCat_HasZeroObj
  : HasZeroObj AbGroupCat
  := Build_HasZeroObj AbGroupCat TrivialAbGroup
    (InducedCat_zero AbGroupToGroup TrivialAbGroup
      (@zero_obj_universal GroupCat _)).
