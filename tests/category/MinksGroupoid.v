From Cats Require Import
  Cat.Groupoid.Division
  Algebra.Group.Category
  Instance.Bool.Action.
From CatsTests.algebra Require Import
  GroupExtensions.

(** * Groupoid and Division Components

    The same category admits computationally distinct inverse and division
    choices. Reuse the existing Boolean Type-valued equality fixture to
    observe both chosen arrows and law tokens, without identifying them. *)

Definition TokenCategory
  : Cat
  := MonoidOneObjCat FirstGroup.

Definition FalseInverse
  : IsGpd TokenCategory
  := MonoidOneObjCat_IsGpd FirstGroup.

Definition TrueInverse
  : IsGpd TokenCategory
  := MonoidOneObjCat_IsGpd SecondGroup.

Program Definition TokenDivision (x t : bool)
  : HasDivR TokenCategory
  :=
  {|div_r X Y Z f h := (x; t)
  |}.

(** Registered components can be stored twice at one fixed category;
    neither key is conflated with the other by its class head. *)

Minks.Struct FixedGpdChoices (C : Cat)
  with  firstInverse : IsGpd [C],
        secondInverse : IsGpd [C],
        firstDivision : HasDivR [C],
        secondDivision : HasDivR [C].

Definition TokenChoices
  : FixedGpdChoices TokenCategory
  := MakeFixedGpdChoices TokenCategory FalseInverse TrueInverse
      (TokenDivision false false) (TokenDivision true true).

Example inverse_components_kept
  : (FixedGpdChoices_firstInverse _ TokenChoices,
      FixedGpdChoices_secondInverse _ TokenChoices) =
      (FalseInverse, TrueInverse)
  := eq_refl.

Example inverse_arrows_kept
  : ((@gpd_iso _ (FixedGpdChoices_firstInverse _ TokenChoices) tt tt true).1,
      (@gpd_iso _ (FixedGpdChoices_secondInverse _ TokenChoices) tt tt true).1)
      = (false, true)
  := eq_refl.

Example inverse_law_tokens_kept
  : ((@gpd_iso _ (FixedGpdChoices_firstInverse _ TokenChoices) tt tt true).2,
      (@gpd_iso _ (FixedGpdChoices_secondInverse _ TokenChoices) tt tt true).2)
      = ((false, true), (true, false))
  := eq_refl.

Example division_choices_kept
  : (@div_r _ (FixedGpdChoices_firstDivision _ TokenChoices)
        tt tt tt false true,
      @div_r _ (FixedGpdChoices_secondDivision _ TokenChoices)
        tt tt tt false true) = ((false; false), (true; true))
  := eq_refl.

Fail Definition native_inverse_choices_equal
  : (@gpd_iso _ FalseInverse tt tt true).1 =
      (@gpd_iso _ TrueInverse tt tt true).1
  := eq_refl.

Fail Definition native_division_choices_equal
  : (@div_r _ (TokenDivision false false) tt tt tt false true).1 =
      (@div_r _ (TokenDivision true true) tt tt tt false true).1
  := eq_refl.

(** Derived respectfulness permits actual rewriting through inversion,
    using only the fixed-category component and the specified hom equality. *)

Section InverseRewriting.
Context {C : Cat} `{HC : !IsGpd C} {X Y : C}.

Example inverse_rewriting (f g : Hom X Y) (H : f ≈ g)
  : f⁻¹ ≈ g⁻¹.
Proof. rewrite H. reflexivity. Qed.

End InverseRewriting.

(** Merely importing the migrated interfaces selects no division. *)

Section NoDefaultDivision.
Context (C : Cat).

Fail Definition unchosen_division
  : HasDivR C
  := ltac:(typeclasses eauto).

End NoDefaultDivision.

(** ** Complete Bundles and Native Parents

    Generated descendants retain the original category and inverse component,
    even alongside two independent division choices on that same category. *)

Definition FalseGpd
  : Gpd
  := MakeGpd TokenCategory FalseInverse.

Definition TrueGpd
  : Gpd
  := MakeGpd TokenCategory TrueInverse.

Minks.Struct GpdWithDivisions
  extends Gpd
  with  storedFirstDivision : HasDivR,
        storedSecondDivision : HasDivR.

Definition SelectedGpd
  : GpdWithDivisions
  := GpdWithDivisionsOfGpd FalseGpd
      (TokenDivision false false) (TokenDivision true true).

Example generated_native_view
  : (FalseGpd : Cat) = TokenCategory
  := eq_refl.

Example generated_parent_view
  : GpdWithDivisionsToGpd SelectedGpd = FalseGpd
  := eq_refl.

Example selected_inverse_component
  : Gpd_isGpd (GpdWithDivisionsToGpd SelectedGpd) = FalseInverse
  := eq_refl.

Example selected_division_components
  : (GpdWithDivisions_storedFirstDivision SelectedGpd,
      GpdWithDivisions_storedSecondDivision SelectedGpd) =
      (TokenDivision false false, TokenDivision true true)
  := eq_refl.

Section CompetingInverse.
Local Existing Instance TrueInverse.

Example bundled_inverse_choices_kept
  : (@gpd_inv _ (Gpd_isGpd FalseGpd) tt tt true,
      @gpd_inv _ (Gpd_isGpd TrueGpd) tt tt true) = (false, true)
  := eq_refl.

Example bundled_inverse_law_tokens_kept
  : ((@gpd_iso _ (Gpd_isGpd FalseGpd) tt tt true).2,
      (@gpd_iso _ (Gpd_isGpd TrueGpd) tt tt true).2) =
      ((false, true), (true, false))
  := eq_refl.

End CompetingInverse.

Example bool_right_division_computes
  : (@div_r _ (gpd_HasDivR BoolGpd) tt tt tt true false).1 = true
  := eq_refl.

Example bool_left_division_computes
  : (@div_r _ (gpd_HasDivL BoolGpd) tt tt tt true false).1 = true
  := eq_refl.

Fail Check GpdOfCat.

(** ** Strict Size Orders

    Object, arrow and equality sizes remain independent of one another
    and of the auxiliary law bound. Both inverse and division components
    can be reused by a generated descendant at either hom-size order. *)

Section LowObjects.
Universes o h p l.
Constraint o < h, h < p, p < l.
Context (C : Cat@{o h p l l}) (H : IsGpd C) (D : HasDivR C).

Definition low_object_bundle
  : Gpd@{o h p l}
  := MakeGpd C H.

Definition low_object_divided_bundle
  : GpdWithDivisions
  := GpdWithDivisionsOfGpd low_object_bundle D D.

Example low_object_component
  : Gpd_isGpd low_object_bundle = H
  := eq_refl.

End LowObjects.

Section HighObjects.
Universes o h p l.
Constraint p < h, h < l, l < o.
Context (C : Cat@{o h p l l}) (H : IsGpd C) (D : HasDivR C).

Definition high_object_bundle
  : Gpd@{o h p l}
  := MakeGpd C H.

Definition high_object_divided_bundle
  : GpdWithDivisions
  := GpdWithDivisionsOfGpd high_object_bundle D D.

Example high_object_component
  : Gpd_isGpd high_object_bundle = H
  := eq_refl.

End HighObjects.
