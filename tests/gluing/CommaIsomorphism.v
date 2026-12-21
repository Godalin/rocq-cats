From Cats Require Import
  Cat.Comma.Isomorphism
  Cat.Isomorphism
  Cat.Gluing.Core
  Instance.Set.Core
  Instance.Set.Initial
  Instance.Set.Terminal.
From CatsTests.gluing Require Import Gluing.

(** * Componentwise Comma Isomorphism Regressions

    Separate the native sizes of all three categories. Concrete setoids
    then distinguish inverse representatives and retain Type-valued square
    equations; two empty-to-singleton examples test the missing-side boundary. *)

(** ** IncreasingBounds

    Fix independent object, Hom, equality and law levels for the two
    endpoint categories and their common target in this strict order. *)

Section IncreasingBounds.
Universes oa ha ea la ob hb eb lb oc hc ec lc.
Constraint ha < ea, ea < oa, oa < la, la < eb, eb < hb, hb < ob, ob < lb, lb < hc, hc < ec, ec < oc, oc < lc.
Context {A : Cat@{oa ha ea la la}} {B : Cat@{ob hb eb lb lb}}
    {C : Cat@{oc hc ec lc lc}}.
Context {F : Fct A C} {G : Fct B C}.
Context {X Y : F ↓C G} (f : Hom X Y).
Context (left : is_iso (comma_left f)) (right : is_iso (comma_right f)).

(** The inverse remains an arrow in the original comma category. *)

Definition increasing_inverse
  : Hom Y X
  := comma_inv f left right.

(** The two component witnesses construct a native comma inverse witness. *)

Definition increasing_is_iso
  : is_iso f
  := comma_is_iso f left right.

(** The component criterion retains its two Type-valued directions. *)

Definition increasing_criterion
  : is_iso f ↔ is_iso (comma_left f) ∧ is_iso (comma_right f)
  := comma_iso_iff f.

End IncreasingBounds.

(** ** DecreasingBounds

    Fix independent object, Hom, equality and law levels for the two
    endpoint categories and their common target in this strict order. *)

Section DecreasingBounds.
Universes oa ha ea la ob hb eb lb oc hc ec lc.
Constraint ec < hc, hc < oc, oc < lc, lc < hb, hb < eb, eb < ob, ob < lb, lb < ea, ea < ha, ha < oa, oa < la.
Context {A : Cat@{oa ha ea la la}} {B : Cat@{ob hb eb lb lb}}
    {C : Cat@{oc hc ec lc lc}}.
Context {F : Fct A C} {G : Fct B C}.
Context {X Y : F ↓C G} (f : Hom X Y).
Context (left : is_iso (comma_left f)) (right : is_iso (comma_right f)).

(** The inverse remains an arrow in the original comma category. *)

Definition decreasing_inverse
  : Hom Y X
  := comma_inv f left right.

(** The two component witnesses construct a native comma inverse witness. *)

Definition decreasing_is_iso
  : is_iso f
  := comma_is_iso f left right.

(** The component criterion retains its two Type-valued directions. *)

Definition decreasing_criterion
  : is_iso f ↔ is_iso (comma_left f) ∧ is_iso (comma_right f)
  := comma_iso_iff f.

End DecreasingBounds.

(** ** Supplied Inverses with Distinct Representatives

    The earlier tagged setoid ignores its Boolean representation tag but
    retains Boolean tokens in equality witnesses. The same forward toggle
    admits identity and toggle as two specified-equal inverse maps. *)

Definition comma_toggle_identity_inverse
  : @is_iso SetCat TaggedGluingS TaggedGluingS gluing_toggle.
Proof. exists id. split; intros [n tag]; exact (eq_refl, true). Defined.

Definition comma_toggle_toggle_inverse
  : @is_iso SetCat TaggedGluingS TaggedGluingS gluing_toggle.
Proof. exists gluing_toggle. split; intros [n tag]; exact (eq_refl, false).
Defined.

(** Use different inverse representatives for the two sides. *)

Definition tagged_comma_inverse
  : @Hom (Gluing (@IdF SetCat)) TaggedGluingObj TaggedGluingObj
  := comma_inv tagged_gluing_toggle
      comma_toggle_identity_inverse comma_toggle_toggle_inverse.

Example tagged_inverse_left_computes
  : comma_left tagged_comma_inverse (3, false) = (3, false).
Proof. reflexivity. Qed.

Example tagged_inverse_right_computes
  : comma_right tagged_comma_inverse (3, false) = (3, true).
Proof. reflexivity. Qed.

(** Necessity reads exactly the inverse supplied to the comma witness. *)

Example tagged_components_read_supplied_inverse
  : let sides := comma_iso_components tagged_gluing_toggle
      (comma_is_iso tagged_gluing_toggle
        comma_toggle_identity_inverse comma_toggle_toggle_inverse) in
    ((fst sides).1 (3, false), (snd sides).1 (3, false)) =
      ((3, false), (3, true)).
Proof. reflexivity. Qed.

(** The reverse direction of the characterization selects the same maps. *)

Example tagged_criterion_inverse_computes
  : comma_right ((snd (comma_iso_iff tagged_gluing_toggle)
      (comma_toggle_identity_inverse, comma_toggle_toggle_inverse)).1)
      (4, false) = (4, true).
Proof. reflexivity. Qed.

(** A different inverse choice compares by specified Hom equality, without
    equating the functions or either inverse-law record. *)

Example tagged_inverse_choice_independent
  : tagged_comma_inverse ≈ comma_inv tagged_gluing_toggle
      comma_toggle_toggle_inverse comma_toggle_identity_inverse.
Proof.
  apply (inverse_unique tagged_gluing_toggle).
  - apply comma_inv_l.
  - apply comma_inv_r.
Qed.

(** The supplied inverse remains respectful under a non-native setoid
    rewrite. No square or inverse-law witnesses are unfolded. *)

Example tagged_inverse_setoid_rewrite
    (x y : TaggedGluingS) (h : x ≈S y)
  : comma_right tagged_comma_inverse x ≈S
      comma_right tagged_comma_inverse y.
Proof. rewrite h. reflexivity. Qed.

(** Original square evidence remains observable in the reused data. *)

Example tagged_forward_square_token
  : snd (comma_comm tagged_gluing_toggle (3, false)) = true.
Proof. reflexivity. Qed.

(** ** One Invertible Side Does Not Suffice

    The empty-to-singleton map has no inverse. Compose squares in the
    identity comma category so that either side can remain an identity,
    while the other is this noninvertible map. *)

Program Definition comma_empty_to_unit
  : EmptyS →r UnitS
  := MakeFunS_resp {|resp_func x := match x with end|}.
Next Obligation. intros x. destruct x. Qed.

Program Definition EmptyCommaOb
  : @Ob ((@IdF SetCat) ↓C (@IdF SetCat))
  :=
  {|comma_left_ob := EmptyS
  ; comma_right_ob := EmptyS
  ; comma_arrow := id
  |}.

Program Definition MixedCommaOb
  : @Ob ((@IdF SetCat) ↓C (@IdF SetCat))
  :=
  {|comma_left_ob := EmptyS
  ; comma_right_ob := UnitS
  ; comma_arrow := comma_empty_to_unit
  |}.

Program Definition UnitCommaOb
  : @Ob ((@IdF SetCat) ↓C (@IdF SetCat))
  :=
  {|comma_left_ob := UnitS
  ; comma_right_ob := UnitS
  ; comma_arrow := id
  |}.

Program Definition comma_only_left_invertible
  : @Hom ((@IdF SetCat) ↓C (@IdF SetCat)) EmptyCommaOb MixedCommaOb
  :=
  {|CommaHom_commaSides :=
    {|comma_left := id
    ; comma_right := comma_empty_to_unit
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. intros x. destruct x. Qed.

Program Definition comma_only_right_invertible
  : @Hom ((@IdF SetCat) ↓C (@IdF SetCat)) MixedCommaOb UnitCommaOb
  :=
  {|CommaHom_commaSides :=
    {|comma_left := comma_empty_to_unit
    ; comma_right := id
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. intros x. destruct x. Qed.

Example comma_left_side_is_iso
  : @is_iso SetCat _ _ (comma_left comma_only_left_invertible).
Proof. exact (@iso_refl SetCat EmptyS).2. Defined.

Example comma_right_side_is_iso
  : @is_iso SetCat _ _ (comma_right comma_only_right_invertible).
Proof. exact (@iso_refl SetCat UnitS).2. Defined.

Definition comma_left_side_not_enough
  : ¬ @is_iso ((@IdF SetCat) ↓C (@IdF SetCat)) _ _
      comma_only_left_invertible.
Proof.
  intros inverse.
  exact ((snd (comma_iso_components comma_only_left_invertible inverse)).1 tt).
Defined.

Definition comma_right_side_not_enough
  : ¬ @is_iso ((@IdF SetCat) ↓C (@IdF SetCat)) _ _
      comma_only_right_invertible.
Proof.
  intros inverse.
  exact ((fst (comma_iso_components comma_only_right_invertible inverse)).1 tt).
Defined.
