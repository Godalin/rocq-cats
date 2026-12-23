From Cats Require Import
  Cat.Homotopy.Core
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Category Require Import
  Core
  Terminal
  Product.
From Cats Require Import Data.Bool.Group.
From CatsTests.algebra Require Import
  GroupExtensions.

(** * Selected Cylinder Maps and Endpoint Witnesses

    The existing Boolean Type-valued equality fixture permits different
    native maps and endpoint-law tokens on the same fixed boundaries. *)

Program Definition TokenInterval
  : Interval SetCat
  :=
  {|interval_object := BoolS
  ; interval_point b := MakeFunS_resp {|resp_func _ := b|}
  |}.
Next Obligation. intros x y H. reflexivity. Qed.

Program Definition ZeroMap
  : UnitS →r TokenS
  := MakeFunS_resp
    {|resp_func _ := false
    ; resp_proper _ _ _ := true
    |}.

Program Definition VaryingMap (e : bool)
  : CylinderF TokenInterval UnitS →r TokenS
  := MakeFunS_resp
    {|resp_func p := xorb e (snd p)
    ; resp_proper _ _ _ := true
    |}.

Program Definition TokenEndpoints (e t : bool)
  : IsHomotopy TokenInterval ZeroMap ZeroMap (VaryingMap e)
  :=
  {|homotopy_endpoint b x := if b then negb t else t
  |}.

Definition FirstHomotopy
  : Homotopy TokenInterval ZeroMap ZeroMap
  := MakeHomotopy (VaryingMap false) (TokenEndpoints false false).

Definition OtherLawsHomotopy
  : Homotopy TokenInterval ZeroMap ZeroMap
  := MakeHomotopy (VaryingMap false) (TokenEndpoints false true).

Definition OtherMapHomotopy
  : Homotopy TokenInterval ZeroMap ZeroMap
  := MakeHomotopy (VaryingMap true) (TokenEndpoints true true).

Definition CompetingEndpoints
  : IsHomotopy TokenInterval ZeroMap ZeroMap (VaryingMap false)
  := TokenEndpoints false true.

Section CompetingLaws.
Local Existing Instance CompetingEndpoints.

Example map_recovered
  : HomotopyToHom FirstHomotopy = VaryingMap false
  := eq_refl.

Example component_recovered
  : Homotopy_isHomotopy FirstHomotopy = TokenEndpoints false false
  := eq_refl.

Example both_time_values_retained
  : (HomotopyToHom FirstHomotopy (tt, false),
      HomotopyToHom FirstHomotopy (tt, true),
      HomotopyToHom OtherMapHomotopy (tt, false),
      HomotopyToHom OtherMapHomotopy (tt, true)) = (false, true, true, false)
  := eq_refl.

Example endpoint_tokens_retained
  : (homotopy_endpoint FirstHomotopy false tt,
      homotopy_endpoint OtherLawsHomotopy false tt) = (false, true)
  := eq_refl.

Example endpoint_views_agree
  : homotopy_endpoint FirstHomotopy true tt =
      homotopy_endpoint (Homotopy_isHomotopy FirstHomotopy) true tt
  := eq_refl.

End CompetingLaws.

(** Witness comparison uses only map equality, retaining distinct laws. *)

Definition equal_maps_different_laws
  : HomotopyEq FirstHomotopy OtherLawsHomotopy
  := λ x, true.

Fail Definition native_endpoint_tokens_equal
  : homotopy_endpoint FirstHomotopy false tt =
      homotopy_endpoint OtherLawsHomotopy false tt
  := eq_refl.

Fail Definition native_maps_equal
  : HomotopyToHom FirstHomotopy (tt, false) =
      HomotopyToHom OtherMapHomotopy (tt, false)
  := eq_refl.

Fail Check homotopy_map.
Fail Check Build_Homotopy.

(** ** Fixed-Map Laws at Independent Sizes

    Both hom-carrier/equality orders permit fixed-map endpoint clients and
    complete bundles, without adding hypotheses about respectful maps. *)

Section LowerEquality.
Universes e h o l.
Constraint e < h, h < o, o < l.
Context (C : Cat@{o h e l l}) (TC : HasTerminal C) (PC : HasProduct C).
Local Existing Instance TC.
Local Existing Instance PC.
Context (I : Interval C) {X Y : C} (f g : Hom X Y)
    (hmap : Hom (CylinderF I X) Y) (L : IsHomotopy I f g hmap).

Definition lower_endpoint_laws
  : Type@{e}
  := IsHomotopy I f g hmap.

Definition lower_equality_pack
  : Homotopy I f g
  := MakeHomotopy hmap L.

Example lower_map_recovery
  : HomotopyToHom lower_equality_pack = hmap
  := eq_refl.

Definition lower_fixed_map_endpoint (b : bool)
  : hmap ∘ CylinderEndpointN I b X ≈ if b then g else f
  := homotopy_endpoint L b.

End LowerEquality.

Section HigherEquality.
Universes h e o l.
Constraint h < e, e < o, o < l.
Context (C : Cat@{o h e l l}) (TC : HasTerminal C) (PC : HasProduct C).
Local Existing Instance TC.
Local Existing Instance PC.
Context (I : Interval C) {X Y : C} (f g : Hom X Y)
    (hmap : Hom (CylinderF I X) Y) (L : IsHomotopy I f g hmap).

Definition higher_endpoint_laws
  : Type@{e}
  := IsHomotopy I f g hmap.

Definition higher_equality_pack
  : Homotopy I f g
  := MakeHomotopy hmap L.

Example higher_map_recovery
  : HomotopyToHom higher_equality_pack = hmap
  := eq_refl.

Definition higher_fixed_map_endpoint (b : bool)
  : hmap ∘ CylinderEndpointN I b X ≈ if b then g else f
  := homotopy_endpoint L b.

End HigherEquality.


(** ** Actual Rewriting and Explicit Witnesses

    Endpoint laws remain supplied data. Existing respectful operations
    rewrite through fixed-boundary witness equality without extra fields. *)

Section Rewriting.
Context {C : Cat} `{TC : !HasTerminal C} `{PC : !HasProduct C}
    (I : Interval C) {X Y Z : C} {f g : Hom X Y} (a : Hom Y Z)
    (H K : Homotopy I f g) (E : HomotopyEq H K).

Example postcomposition_rewriting
  : HomotopyEq (PostHomotopy a H) (PostHomotopy a K).
Proof. rewrite E. reflexivity. Qed.

End Rewriting.

Section NoDefaultLaws.
Context {C : Cat} `{TC : !HasTerminal C} `{PC : !HasProduct C}
    (I : Interval C) {X Y : C} (f g : Hom X Y)
    (hmap : Hom (CylinderF I X) Y).

Fail Definition unchosen_endpoint_laws
  : IsHomotopy I f g hmap
  := ltac:(typeclasses eauto).

End NoDefaultLaws.
