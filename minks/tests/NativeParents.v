From Stdlib Require Import Utf8.
From Minks Require Import all.

(** * Layouts contributed by direct parents *)

Set Universe Polymorphism.

Minks.Struct Empty.
Check MakeEmpty : Empty.
Fail Check Empty_carrier.

Minks.Mixin HasTag
  := { tag : bool }.

Minks.Struct Tagged
  extends Empty
  with  tagValue : HasTag
  exports TagInterface.

Check MakeTagged : HasTag → Tagged.
Check MakeTagInterface : HasTag → TagInterface.
Check TaggedOfEmpty : Empty → HasTag → Tagged.

Example tag_round_trip (t : HasTag)
  : Tagged_tagValue (TaggedOfTagInterface (TaggedToTagInterface (MakeTagged t))) = t
  := eq_refl.

Fail Minks.Struct UnregisteredSort extends Type.
Minks.Struct Sorted
  over carrier : Type.

Minks.Inspect Sorted.
Fail Check TypeCarrier.
Minks.Struct AnotherSort
  over carrier : Type.
Minks.Struct SharedSort
  extends Sorted, AnotherSort.
Check MakeSharedSort : Type → SharedSort.

Example shared_base (A : Type)
  : SharedSortToAnotherSort (SharedSortOfSorted (MakeSorted A)) = MakeAnotherSort A
  := eq_refl.

Example base_coercion (S : Sorted)
  : (S : Type) = Sorted_carrier S
  := eq_refl.

(** A whole base can itself be a primitive projection. *)

Minks.Struct Element (S : Sorted)
  over element : Sorted_carrier S.
Minks.Inspect Element.
Check ElementToSorted_carrier : ∀ S : Sorted, Element S → S.

Example element_coercion (S : Sorted) (x : S)
  : (MakeElement S x : S) = x
  := eq_refl.

(** Inheritance and inspection must reject incomplete field identities.
    The synthetic signature exists only within its query. *)

Module IncompleteMetadata.
Record Raw := PackRaw { raw : Type }.

Fail Elpi Query minks.struct lp:{{
  coq.locate "Raw" (indt I), coq.env.global (indt I) Ty,
  declared (indt I) (packed [] [field-names "raw" []] [] []) =>
    parent-instance I Ty => merge-parents [I] [] [] (_\_\ true).
}}.

Fail Elpi Query minks.inspect lp:{{
  coq.locate "Raw" (indt I),
  declared (indt I) (packed [] [field-names "raw" []] [] []) =>
    inspect "Raw" (indt I).
}}.
End IncompleteMetadata.

(** Only registered parents can be flattened. A rejected declaration
    cannot reserve a key, and whole bases need no auxiliary record. *)

Record Fresh := MakeFresh {}.
Fail Minks.Struct BadChild
  over fresh : Fresh
  with  tag : HasTag [missing].
Fail Minks.Inspect fresh.
Fail Minks.Struct NativeParent extends Fresh.
Minks.Struct GoodChild
  over fresh : Fresh.
Check GoodChildToFresh : GoodChild → Fresh.
Fail Check FreshCarrier.

Module OccupiedName.
Record Native := MakeNative {}.
Definition NativeCarrier := bool.
Minks.Struct GoodName
  over value : Native.
Check GoodNameToNative : GoodName → Native.
End OccupiedName.

Fail Minks.Struct TaggedSort
  extends Sorted
  with  carrier : HasTag.

(** The sort field occupies its inherited position in the constructor. *)

Minks.Struct EmptySort
  extends Empty, Sorted.

Check MakeEmptySort : Type → EmptySort.

Minks.Struct Labelled
  with  label : HasTag.

Minks.Struct LabelledSort
  extends Labelled, Sorted
  exports WholeLabelledSort [].
Check MakeLabelledSort : HasTag → Type → LabelledSort.
Check MakeWholeLabelledSort : HasTag → Type → WholeLabelledSort.

Minks.Struct InheritedLabelledSort
  extends LabelledSort
  exports AllParentFields [].

(** Every spelling of a fully fixed selection is rejected. *)

Fail Minks.Struct NoInheritedRemainder
  extends LabelledSort
  exports FixedParentFields.
Fail Minks.Struct NoSelectedRemainder
  extends LabelledSort
  exports FixedBoth [label, carrier].
Fail Minks.Struct NoSelfRemainder (unused : Type)
  extends LabelledSort
  exports FixedSelf [NoSelfRemainder].
Fail Check NoSelfRemainder.
Fail Minks.Struct NoEmptyRemainder exports EmptyFields [].

Check MakeAllParentFields : HasTag → Type → AllParentFields.

Fail Definition unindexed_extraction (s : InheritedLabelledSort)
  : AllParentFields
  := _.

Minks.Struct Reassembled
  with  : WholeLabelledSort.
Check MakeReassembled : HasTag → Type → Reassembled.

Minks.Mixin WithDefault
  extends WholeLabelledSort
  :=
  { default_value : carrier }.

Check @WithDefault : HasTag → Type → Type.

Example empty_sort_round_trip (A : Type)
  : (MakeEmptySort A : Type) = A
  := eq_refl.

(** Reuse a native family with the same section arguments after discharge. *)

Record MapBetween (A B : Type)
  := MakeMapBetween { apply_map : A → B }.
Arguments apply_map {A B}.
Coercion apply_map : MapBetween >-> Funclass.

Section NativeFamily.
Context (A B : Type).

Minks.Struct EndoMap
  over endomap : MapBetween A A.

Minks.Struct PackedMap
  over mapping : MapBetween A B
  exports AnyMap [].

Minks.Mixin TracksMap
  extends AnyMap
  :=
  { map_input : A
  ; map_output : B := mapping map_input
  }.

End NativeFamily.

Check MakeEndoMap : ∀ A, MapBetween A A → EndoMap A.
Fail Check MapBetweenCarrier.
Check @PackedMapToMapBetween : ∀ A B, PackedMap A B → MapBetween A B.

Section InheritedFamily.
Context (X Y : Type).

Minks.Struct ChildMap
  extends PackedMap X Y.

Fail Minks.Struct WrongMap
  extends PackedMap X Y, PackedMap Y X.

Example child_map_computes (f : MapBetween X Y) (x : X)
  : (MakeChildMap f) x = f x
  := eq_refl.

End InheritedFamily.

Minks.Inspect ChildMap.

(** ** Declaring map families with ordinary header parameters

    Fix a source point. Both presentations store the same map and a chosen
    target point with its preservation law. The law is relative to the map. *)

Module MapHeaders.
Minks.Mixin MapsPoint (A B : Type) (a : A) (f : MapBetween A B)
  :=
  { image_point : B
  ; preserves_point : f a = image_point }.

Section PointedMaps.
Context {A : Type} (B : Type) (a : A).

Minks.Struct SectionMap
  extends PackedMap A B
  with  law : MapsPoint [A, B, a, mapping]
  exports SectionLaw [PackedMap].
End PointedMaps.

Minks.Struct HeaderMap {A : Type} (B : Type) (a : A)
  extends PackedMap A B
  with  law : MapsPoint [A, B, a, mapping]
  exports HeaderLaw [PackedMap].

(** The implicit source type is inferred in constructors, views, packers
    and exports. Each projection computes on the supplied witnesses. *)

Section CompareMaps.
Context {A : Type} (B : Type) (a : A)
  (f : MapBetween A B) (w : MapsPoint A B a f).

Example same_parent
  : HeaderMapToPackedMap (A := A) B a (MakeHeaderMap B a f w)
    = SectionMapToPackedMap B a (MakeSectionMap B a f w)
  := eq_refl.

Example same_exported_law (p : PackedMap A B)
    (v : MapsPoint A B a (PackedMapToMapBetween A B p))
  : HeaderLaw_law B a (HeaderMapToHeaderLaw B a (HeaderMapOfPackedMap B a p v))
    = SectionLaw_law B a (SectionMapToSectionLaw B a (SectionMapOfPackedMap B a p v))
  := eq_refl.

Example same_reassembled_map
  : HeaderMapToMapBetween B a
      (HeaderMapOfHeaderLaw B a (MakePackedMap A B f)
        (MakeHeaderLaw B a (MakePackedMap A B f) w))
    = SectionMapToMapBetween B a
      (SectionMapOfSectionLaw B a (MakePackedMap A B f)
        (MakeSectionLaw B a (MakePackedMap A B f) w))
  := eq_refl.
End CompareMaps.

(** Both header styles allow an inferred interface or a positional
    witness. A supplied witness overrides the one in scope. *)

Section RelativeArguments.
Context {A : Type} (B : Type) (a : A) (p : PackedMap A B).

Fail Definition missing_law : HeaderMap B a := HeaderMapOfHeaderLaw B a p.

Context (h : HeaderLaw B a p) (s : SectionLaw B a p).

Example inferred_header
  : HeaderMapOfHeaderLaw B a p = HeaderMapOfHeaderLaw B a p h
  := eq_refl.
Example inferred_section
  : SectionMapOfSectionLaw B a p = SectionMapOfSectionLaw B a p s
  := eq_refl.
Example positional_law (other : HeaderLaw B a p)
  : HeaderMap_law B a (HeaderMapOfHeaderLaw B a p other)
    = HeaderLaw_law B a other
  := eq_refl.
End RelativeArguments.

(** Infer the unknown map from a pack, both for a checked header and after
    Section discharge. The selected law depends on that very map. *)

Section SelectedMaps.
Context {A : Type} (B : Type) (a : A).

Definition selected_header (p : HeaderMap B a) : {g : MapBetween A B & MapsPoint A B a g}
  := existT (MapsPoint A B a) _ _.
Example selected_header_law (p : HeaderMap B a)
  : selected_header p = existT _ (HeaderMapToMapBetween B a p) (HeaderMap_law B a p)
  := eq_refl.

Definition selected_section (p : SectionMap B a) : {g : MapBetween A B & MapsPoint A B a g}
  := existT (MapsPoint A B a) _ _.
Example selected_section_law (p : SectionMap B a)
  : selected_section p = existT _ (SectionMapToMapBetween B a p) (SectionMap_law B a p)
  := eq_refl.
End SelectedMaps.

(** A parent takes its implicit source by name. Failed declarations leave
    the ambient section usable; its endpoint is discharged before the
    child's own source and point. *)

Section AtTarget.
Variable T : Type.

Fail Minks.Struct Inherited (T : Type).
Fail Minks.Struct Inherited (X X : Type).
Fail Minks.Struct Inherited {X : Type} (x : X)
  extends HeaderMap T x.
Fail Minks.Struct Inherited {X : Type} (x : X)
  extends HeaderMap (A := X) (A := X) T x.

Minks.Struct Inherited {X : Type} (x : X)
  extends HeaderMap T x (A := X).
End AtTarget.

Check @InheritedToHeaderMap
  : ∀ T X (x : X), Inherited T x → HeaderMap T x.

(** A parent can take the underlying types of two bundled endpoints.
    Its ancestor views retain the projections from those same endpoints. *)

Record PointedType := { underlying :> Type; basepoint : underlying }.

Minks.Struct OnPointedTypes (P Q : PointedType) (x : P)
  extends HeaderMap (A := P) Q x.

Example underlying_map (P Q : PointedType) (x : P) (f : OnPointedTypes P Q x)
  : OnPointedTypesToMapBetween P Q x f
    = HeaderMapToMapBetween Q x (OnPointedTypesToHeaderMap P Q x f)
  := eq_refl.

(** Rocq also inserts ordinary coercion functions in parent arguments. *)

Record Label := { label_type : Type }.
Definition labelled_values (L : Label)
  := option (label_type L).
Coercion labelled_values : Label >-> Sortclass.

Minks.Struct LabelMap (P Q : Label)
  over labelledMap : MapBetween P Q.
Minks.Struct LabelEndo (P : Label)
  extends LabelMap P P.
Check LabelEndoToMapBetween : ∀ P, LabelEndo P → MapBetween P P.

(** Expanding this relative export in a mixin or a structure preserves
    the coercion on the index of its choice field. *)

Minks.Mixin HasChoice (A : Type)
  := { choice : A }.

Minks.Struct Chosen (A : Type)
  with  familyChoice : HasChoice [A].
Minks.Struct LabelChoice (L : Label)
  extends Chosen L
  exports ChoiceAt [].

Minks.Mixin MarkChoice (L : Label)
  extends ChoiceAt L
  := { marked : bool }.

Minks.Struct MarkedChoice (L : Label)
  extends LabelChoice L
  with  mark : MarkChoice [L, familyChoice].
Check @MakeMarkedChoice
  : ∀ (L : Label) (p : HasChoice L), @MarkChoice L p → MarkedChoice L.

Fail Minks.Struct ReuseAtLabel (L : Label)
  with  : ChoiceAt [L].

Minks.Struct SameChoice (L : Label)
  with  [labelChoice] : ChoiceAt [L].
Check MakeSameChoice : ∀ L : Label, HasChoice L → SameChoice L.

(** A declared index survives even when no field uses it. *)

Minks.Struct Phantom (Unused : Type)
  extends Sorted
  exports PhantomFields [].
Check MakePhantom : ∀ A : Type, Type → Phantom A.
Check PhantomOfPhantomFields : ∀ A : Type, PhantomFields → Phantom A.

Minks.Struct Indexed {A : Type}
  extends Phantom A.
Fail Minks.Struct IncompatibleIndices (A B : Type)
  extends Indexed (A := A), Phantom B.
End MapHeaders.

(** Discovery aligns independently declared fields with the same contextual
    key. A different parameter telescope or a different selection needs a
    fresh key. *)

Module IndexedViews.
Minks.Mixin HasMap (A B : Type)
  := { chosen_map : A → B }.

Minks.Struct Maps (X Y : Type)
  with  map : HasMap [X, Y].

Fail Minks.Struct SwappedMaps (B A : Type)
  with  map : HasMap [A, B].
Fail Minks.Struct DiagonalMaps (X : Type)
  with  map : HasMap [X, X].
Fail Minks.Struct PhantomMaps (X Y Unused : Type)
  with  map : HasMap [X, Y].

Minks.Struct TaggedMaps (A B : Type)
  with  map : HasMap [A, B],
        mapTag : HasTag.

Check TaggedMapsToMaps : ∀ A B, TaggedMaps A B → Maps A B.

Minks.Struct LaterMaps (P Q : Type)
  with  map : HasMap [P, Q].

Example discovered_map (A B : Type) (m : TaggedMaps A B)
  : LaterMaps_map A B (TaggedMapsToLaterMaps A B m) = TaggedMaps_map A B m
  := eq_refl.
(** Independent views follow a renamed identity. A freshly declared key
    with the same public spelling still denotes its own component. *)

Minks.Struct RenamedMaps (X Y : Type)
  extends TaggedMaps X Y
  with  map as otherMap.

Example renamed_view (X Y : Type) (m : RenamedMaps X Y)
  : LaterMaps_map X Y (RenamedMapsToLaterMaps X Y m) = RenamedMaps_otherMap X Y m
  := eq_refl.

Minks.Struct IndependentMaps (X Y : Type)
  with  otherMap : HasMap [X, Y].
Fail Check RenamedMapsToIndependentMaps.
End IndexedViews.

(** Both bases choose the same key at convertible types. The child stores
    one field, including when a packer starts from the other spelling. *)

Module NativeAliases.
Record Object := MkObject {}.
Definition ObjectAlias := Object.
Minks.Struct Objects over object : Object.
Minks.Struct Aliases over object : ObjectAlias.
Minks.Struct Together extends Objects, Aliases.
Check MakeTogether : Object → Together.
Example from_alias (x : Aliases)
  : TogetherToObjects (TogetherOfAliases x) = MakeObjects (AliasesToObjectAlias x)
  := eq_refl.
End NativeAliases.

(** A polymorphic alias with a binder keeps its native head when Minks
    reads its universes. Both parent paths store the same indexed box. *)

Module NativeFamilyAlias.
Record Box (A : Type) := MakeBox { value : A }.
Definition BoxAlias (A : Type) := Box A.

Minks.Struct Boxes (A : Type) over box : Box A.
Minks.Struct Aliases (A : Type) over box : BoxAlias A.
Fail Minks.Struct Swapped (A B : Type) over box : BoxAlias B.
Minks.Struct Independent (A : Type) over otherBox : BoxAlias A.
Minks.Struct Separate (A : Type)
  extends Boxes A, Independent A.
Check MakeSeparate : ∀ A : Type, Box A → BoxAlias A → Separate A.
Example separate_boxes (A : Type) (x y : Box A)
  : Separate_otherBox A (MakeSeparate A x y) = y
  := eq_refl.

Minks.Struct Together (A : Type) extends Boxes A, Aliases A.

Check MakeTogether : ∀ A : Type, Box A → Together A.

Example from_alias (A : Type) (x : Aliases A)
  : TogetherToBoxes A (TogetherOfAliases A x)
    = MakeBoxes A (AliasesToBoxAlias A x)
  := eq_refl.

(** Renaming the merged field must preserve both native ancestor paths.
    The two parent slots have a single origin. *)
Minks.Struct NamedTogether (A : Type) extends Together A with box as chosen.

Example both_native_paths (A : Type) (x : NamedTogether A)
  : BoxesToBox A (NamedTogetherToBoxes A x)
    = AliasesToBoxAlias A (NamedTogetherToAliases A x)
  := eq_refl.

Fail Minks.Struct Different (A B : Type) extends Boxes A, Aliases B.
End NativeFamilyAlias.

Module MetadataOnly.
Minks.Struct Phantom (A : Type).

Section Family.
Context (Index : Type).
Minks.Struct ViaParent extends Phantom Index.
Minks.Struct ViaAncestor extends ViaParent.
End Family.

(** The empty record retains its index through an anonymous parent definition.
    The public view is a separate function. *)

Elpi Query minks.struct lp:{{
  coq.locate "ViaParent" (indt I), coq.locate "ViaParentToPhantom" (const P),
  coq.env.projections I [none], minks.stored-projections I [],
  not (coq.env.projection? P _).
}}.
Minks.Struct Twice (I : Type)
  extends Phantom I, Phantom I.
Check MakeTwice : ∀ I, Twice I.
Check MakeViaParent : ∀ A, ViaParent A.
Check ViaParent : Type → Type.
Check ViaAncestor : Type → Type.
Check ViaParentToPhantom : ∀ A, ViaParent A → Phantom A.
End MetadataOnly.

(** Computed projections have an owner but do not occupy a constructor slot. *)
Module StoredSlotIndex.
Record Mixed := { first : nat; calculated := S first; last : nat }.
Elpi Query minks.struct lp:{{
  coq.locate "Mixed" (indt I), coq.locate "last" Last, coq.locate "calculated" Computed,
  minks.stored-slot Last (pr I 1), not (minks.stored-slot Computed _),
  not (minks.local-entry Last _).
}}.
End StoredSlotIndex.
