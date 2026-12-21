From Stdlib Require Import Utf8.
From Minks Require Import all.
From MinksExamples Require Import Algebra.
From MinksTests Require Import Sections.

(** * Checks for the public commands

    Import a hierarchy from another file, extend one of its records, and
    verify that an incompatible component fails before declaring a record. *)

Minks.Struct ClientMonoid
  extends Algebra.Monoid.
Check ClientMonoidToMonoid : ClientMonoid → Algebra.Monoid.
Check (λ M : ClientMonoid, (M : Algebra.Magma)).

(** The generated ancestor view agrees with projection through the parent. *)

Example client_setoid_view (M : ClientMonoid)
  : ClientMonoidToSetC M = MonoidToSetC (ClientMonoidToMonoid M)
  := eq_refl.

(** The imported record's projection instances are available to clients. *)

Definition imported_assoc (M : Algebra.Monoid) (x y z : M)
  : (x * y) * z ≈ x * (y * z)
  := mul_assoc x y z.

(** Use the exported class as a mixin after importing its declaration.
    Its body can refer to the assembled class, and its type lists the
    equivalence, multiplication, associativity, point and unit laws separately. *)

Minks.Mixin HasCentralElement (A : Type)
  extends HasMonoid A, HasMagma A
  :=
  { central_element : A
  ; central_unit :
      @point _ (HasMonoid_hasPoint hasMonoid) ≈ point
  ; central_comm : ∀ x, central_element * x ≈ x * central_element
  }.

Check @HasCentralElement
  : ∀ (A : Type) (E : HasEquiv A) (M : @HasMagma A E),
      @IsSemigroup A E M → ∀ P : HasPoint A, @IsUnitAt A E M P → Type.

Minks.Struct MonoidByComponents
  over carrier : Type
  with  [chosenEquiv, chosenMagma, chosenAssoc, chosenPoint, chosenUnitLaw] : HasMonoid,
        central : HasCentralElement.

Check MonoidByComponents_central.

Fail Minks.Struct MonoidFromSemigroup
  extends Semigroup
  with  : HasMonoid.

(** Reject a shared multiplication with incompatible selected dependencies. *)

Fail Minks.Struct OtherMagma
  extends SetC
  with  hasOtherEquiv : HasEquiv [carrier],
        hasMagma : HasMagma [carrier, hasOtherEquiv].
Fail Check OtherMagma.

(** Only Minks declarations supply component metadata. *)

Class OrdinaryChoice (A : Type)
  :=
  { ordinary_choice : A }.

Fail Elpi minks.mixin OrdinaryChoice.
Fail Elpi minks.mixin.
Fail Minks.Struct UnregisteredChoice
  with  hasChoice : OrdinaryChoice.
Fail Minks.Struct ExplicitUnregisteredChoice
  with  hasChoice : OrdinaryChoice [carrier].
Fail Check ExplicitUnregisteredChoice.

Fail Minks.Struct Incomplete
  extends.
Fail Minks.Inspect bool.

(** Extend independent branches on one selected point and one equivalence. *)

Set Universe Polymorphism.

Minks.Mixin IsNamedPoint (A : Type) (x : A)
  extends HasEquiv A
  :=
  { named_point_refl : x ≈ x }.

Minks.Mixin IsLeftPoint (A : Type) (x y : A)
  extends HasPoint A, IsNamedPoint A x
  :=
  { left_point_refl : y ≈ y }.

Minks.Mixin IsRightPoint (A : Type) (x y : A)
  extends IsNamedPoint A x
  :=
  { right_point_refl : y ≈ y }.

Minks.Mixin IsBothPoints (A : Type) (x y z : A)
  extends IsLeftPoint A x y, IsRightPoint A x z
  :=
  { both_points_refl : x ≈ x }.

(** Check the order of the shared and branch-specific parameters. *)

Check @IsBothPoints
  : ∀ (A : Type) (x y z : A) (E : HasEquiv A)
      (N : @IsNamedPoint A x E) (P : HasPoint A)
      (L : @IsLeftPoint A x y P E N) (R : @IsRightPoint A x z E N), Type.

Fail Minks.Mixin MissingParentArgument (A : Type)
  extends HasEquiv
  :=
  { missing_parent_argument : True }.

Fail Minks.Mixin ConflictingPoints (A : Type) (x y z : A)
  extends IsNamedPoint A x, IsRightPoint A y z
  :=
  { conflicting_points : True }.

(** Keep the braces on the carrier and the index through two extensions. *)

Minks.Mixin HasSeed {A : Type}
  :=
  { seed : A }.

Minks.Mixin IsSeed {A : Type} {x : A}
  extends HasSeed (A := A)
  :=
  { seed_eq : seed = x }.

Minks.Mixin IsSeedAt {A : Type} {x : A} (y : A)
  extends IsSeed (A := A) (x := x)
  :=
  { seed_at : x = y }.

Fail Minks.Mixin MissingImplicitParentArgument {A : Type}
  extends HasSeed
  :=
  { missing_implicit_parent_argument : True }.

Minks.Mixin ExplicitParentApplication {A : Type} (x : A)
  extends @HasSeed A, @IsSeed A x
  :=
  { explicit_parent_application : True }.

Check @ExplicitParentApplication
  : ∀ (A : Type) (x : A) (S : @HasSeed A), @IsSeed A x S → Type.

Fail Minks.Mixin ExplicitWitness {A : Type} (x : A) (S : @HasSeed A)
  extends @IsSeed A x S
  := { extra_witness : True }.

Example inherited_implicit_parameters {A : Type} {x : A}
    (S : @HasSeed A) (I : @IsSeed A x S)
    (y : A) (P : IsSeedAt y)
  : @IsSeedAt A x y S I
  := P.

(** Pass different ordinary parameters to independent parents. *)

Minks.Mixin IndependentChoices (A B : Type)
  extends HasPoint A, HasEquiv B
  :=
  { independent_choice : True }.

Check @IndependentChoices
  : ∀ (A B : Type) (P : HasPoint A) (E : HasEquiv B), Type.

(** Sharing dependent arguments keeps their type before them. *)

Minks.Mixin HasIndexedPair (A : Type) (x y : A)
  :=
  { indexed_pair : (A * A)%type := (x, y) }.

Minks.Mixin HasDiagonalPoint (A : Type) (x : A)
  extends HasIndexedPair A x x
  :=
  { diagonal_point : A := x }.

Check @HasDiagonalPoint
  : ∀ (A : Type) (x : A), HasIndexedPair A x x → Type.

(** Use earlier component fields as ordinary arguments. *)

Minks.Mixin HasFlag
  :=
  { flag : bool }.

(** A qualified key selects its declaration even when another module
    uses the same spelling. Exported witnesses retain these identities. *)

Module FlagA.
Minks.Struct Single with sharedFlag : HasFlag exports SelectedFlag [].
End FlagA.
Module FlagB.
Minks.Struct Single with sharedFlag : HasFlag exports SelectedFlag [].
End FlagB.

Module FlagAlias := FlagA.
Minks.Mixin AliasedFlag
  extends FlagA.SelectedFlag, FlagAlias.SelectedFlag
  := { alias_law : True }.
Check @AliasedFlag : HasFlag → Prop.

(** Equal field names and class types in separate modules do not make
    one module's structure a packed base for the other's export. *)

Fail Minks.Struct WrongBase
  extends FlagB.Single
  with  extraFlag : HasFlag
  exports WrongBaseFields [FlagA.Single].

Fail Minks.Inspect sharedFlag.
Minks.Inspect FlagA.sharedFlag.
Minks.Inspect FlagB.sharedFlag.

Module ImportedFlags.
Import FlagA.
Minks.Struct Copy with sharedFlag : HasFlag.
Minks.Struct Joined extends Copy, FlagA.Single.
Check @MakeJoined : HasFlag → Joined.
Fail Minks.Struct Wrong (A : Type) with sharedFlag : HasPoint [A].
Import FlagB.
Minks.Inspect sharedFlag.
Elpi Query minks.inspect lp:{{
  coq.locate-all "sharedFlag" Found, key-reports "sharedFlag" Found Qualify Groups,
  Qualify = tt, Groups = [_, _],
  lookup-key "FlagA.sharedFlag" _ _ [A], lookup-key "FlagB.sharedFlag" _ _ [B],
  std.mem Groups (pr A _), std.mem Groups (pr B _).
}}.
Fail Minks.Struct Ambiguous with sharedFlag : HasFlag.
Minks.Struct Selected with FlagB.sharedFlag : HasFlag.
End ImportedFlags.

Module LocalFlag.
Minks.Struct First with sharedFlag : HasFlag.
Import FlagA FlagB.
Minks.Struct Second with sharedFlag : HasFlag.
Minks.Struct Joined extends First, Second.
Check @MakeJoined : HasFlag → Joined.
End LocalFlag.

Minks.Struct FlagCopy with FlagA.sharedFlag as copiedFlag : HasFlag.
Check copiedFlag : FlagCopy → HasFlag.
Fail Minks.Struct WrongFlagCopy (A : Type) with FlagA.sharedFlag : HasPoint [A].
Fail Minks.Struct UnknownFlag with FlagA.unknownFlag : HasFlag.

(** These distinct qualified keys would both introduce a parameter named
    [sharedFlag]. Qualification selects the keys; it does not rename them. *)

Fail Minks.Mixin BothModuleFlags
  extends FlagA.SelectedFlag, FlagB.SelectedFlag
  := { module_law : True }.

(** A functor application substitutes the class, the component key and
    the export layout together. Qualified access keeps its names scoped. *)

Module Type FlagIndex.
  Parameter item : Set.
End FlagIndex.
Module FlagFamily (X : FlagIndex).
  Minks.Mixin HasItem := { item_value : X.item }.
  Minks.Struct Items with selectedItem : HasItem exports ItemChoice [].
End FlagFamily.
Module BoolIndex <: FlagIndex.
  Definition item := bool.
End BoolIndex.
Module BoolItems := FlagFamily BoolIndex.
Minks.Mixin ReadsItem
  extends BoolItems.ItemChoice
  := { read_item : bool := BoolItems.item_value }.
Minks.Struct CopiedItems with : BoolItems.ItemChoice.
Minks.Inspect BoolItems.selectedItem.
Minks.Inspect BoolItems.Items.
Minks.Struct ExtendedItems
  extends BoolItems.Items.
Check @MakeExtendedItems : BoolItems.HasItem → ExtendedItems.
(** An alias and a child projection keep their originating key. Qualified
    reads must not conflate identically named keys or open either module. *)

Elpi Query minks.struct lp:{{
  coq.locate "copiedFlag" Copy,
  lookup-key "FlagA.sharedFlag" _ _ [A], lookup-key "FlagB.sharedFlag" _ _ [B],
  not (Copy = A), minks.same-key Copy A, not (minks.same-key Copy B),
  coq.locate "ExtendedItems_selectedItem" P,
  lookup-key "BoolItems.selectedItem" _ _ [Original],
  not (P = Original), projection-origin P Original.
}}.

Minks.Mixin ReadsOrdinaryItem
  extends BoolItems.HasItem
  := { ordinary_item : bool := BoolItems.item_value }.
Check @MakeCopiedItems : BoolItems.HasItem → CopiedItems.
Fail Check item_value.

(** A local key introduces a new choice, even when its class is inherited.
    A projection alias leaves the freshness check on the original key. *)

Module ProjectionNames.
Minks.Struct NamedFlag
  with  chosenFlag as parent_flag : HasFlag.

Minks.Inspect parent_flag.

Fail Minks.Struct RepeatedParent
  extends NamedFlag
  with  chosenFlag : HasFlag.

Fail Minks.Struct RenamedParent
  extends NamedFlag
  with  chosenFlag as child_flag : HasFlag.

Fail Minks.Struct RepeatedLocal
  with  chosenFlag as first_flag : HasFlag,
        chosenFlag as second_flag : HasFlag.

Minks.Struct AnotherFlag
  extends NamedFlag
  with  other as second_flag : HasFlag.

Example other_flag_computes (first second : HasFlag)
  : second_flag (MakeAnotherFlag first second) = second
  := eq_refl.
End ProjectionNames.

Minks.Mixin FlagPair (P Q : HasFlag)
  :=
  { flag_pair : bool * bool := (@flag P, @flag Q) }.

Minks.Struct OneFlag
  over carrier : Type
  with  hasFlag : HasFlag,
        hasPair : FlagPair.

Check OneFlag_hasPair
  : ∀ F : OneFlag, FlagPair (OneFlag_hasFlag F) (OneFlag_hasFlag F).

Minks.Struct TwoFlags
  over carrier : Type
  with  leftFlag : HasFlag,
        rightFlag : HasFlag
  exports HasTwoFlags,
          HasRightFlag [carrier, leftFlag].

Definition default_exported_flag (A : Type) (F : HasTwoFlags A)
  : HasFlag
  := ltac:(typeclasses eauto).

Example default_exported_flag_is_left (A : Type) (F : HasTwoFlags A)
  : default_exported_flag A F = HasTwoFlags_leftFlag F
  := eq_refl.

Fail Check (λ (A : Type) (F : HasTwoFlags A), (F : HasFlag)).

Check @HasRightFlag_rightFlag
  : ∀ (A : Type) (L : HasFlag), HasRightFlag A L → HasFlag.

Fail Minks.Struct UnknownExportKey
  extends TwoFlags
  exports HasUnknownKey [missingFlag].

Fail Minks.Struct AmbiguousFlags
  extends TwoFlags
  with  hasPair : FlagPair.

(** Header parameters can be supplied explicitly. An omitted list searches
    only fields, even if the header contains parameters of the required type. *)

Fail Minks.Struct MissingPairInputs (P Q : HasFlag)
  with  selectedPair : FlagPair.

Minks.Struct ExplicitPairInputs (P Q : HasFlag)
  with  selectedPair : FlagPair [P, Q].

(** Entries are processed in order, so a diagnostic names each candidate
    by the spelling current at the ambiguous entry, even if a later entry
    renames that field. *)

Elpi Query minks.struct lp:{{
  coq.locate "FlagPair" Ref, coq.env.global Ref Head,
  coq.locate "HasFlag" Flag, coq.env.global Flag FlagTy,
  @pi-decl `l` FlagTy l\ @pi-decl `r` FlagTy r\ sigma Cs Message\
  Cs = [comp [] "leftFlag" [] (some Flag) l FlagTy,
        comp [] "rightFlag" [] (some Flag) r FlagTy],
  selection-message "Ambiguous arguments for mixin: " Head Cs none [[l, r], [r, l]] Message,
  rex.split "\n" Message
    [_, "Expected arguments (in order): [P : HasFlag, Q : HasFlag]",
     "Available fields: [leftFlag, rightFlag]", _,
     "Matching lists: [leftFlag, rightFlag] or [rightFlag, leftFlag]", _].
}}.

Minks.Struct PairedFlags
  extends TwoFlags
  with  flagComparison : FlagPair [leftFlag, rightFlag]
  exports HasPairedFlags [carrier].

Check PairedFlags_flagComparison
  : ∀ F : PairedFlags, FlagPair (PairedFlags_leftFlag F) (PairedFlags_rightFlag F).

(** Reordering the two fields preserves their roles. Swapping the
    arguments of the previously registered pair changes its selection. *)

Minks.Struct ReorderedPair
  with  rightFlag : HasFlag,
        leftFlag : HasFlag,
        flagComparison : FlagPair [leftFlag, rightFlag].

(** Querying a reused projection gives the first owner and the actual
    Rocq type. Its two arguments still refer to the original key order. *)

Elpi Query minks.inspect lp:{{
  coq.locate "ReorderedPair_flagComparison" Projection,
  key-descriptor Projection (triple Owner (quadruple Key [] Direct Context) Ty),
  coq.locate "PairedFlags" (indt Owner), coq.locate "PairedFlags_flagComparison" Origin,
  Key = pr Origin "flagComparison",
  Direct = [pr _ "leftFlag", pr _ "rightFlag"], Context = Direct,
  Ty = prod _ _ (left\ prod _ _ (right\ app [Head,left,right])),
  coq.locate "FlagPair" Ref, coq.env.global Ref Head.
}}.

Fail Minks.Struct ReversedPair
  with  rightFlag : HasFlag,
        leftFlag : HasFlag,
        flagComparison : FlagPair [rightFlag, leftFlag].

(** Declaring either endpoint leaves the other export independent. *)

Fail Check HasPairedFlagsToHasRightFlag.

Minks.Struct LeftFlag
  over carrier : Type
  with  leftFlag : HasFlag
  exports HasLeftFlag.

Fail Check HasPairedFlagsToHasLeftFlag.

Minks.Struct SelectedFlag
  over carrier : Type
  with  selectedFlag : HasFlag
  exports HasSelectedFlag.

Fail Check HasPairedFlagsToHasSelectedFlag.

(** Keep distinct fields of the same class throughout expansion. *)

Minks.Mixin HasFlagComparison (A : Type)
  extends HasTwoFlags A
  :=
  { flags_agree :
      @flag (@HasTwoFlags_leftFlag A hasTwoFlags) =
      @flag (@HasTwoFlags_rightFlag A hasTwoFlags)
  }.

Check @HasFlagComparison : ∀ (A : Type) (L R : HasFlag), Type.

Minks.Struct TwoFlagsByExport
  over carrier : Type
  with  as [left_choice, right_choice] : HasTwoFlags.

Example exported_flags_remain_distinct
  : let F := MakeTwoFlagsByExport bool {| flag := true |} {| flag := false |} in
    @flag (left_choice F) = true ∧ @flag (right_choice F) = false
  := conj eq_refl eq_refl.

Minks.Struct OtherTwoFlags
  over carrier : Type
  with  firstFlag : HasFlag,
        secondFlag : HasFlag.

Minks.Struct FourFlags
  extends OtherTwoFlags
  with  : HasTwoFlags.

Fail Minks.Struct DuplicateFlagBinding
  extends OtherTwoFlags
  with  [firstFlag, thirdFlag] : HasTwoFlags.
Fail Minks.Struct ShortFlagBinding
  over carrier : Type
  with  [onlyFlag] : HasTwoFlags.
Fail Minks.Struct ShortFlagAliases
  over carrier : Type
  with  [a, b] as [only_projection] : HasTwoFlags.

(** Omitted fixed inputs see the public keys at the entry. A later
    rename preserves the earlier choice and cannot resolve an ambiguity. *)

Minks.Struct RenameAfterBatch
  extends TwoFlags
  with  [extra] : HasRightFlag, leftFlag as originalLeft.
Fail Minks.Struct PrematurePreference
  extends OtherTwoFlags
  with  [extra] : HasRightFlag, firstFlag as leftFlag.

Minks.Struct RightFlagByExport
  extends OtherTwoFlags
  with  [thirdFlag] as [third_choice] : HasRightFlag [carrier, secondFlag].

Example selected_third_flag (A : Type) (L R T : HasFlag)
  : third_choice (MakeRightFlagByExport A L R T) = T
  := eq_refl.

(** Inspect an imported component key and the declarations that use keys. *)

Minks.Inspect hasMagma.
Minks.Inspect HasRightFlag.
Minks.Inspect RightFlagByExport.

(** Discover a proper structural view once both records exist. *)

Minks.Struct EarlierPointed
  over carrier : Type
  with  chosenPoint : HasPoint,
        chosenEquiv : HasEquiv.

Minks.Struct LaterPoint
  over carrier : Type
  with  chosenPoint : HasPoint.

Example earlier_view_preserves_point (S : EarlierPointed)
  : LaterPoint_chosenPoint (EarlierPointedToLaterPoint S)
    = EarlierPointed_chosenPoint S
  := eq_refl.

Minks.Struct LaterPointed
  over carrier : Type
  with  chosenPoint : HasPoint,
        secondEquiv : HasEquiv
  exports EquivOnLaterPoint [LaterPoint].

(** A structurally matched base has an explicit extraction. *)

Check LaterPointedToEquivOnLaterPoint
  : ∀ S : LaterPointed, EquivOnLaterPoint (LaterPointedToLaterPoint S).

Definition inferred_on_structural_base (S : LaterPointed)
  : EquivOnLaterPoint (LaterPointedToLaterPoint S)
  := _.
Example assembled_equiv (S : LaterPointed)
  : EquivOnLaterPoint_secondEquiv (inferred_on_structural_base S)
    = LaterPointed_secondEquiv S
  := eq_refl.

Section ExplicitExtraction.
#[local] Remove Hints MakeEquivOnLaterPoint : typeclass_instances.
Fail Definition extracted_on_structural_base (S : LaterPointed)
  : EquivOnLaterPoint (LaterPointedToLaterPoint S)
  := _.

End ExplicitExtraction.

Example later_view_preserves_point (S : LaterPointed)
  : LaterPoint_chosenPoint (LaterPointedToLaterPoint S)
    = LaterPointed_chosenPoint S
  := eq_refl.

Example earlier_projection (S : EarlierPointed)
  : (S : LaterPoint) = EarlierPointedToLaterPoint S
  := eq_refl.
Fail Check LaterPointToEarlierPointed.

(** The imported mixin still exposes the implicit carrier generalized by Rocq. *)

Minks.Mixin ImportedChoice (B : Type) (x : B)
  extends Sections.HasAgain (A := B) x
  := { imported_choice : B }.

Section ImportedFamily.
Context (D : Type).
Minks.Struct ImportedLabel
  extends Sections.FurtherLabel D.
End ImportedFamily.

Example imported_label_view (D : Type) (P : ImportedLabel D)
  : ImportedLabelToLabelledPoint D P =
      FurtherLabelToLabelledPoint D (ImportedLabelToFurtherLabel D P)
  := eq_refl.

(** Both kinds of class binders remain ordinary inputs. A parent can take a
    registered mixin as an ordinary argument and also supply inherited witnesses. *)

Module ClassParameters.
Minks.Mixin Marked (A : Type) := { mark : A }.
Minks.Mixin Selected {A : Type} `{P : !Marked A}
  := { uses_selection : mark = @mark A P }.

Minks.Mixin More (A : Type) `(P : !Marked A)
  extends @Selected A P
  := { uses_parent : mark = @mark A P }.

Check @More : ∀ (A : Type) (P : Marked A), @Selected A P → Type.
Check (λ (A : Type) (P : Marked A) (S : @Selected A P) (m : More A P), m)
  : ∀ A P (S : @Selected A P), @More A P S → @More A P S.

Minks.Struct Choices {A : Type} `{P : !Marked A}
  with  selected : Selected [A, P].
Minks.Struct MoreChoices (A : Type) `(P : !Marked A)
  extends @Choices A P.
Check @MoreChoicesToChoices : ∀ A P, MoreChoices A P → @Choices A P.
Example chosen_reduces (A : Type) (P : Marked A) (S : @Selected A P)
  : @Choices_selected A P (@MoreChoicesToChoices A P (@MakeMoreChoices A P S)) = S
  := eq_refl.

(** Rocq generalizes the free index and names the anonymous instance. Both
    ordinary inputs are available when the declaration is used as a parent. *)

Class Indexed (A : Type) := { index_value : A }.
Generalizable Variables X.
Minks.Mixin FromClass `{!Indexed X}
  := { observed : X := index_value }.
Minks.Mixin FromParent (A : Type) (P : Indexed A)
  extends @FromClass A P
  := { observed_again : observed = @index_value A P }.
Minks.Struct FromClassStruct `{!Indexed X}
  over indexedType : Type.
Minks.Struct FromClassChild (A : Type) (P : Indexed A)
  extends @FromClassStruct A P.
Check @FromClassChildToFromClassStruct
  : ∀ A P, FromClassChild A P → @FromClassStruct A P.
Fail Minks.Struct MissingClassArgument (A : Type)
  extends @FromClassStruct A.

Definition Box {A : Type} (x : A) := A.
Minks.Struct PackedBox {A : Type} (x : A)
  over box : @Box A x
  exports BoxContents [].
Check @MakePackedBox : ∀ A (x : A), Box x → @PackedBox A x.
End ClassParameters.
