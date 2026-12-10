From Stdlib Require Import Utf8.
From Minks Require Import all.
From MinksExamples Require Import Algebra.
From MinksTests Require Import Commands.

(** * Witness sharing across all parents

    The ordinary parent contributes an unkeyed [HasFlag]. The virtual
    parent contributes two occurrences of the same class with distinct keys. *)

(** A shared binder still waits for its dependencies. Ties keep input
    order, and references to the declaration header are already available. *)

Elpi Query minks.mixin lp:{{
  minks.order-witnesses
    [pr "late" (pr tt ["base"]), pr "base" (pr ff ["header"]),
     pr "other" (pr ff []), pr "shared" (pr tt [])] Order,
  Order = ["shared", "base", "late", "other"].
}}.

Elpi Query minks.mixin lp:{{
  not (minks.order-witnesses
    [pr "a" (pr ff ["b"]), pr "b" (pr tt ["a"])] _).
}}.

Minks.Struct KeyedFlags
  extends TwoFlags
  exports BothFlags [carrier].

(** Expanding the export introduces parameters named by its component
    keys. Do not silently rename a key to avoid a header binder. *)

Fail Minks.Mixin FlagNameClash (leftFlag : Type)
  extends BothFlags leftFlag
  := { clashing_law : True }.

Minks.Mixin FlagNames (A : Type)
  extends BothFlags A
  := { ordered_flags : bool * bool := (@flag leftFlag, @flag rightFlag) }.

Fail Minks.Mixin PlainFirst (A : Type)
  extends HasFlag, BothFlags A
  := { plain_first_law : True }.

Fail Minks.Mixin KeyedFirst (A : Type)
  extends BothFlags A, HasFlag
  := { keyed_first_law : True }.

(** Only the right flag supports the exported diagonal pair. Choosing the
    left flag would satisfy the bare flag alone, but not the pair. *)

Minks.Struct RightDiagonal
  extends TwoFlags
  with rightPair : FlagPair [rightFlag, rightFlag]
  exports HasRightDiagonal [carrier].

Minks.Mixin SelectedRight (A : Type)
  extends HasFlag, FlagPair hasFlag hasFlag, HasRightDiagonal A
  := { selected_flag : bool := @flag hasFlag }.

Example selected_right_computes (A : Type) (r l : HasFlag) (d : FlagPair r r)
    (w : @SelectedRight A r d l)
  : @selected_flag A r d l w = @flag r
  := eq_refl.

Minks.Mixin NeedsDiagonal
  extends HasFlag, FlagPair hasFlag hasFlag
  := { diagonal_law : True }.

Minks.Mixin SelectedRightReversed (A : Type)
  extends HasRightDiagonal A, NeedsDiagonal
  := { reversed_law : True }.

Check @SelectedRightReversed : ∀ (A : Type) (r : HasFlag) (d : FlagPair r r)
  (l : HasFlag), @NeedsDiagonal r d → Prop.

(** Naming the right flag explicitly in the pair leaves the separate
    bare flag unconstrained, so both assignments are still possible. *)

Fail Minks.Mixin UnrelatedFlag (A : Type)
  extends HasRightDiagonal A, HasFlag, FlagPair rightFlag rightFlag
  := { selected_diagonal : True }.

(** A keyed point at a different index cannot supply a bare point. *)

Minks.Struct IndexedChoice (A : Type)
  with namedPoint : HasPoint [A]
  exports HasIndexedChoice [].

Minks.Mixin SeparateBool
  extends HasPoint bool, HasIndexedChoice nat
  := { unused_bool : True }.

Check @SeparateBool : HasPoint bool → HasPoint nat → Prop.

Minks.Mixin UniqueNat
  extends HasIndexedChoice nat, HasPoint nat
  := { unique_nat : True }.

Check @UniqueNat : HasPoint nat → Prop.

(** Repeating the same parent contributes one witness. *)

Minks.Mixin RepeatedPoint (A : Type)
  extends HasPoint A, HasPoint A, HasPoint A
  := { repeated_value : A := @point A hasPoint }.

Check @RepeatedPoint : ∀ A : Type, HasPoint A → Type.
Fail Minks.Mixin IncompatiblePoints (A B : Type)
  extends HasPoint A, HasPoint B
  := { unused_points : True }.

(** Each parent may use a witness introduced by an earlier parent. *)

Minks.Mixin AtPoint (P : HasPoint nat)
  := { selected_zero : @point nat P = 0 }.

Minks.Mixin AtValue (n : nat)
  := { value_zero : n = 0 }.

Minks.Mixin PointLaws
  extends HasPoint nat, AtPoint hasPoint, AtValue point,
          AtPoint ltac:(exact hasPoint)
  := { point_laws : True }.

Check @PointLaws : ∀ P : HasPoint nat,
  AtPoint P → AtValue (@point nat P) → Prop.

(** Rocq checks the repeated uses while the witnesses are merged, so the
    class has no local definitions for these checks. *)

Goal True.
Proof.
  lazymatch type of @PointLaws with
  | ∀ (_ : _) (_ : _) (_ : _), Prop => idtac
  end.
Abort.

Minks.Mixin OuterPointLaws (outer : HasPoint nat)
  extends HasPoint nat, AtPoint outer, AtValue (@point nat hasPoint)
  := { outer_point_laws : True }.

Check @OuterPointLaws : ∀ (outer inner : HasPoint nat),
  AtPoint outer → AtValue (@point nat inner) → Prop.

Fail Minks.Mixin ForwardPoint
  extends AtPoint hasPoint, HasPoint nat
  := { forward_point : True }.

Fail Minks.Mixin ForwardValue
  extends AtValue point, HasPoint nat
  := { forward_value : True }.

(** Two convertible applications index the same component in different exports.
    Rocq checks the shared point by conversion when both are inherited. *)

Module ConvertiblePoints.
Record Label := { element : Type }.

Definition values (L : Label)
  := option (element L).
Definition values_alias
  := values.

Minks.Struct Chosen (A : Type)
  with  chosenValue : HasPoint [A].

Minks.Struct FlagOnly
  with  extra : HasFlag.

Module Left.
Minks.Struct Choice (L : Label)
  extends Chosen (values L)
  exports LeftPoint [].

Minks.Struct FlaggedChoice (L : Label)
  extends FlagOnly, Chosen (values L).
End Left.

Module Right.
Minks.Struct Choice (L : Label)
  extends Chosen (values_alias L)
  exports RightPoint [].
End Right.

Minks.Mixin DirectPoint (L : Label)
  extends HasPoint (values L), HasPoint (values_alias L)
  := { direct_value : values L := @point _ hasPoint }.

Check @DirectPoint : ∀ L, HasPoint (values L) → Type.
Fail Minks.Mixin IllTypedPoint (L : Label)
  extends HasPoint (Some L)
  := { bad_value : True }.
Fail Minks.Struct IllTypedChoice (L : Label)
  extends Chosen (Some L).

(** A global in an ordinary argument keeps its meaning when an inherited
    witness would otherwise be given the same name. *)

Module PointIndex.
Definition hasPoint := bool.
Minks.Mixin IndexedPoint
  extends HasPoint hasPoint
  := { indexed_value : hasPoint := point }.
Check @IndexedPoint : HasPoint bool → Type.
End PointIndex.

(** Rocq infers the lambda domain from the preceding named argument.
    A further child inherits the same function after index substitution. *)

Minks.Mixin HasFixed {A : Type} (f : A → A)
  := { fixed : A; fixed_law : f fixed = fixed }.

Minks.Mixin OptionFixed (L : Label)
  extends HasFixed (A := values L) (fun x => x)
  := { option_fixed_law : True }.

Minks.Mixin NestedFixed (A : Type)
  extends OptionFixed (Build_Label A)
  := { nested_fixed_law : True }.

Check @NestedFixed : ∀ A (F : @HasFixed (option A) (fun x => x)),
  @OptionFixed (Build_Label A) F → Type.

Minks.Struct FixedFunction {A : Type} (f : A → A)
  with  hasFixed : HasFixed [A, f].

Minks.Struct IdentityFixed (L : Label)
  extends FixedFunction (A := values L) (fun x => x).

Example fixed_parent (L : Label) (F : IdentityFixed L)
  : IdentityFixed_hasFixed L F =
      FixedFunction_hasFixed (fun x : values L => x)
        (IdentityFixedToFixedFunction L F)
  := eq_refl.

Section ChosenFunction.
  Variable A : Type.
  Minks.Struct IdentityChoice
    extends Chosen (A → A).
End ChosenFunction.

Check @MakeIdentityChoice : ∀ A : Type, HasPoint (A → A) → IdentityChoice A.

(** The header parameter precedes the witness even when the tactic uses it
    to produce a closed index. *)

Minks.Mixin ClosedPoint (n : nat)
  extends HasPoint ltac:(let t := type of n in exact t)
  := { closed_point : nat := @point nat hasPoint }.

Check @ClosedPoint : nat → HasPoint nat → Type.

Fail Minks.Mixin DistinctTacticPoints
  extends HasPoint ltac:(exact nat), HasPoint ltac:(exact bool)
  := { incompatible : True }.

(** A relative parent's assembled view is available at the next parent.
    The public telescope retains only its selected component. *)

Minks.Mixin AtChoice (L : Label) (c : Left.LeftPoint L)
  := { chosen_value : values L := @point _ (Left.LeftPoint_chosenValue L c) }.

Minks.Mixin LaterChoice (L : Label)
  extends Left.LeftPoint L, AtChoice L leftPoint
  := { later_choice : True }.

Check @LaterChoice : ∀ L (P : HasPoint (values L)),
  AtChoice L (Left.MakeLeftPoint L P) → Prop.

Minks.Mixin SharedPoint (L : Label)
  extends Left.LeftPoint L, Right.RightPoint L, Left.LeftPoint L
  :=
  { left_value : values L := @point _ (Left.LeftPoint_chosenValue L leftPoint)
  ; right_value : values L := @point _ (Right.RightPoint_chosenValue L rightPoint)
  }.

Check @SharedPoint : ∀ L, HasPoint (values L) → Type.

(** The repeated export contributes one view, although each parent is
    elaborated at its own universe instance. *)

Goal True.
Proof.
  lazymatch type of @SharedPoint with
  | ∀ (_ : _) (_ : _), let _ := _ in let _ := _ in Prop => idtac
  end.
Abort.

Example shared_value (L : Label) (P : HasPoint (values L))
  : @left_value L P (@Build_SharedPoint L P) =
    @right_value L P (@Build_SharedPoint L P)
  := eq_refl.

Fail Minks.Mixin DifferentLabels (L K : Label)
  extends Left.LeftPoint L, Right.RightPoint K
  := { unused_labels : True }.
(** Both parents contribute the point at convertible indices. It precedes
    the flag from the left parent and is fixed by the bare export. *)

Import Left Right.
Minks.Struct BothChoices (L : Label)
  extends Left.FlaggedChoice L, Right.Choice L
  exports CommonChoice, FixedChoice [chosenValue].

Check @MakeBothChoices : ∀ L, HasPoint (values L) → HasFlag → BothChoices L.
Check @MakeCommonChoice
  : ∀ (L : Label) (P : HasPoint (values L)), HasFlag → CommonChoice L P.
Check @MakeFixedChoice
  : ∀ (L : Label) (P : HasPoint (values L)), HasFlag → FixedChoice L P.
End ConvertiblePoints.

(** * Fresh dependent fields from an export

    The pair in the second exported slot depends twice on the flag in
    the first slot, even when compatible older fields are in scope. *)

Minks.Struct DiagonalFlag
  extends OneFlag
  exports HasDiagonalFlag [carrier].

Minks.Struct ThirdDiagonal
  extends TwoFlags
  with  [thirdFlag, diagonal] : HasDiagonalFlag.

Check ThirdDiagonal_diagonal
  : ∀ F : ThirdDiagonal, FlagPair (ThirdDiagonal_thirdFlag F) (ThirdDiagonal_thirdFlag F).

Fail Minks.Struct DuplicateDiagonal
  extends OneFlag
  with  : HasDiagonalFlag.

(** * Dependency closure of a fixed selection

    Fixing multiplication also fixes its equivalence and carrier. The
    selected point remains a field and survives extraction and packing. *)

Minks.Struct FixedMultiplication
  extends PointedMagma
  exports PointOnMultiplication [hasMagma],
          PointOnPackedMagma [Magma].

Check @PointOnMultiplication
  : ∀ (A : Type) (E : HasEquiv A) (M : @HasMagma A E), Type.

Example repack_selected_point (A : Type) (E : HasEquiv A)
    (M : @HasMagma A E) (P : HasPoint A)
  : FixedMultiplication_hasPoint
      (FixedMultiplicationOfPointOnMultiplication A E M
        (MakePointOnMultiplication A E M P)) = P
  := eq_refl.

(** Fixing the same multiplication through its packed magma extracts
    definitionally the same remaining point. *)

Example fixed_presentations_agree (F : FixedMultiplication)
  : PointOnPackedMagma_hasPoint (FixedMultiplicationToPointOnPackedMagma F)
    = PointOnMultiplication_hasPoint (FixedMultiplicationToPointOnMultiplication F)
  := eq_refl.

Fail Minks.Struct DuplicateFix
  extends PointedMagma
  exports DuplicatePoint [hasPoint, hasPoint].

(** * Composing relative interfaces over a specified magma

    The operations come from the supplied magma. The point and both
    law witnesses are the components of its relative monoid interface. *)

Minks.Mixin IsIdempotentMonoid (M : Magma)
  extends IsMonoid M
  := { mul_idem : ∀ x : M, x * x ≈ x }.

Check @IsIdempotentMonoid
  : ∀ (M : Magma), IsSemigroup M → ∀ P : HasPoint M,
      IsUnitAt M (hasPoint := P) → Type.

(** Both parents select the same magma. Repeating the monoid interface
    shares its three fields, including the point used by its unit laws. *)

Minks.Mixin IsSingletonMonoid (M : Magma)
  extends IsIdempotentMonoid M, @IsMonoid M
  := { all_equiv : ∀ x y : M, x ≈ y }.

Check @IsSingletonMonoid
  : ∀ (M : Magma) (A : IsSemigroup M) (P : HasPoint M)
      (U : IsUnitAt M (hasPoint := P)), @IsIdempotentMonoid M A P U → Type.

Fail Minks.Mixin DifferentMonoids (M N : Magma)
  extends IsIdempotentMonoid M, IsMonoid N
  := { different_monoids : True }.

(** Expand the relative monoid interface at the specified magma. *)

Section AtMagma.
Context (M : Magma).

Minks.Struct MonoidOnMagma
  with  [assocAt, pointAt, unitAt] : IsMonoid [M].

Variable N : Magma.
Fail Minks.Struct ConflictingBases
  with  [assocAt, pointAt, unitAt] : IsMonoid [M],
        [assocAt, pointAt, unitAt] : IsMonoid [N].
End AtMagma.

Example assembled_monoid_on_magma (M : Magma)
    (A : IsSemigroup M) (P : HasPoint M) (U : IsUnitAt M (hasPoint := P))
  : let S := MakeMonoidOnMagma M A P U in
    MakeIsMonoid M (MonoidOnMagma_assocAt M S) (MonoidOnMagma_pointAt M S)
      (MonoidOnMagma_unitAt M S) = MakeIsMonoid M A P U
  := eq_refl.

(** The discharged fields retain their projection paths when the parent
    parameter changes name. A further mixin consumes those exact fields. *)

Section InheritedMagma.
Context (N : Magma).

Minks.Struct IdempotentOnMagma
  extends MonoidOnMagma N
  with  idempotent : IsIdempotentMonoid [N, assocAt, pointAt, unitAt].
End InheritedMagma.

Check @IdempotentOnMagmaOfMonoidOnMagma
  : ∀ (N : Magma) (S : MonoidOnMagma N),
      @IsIdempotentMonoid N (MonoidOnMagma_assocAt N S)
        (MonoidOnMagma_pointAt N S) (MonoidOnMagma_unitAt N S)
      → IdempotentOnMagma N.

(** ** Two point selections at a repeated parent argument

    The path starts at the first selected point. Applying the parent at
    the same type twice keeps both selections and the path's source. *)

Module PointSelections.
Minks.Mixin HasBasedPath (A : Type)
  extends HasPoint A
  := { endpoint : A; path_from_point : point = endpoint }.

Minks.Struct Parent (A B : Type)
  with  pointA : HasPoint [A],
        pointB : HasPoint [B],
        pathA : HasBasedPath [A, pointA].

Fail Minks.Struct WrongPoint (A B : Type)
  with  pointA : HasPoint [B].
Fail Minks.Struct MissingIndex (A : Type)
  with  pointA : HasPoint [A].
Fail Minks.Struct WrongBinding {A : Type} (B : Type)
  with  pointA : HasPoint [A].

Minks.Struct Both (X : Type)
  extends Parent X X.

Section AtOneType.
Context (X : Type) (p q : HasPoint X) (h : @HasBasedPath X p).

Example first_point
  : Both_pointA X (MakeBoth X p q h) = p
  := eq_refl.

Example second_point
  : Both_pointB X (MakeBoth X p q h) = q
  := eq_refl.

Example selected_path
  : Parent_pathA X X (BothToParent X (MakeBoth X p q h)) = h
  := eq_refl.

Fail Definition path_at_other_point
  : @HasBasedPath X q
  := Both_pathA X (MakeBoth X p q h).
End AtOneType.
End PointSelections.
