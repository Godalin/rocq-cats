From Stdlib Require Import Utf8.
From Minks Require Import all.
From MinksExamples Require Import Algebra.

Set Universe Polymorphism.

(** * Closing a selection of registered keys

    The two operations share the same equivalence. Only multiplication
    uses the original magma key. Neither operation requires a law. *)

Minks.Struct Operations
  with  hasAdd, hasMul, hasZero.
Minks.Inspect Operations.
Check @MakeOperations
  : ∀ (A : Type) (E : HasEquiv A),
      @HasMagma A E → @HasMagma A E → HasPoint A → Operations.

Minks.Struct WrittenOps
  over  carrier : Type
  with  hasEquiv : HasEquiv,
        hasAdd : HasMagma,
        hasMagma : HasMagma,
        hasMagma as hasMul,
        hasZero : HasPoint.

Elpi Query minks.struct lp:{{
  coq.locate "Operations" (indt A), coq.locate "WrittenOps" (indt B),
  layout-identities A Keys, layout-identities B Keys.
}}.

Example selected_mul (A : Type) (E : HasEquiv A)
    (plus times : @HasMagma A E) (zero : HasPoint A)
  : Operations_hasMul (MakeOperations A E plus times zero) = times
  := eq_refl.

Example selected_add (A : Type) (E : HasEquiv A)
    (plus times : @HasMagma A E) (zero : HasPoint A)
  : Operations_hasAdd (MakeOperations A E plus times zero) = plus
  := eq_refl.

(** A dependency may be named explicitly later, even by a rename. *)

Minks.Struct Distributed
  with  isDistrib, hasMul, hasAdd.
Minks.Inspect Distributed.
Check @MakeDistributed
  : ∀ (A : Type) (E : HasEquiv A) (P M : @HasMagma A E),
      @IsDistributive A E P M → Distributed.

(** Reuse the renamed operation in the law and the relative export. *)

Minks.Struct Mixed
  over  carrier : Type
  with  hasEquiv : HasEquiv,
        hasMagma, hasMagma as operation,
        isSemigroup, extra : HasPoint
  exports ExtraLaws [operation].

Check @MixedToExtraLaws.

(** Both laws reach the same operation. The inherited equivalence and
    point must be used in the recovered applications. *)

Minks.Struct Joined
  extends PointedSetC
  with  isSemigroup, isUnitAt.
Check @MakeJoined
  : ∀ (A : Type) (E : HasEquiv A) (P : HasPoint A)
      (M : @HasMagma A E),
      @IsSemigroup A E M → @IsUnitAt A E M P → Joined.

Fail Minks.Struct Unknown with  notAKey.
Fail Minks.Struct Twice with  hasPoint, hasPoint.
Fail Minks.Struct Duplicate with  hasPoint, hasPoint : HasPoint.
Fail Minks.Struct Inherited extends Magma with  hasMagma.
Fail Minks.Struct Retired with  hasMul, hasMagma.
Fail Minks.Struct Rebound with  isSemigroup, hasMagma : HasMagma.

(** Two aliases of the same origin agree. A second origin with the
    same alias needs qualification. *)

Module LeftSide.
Minks.Struct LeftPoint
  over  leftSet : Type
  with  firstPoint : HasPoint,
        firstPoint as choice.
Minks.Struct AnotherLeft
  over  leftSet : Type
  with  firstPoint : HasPoint,
        firstPoint as choice.
End LeftSide.

Module RightSide.
Minks.Struct RightPoint
  over  rightSet : Type
  with  secondPoint : HasPoint,
        secondPoint as choice.
End RightSide.

Fail Minks.Struct Hidden with  choice.
Minks.Struct Qualified with  LeftSide.choice.
Check @MakeQualified : ∀ A : Type, HasPoint A → Qualified.
Fail Minks.Struct StillClosed with  firstPoint.

Module Opened.
Import LeftSide RightSide.
Fail Minks.Struct Ambiguous with  choice.
End Opened.

(** Match the whole ordinary header, including its binding kinds. *)

Minks.Struct Indexed (A : Type)
  with  selected : HasPoint [A].
Minks.Struct Reindexed (B : Type) with  selected.
Check @MakeReindexed : ∀ B : Type, HasPoint B → Reindexed B.
Fail Minks.Struct Missing with  selected.
Fail Minks.Struct Wrong (n : nat) with  selected.
Fail Minks.Struct WrongMode {B : Type} with  selected.

(** Keep the same variable inside a Section and the same binder mode
    after discharge. *)

Section WithParameter.
Context {X : Type}.
Minks.Struct InSection with  localPoint : HasPoint [X].
Minks.Struct InSectionAgain with  localPoint.
End WithParameter.
Minks.Struct Discharged {Y : Type} with  localPoint.
Check @MakeDischarged : ∀ Y : Type, HasPoint Y → @Discharged Y.

(** Two possible Section inputs require an explicit selection. *)

Section FromContext.
Context (A : Type).
Let Alias := A.
Minks.Struct UniqueInput with  selected.
Context (B : Type).
Fail Minks.Struct TwoInputs with  selected.
Minks.Struct ExplicitInput with  selected : HasPoint [B].
End FromContext.
Check @MakeUniqueInput : ∀ A : Type, HasPoint A → UniqueInput A.
Check @MakeExplicitInput : ∀ B : Type, HasPoint B → ExplicitInput B.
