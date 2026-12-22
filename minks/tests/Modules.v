From Stdlib Require Import Utf8.
From Minks Require Import all.
From MinksExamples Require Algebra.

(** * Qualified access from another library

    [Require] loads the declarations. Reading metadata for a qualified
    name preserves the client's namespace. The constructor types check
    that the parent contributes its individual fields. *)

Minks.Inspect Algebra.Magma.
Minks.Inspect Algebra.HasMagma.
Minks.Inspect Algebra.HasMonoid.
Minks.Inspect Algebra.hasMagma.
Fail Minks.Inspect hasMagma.

(** A qualified lookup can see the view without activating it. *)

Elpi Query minks.inspect lp:{{
  sigma s lines\
    coq.locate "Algebra.Magma" s, inspect-lines "Algebra.Magma" s lines,
    std.mem lines "  carrier : Type [explicit]",
    std.mem lines "  MagmaToSetC [explicit]".
}}.
Fail Check (fun M : Algebra.Magma => (M : Algebra.SetC)).
Fail Definition before_import (M : Algebra.Magma)
  : @Algebra.HasMagma (Algebra.Magma_carrier M) (Algebra.Magma_hasEquiv M)
  := _.

(** A projection equation can use a qualified view without importing
    the source module's coercions, hints or short names. *)

Definition magma_of {M : Algebra.Magma} (_ : Algebra.Magma_carrier M)
  : Algebra.Magma := M.

Example qualified_ancestor (G : Algebra.Group) (x : Algebra.Group_carrier G)
  : magma_of x = Algebra.GroupToMagma G := eq_refl.

Module Independent.
Set Universe Polymorphism.
Minks.Struct Operation
  over  Algebra.carrier : Type
  with  Algebra.hasEquiv : Algebra.HasEquiv,
        Algebra.hasMagma : Algebra.HasMagma.
End Independent.
Fail Check Independent.GroupToOperation.

Section QualifiedSubset.
Local Set Universe Polymorphism.
Definition operation_of {M : Independent.Operation}
    (_ : Independent.Operation_carrier M) := M.
Definition projected (G : Algebra.Group) (x : Algebra.Group_carrier G)
  := operation_of x.

Example qualified_subset@{u e | e < u}
    (G : Algebra.Group@{u e}) (x : Algebra.Group_carrier G)
  : Independent.Operation_hasMagma (projected G x) = Algebra.Group_hasMagma G
  := eq_refl.
Example other_order@{u e | u < e}
    (G : Algebra.Group@{u e}) (x : Algebra.Group_carrier G)
  : Independent.Operation@{u e} := projected G x.
End QualifiedSubset.
Fail Check Group.

(** Without a whole base, only the projected key and its ordinary
    parameter can identify the target. An unrelated key with the same
    spelling and class is insufficient. *)

Module Selected.
Minks.Struct Box (A : Type) with value : Algebra.HasPoint [A].
End Selected.
Module Choices.
Minks.Struct Pair (A : Type)
  with  Selected.value : Algebra.HasPoint [A],
        valueOfOther : Algebra.HasPoint [A].
End Choices.
Module Unrelated.
Minks.Struct Box (A : Type) with value : Algebra.HasPoint [A].
End Unrelated.

Section IndexedProjection.
Context (A : Type) (P : Choices.Pair A).
Definition select {T : Type} {B : Selected.Box T}
    (_ : Selected.Box_value T B = Selected.Box_value T B) := B.
Example same_key
  : select (eq_refl (Choices.Pair_value A P))
    = Selected.MakeBox A (Choices.Pair_value A P) := eq_refl.
Fail Check (select (eq_refl (Choices.Pair_valueOfOther A P))).
Fail Check (select (T := bool) (eq_refl (Choices.Pair_value A P))).
Definition unrelated {B : Unrelated.Box A}
    (_ : Unrelated.Box_value A B = Unrelated.Box_value A B) := B.
Fail Check (unrelated (eq_refl (Choices.Pair_value A P))).
End IndexedProjection.

Minks.Struct QualifiedChild
  extends Algebra.Magma.
Check @MakeQualifiedChild
  : ∀ (A : Type) (E : Algebra.HasEquiv A), @Algebra.HasMagma A E → QualifiedChild.
Check QualifiedChildToMagma : QualifiedChild → Algebra.Magma.

Minks.Struct ByFields
  extends Algebra.SetC
  with  Algebra.hasMagma : Algebra.HasMagma.
Minks.Struct Both
  extends QualifiedChild, ByFields.
Check @MakeBoth
  : ∀ (A : Type) (E : Algebra.HasEquiv A), @Algebra.HasMagma A E → Both.
Fail Check Magma.

Module OpenModule.
Minks.Struct First (A : Type) with ownOperation : Algebra.HasPoint [A].
Minks.Struct Second (A : Type) with OpenModule.ownOperation : Algebra.HasPoint [A].
Minks.Struct Same (A : Type) extends First A, Second A.
Check @MakeSame : ∀ A, Algebra.HasPoint A → Same A.
End OpenModule.

Module Public.
Export Algebra.
End Public.

Module Client.
Import Public.
Minks.Inspect hasMagma.
Elpi Query minks.inspect lp:{{
  sigma s lines\
    coq.locate "Magma" s, inspect-lines "Magma" s lines,
    std.mem lines "  carrier : Type [Coercion]",
    std.mem lines "  MagmaToSetC [Coercion, Canonical]".
}}.
Check (fun M : Magma => (M : SetC)).
Example after_import (M : Magma)
  : (_ : HasMagma M) = Magma_hasMagma M := eq_refl.
Minks.Struct FromImport
  extends SetC
  with  hasMagma : HasMagma.
Minks.Struct Rejoined
  extends FromImport, Algebra.Magma.
Check @MakeRejoined : ∀ (A : Type) (E : HasEquiv A), @HasMagma A E → Rejoined.
End Client.
Fail Check Magma.

(** Rocq module matching permits different implicit-argument declarations.
    Substitution must still check the actual key against its first header. *)

Module Type PointFamily.
  Minks.Struct Indexed {A : Type} with familyPoint : Algebra.HasPoint [A].
End PointFamily.

Module ReuseFamily (X : PointFamily).
  Minks.Struct Child {A : Type} with X.familyPoint : Algebra.HasPoint [A].
End ReuseFamily.

Module ExplicitFamily <: PointFamily.
  Minks.Struct Indexed (A : Type) with familyPoint : Algebra.HasPoint [A].
End ExplicitFamily.

Fail Module WrongHeader := ReuseFamily ExplicitFamily.

(** Every independent key in one declaration is visible, in either order.
    Reusing both keys must not collapse two roles of the same mixin. *)

Module TwoKeys.
Section Header.
Variable A : Type.
Minks.Struct Points with leftPoint : Algebra.HasPoint [A], rightPoint : Algebra.HasPoint [A].
End Header.
Minks.Struct Reversed (A : Type)
  with rightPoint : Algebra.HasPoint [A], leftPoint : Algebra.HasPoint [A].
Minks.Struct Joined (A : Type) extends Points A, Reversed A.
Check @MakeJoined : ∀ A, Algebra.HasPoint A → Algebra.HasPoint A → Joined A.
End TwoKeys.

(** Looking up a descriptor through a module alias must not rewrite the
    original module's layout with projection names from the alias. *)
Module PointAlias := TwoKeys.
Elpi Query minks.struct lp:{{
  std.forall ["TwoKeys", "PointAlias"] (module-name\ sigma i p first path fields\
    coq.locate {std.string.concat "." [module-name, "Points"]} (indt i),
    coq.locate {std.string.concat "." [module-name, "Points_rightPoint"]} p,
    coq.gref->path p path,
    first-entry p (pr i (pr 1 (pr _ fields))),
    fields = [pr first _, pr p _], coq.gref->path first path).
}}.

Module KeyClient.
Fail Minks.Inspect rightPoint.
Import TwoKeys.
Elpi Query minks.struct lp:{{
  coq.locate "Points_leftPoint" Left, coq.locate "Points_rightPoint" Right,
  lookup-key "leftPoint" _ _ [Left], lookup-key "rightPoint" _ _ [Right],
  coq.locate "Reversed_leftPoint" L, coq.locate "Reversed_rightPoint" R,
  minks.same-key L Left, minks.same-key R Right, not (minks.same-key L R).
}}.
End KeyClient.

(** The owner, class and projections change together on application.
    The Section parameter becomes a projection argument. Checking
    [Bundle] must not activate the later view before [Reduced] loads. *)

Module Type ResultType.
Parameter A : Set.
End ResultType.

Module Equip (P : ResultType).
Set Universe Polymorphism.
Minks.Mixin Label (X Y : Type) := { mark : X → P.A }.

Section Header.
Context (T : Type).
Minks.Struct Bundle
  over  carrier : Type
  with  first : Label [carrier, T], second : Label [carrier, T].
Minks.Struct Reduced
  over  carrier : Type
  with  second : Label [carrier, T].
Example inside (B : Bundle) : (_ : Label B T) = Bundle_first B := eq_refl.
End Header.
End Equip.

Module NatResult.
Definition A := nat.
End NatResult.

Module Labels := Equip NatResult.
Module LabelClient.
Fail Definition hidden (T : Type) (B : Labels.Bundle T)
  : Labels.Label (Labels.Bundle_carrier T B) T := _.

Import Labels.
Elpi Query minks.struct lp:{{
  sigma entries view\ coq.locate "BundleToReduced" view,
    coq.CS.db entries, std.mem entries (cs-instance _ _ view).
}}.
Section Selected.
Context (T : Type) (B : Bundle T).
Example visible : (_ : Label B T) = Bundle_first T B := eq_refl.
Section Hide.
#[local] Remove Hints Bundle_first : typeclass_instances.
Example other : (_ : Label B T) = Bundle_second T B := eq_refl.
End Hide.
Example restored : (_ : Label B T) = Bundle_first T B := eq_refl.
End Selected.

(** Both indices are projections, but from distinct packs with
    the same layout. No unique source overrides class order. *)
Section Mixed.
Context (A : Type) (X : Bundle A) (B : Bundle X).
Example mixed : (_ : Label B X) = Bundle_second X B := eq_refl.
End Mixed.
End LabelClient.

(** After substitution the apparent origin [Actual.Carrier_selected]
    refers to [Original.Small_selected]. Filtering on the intermediate
    projection would lose the anonymous view from [Large] to [Small]. *)

Module ReusedOrigin.
Set Universe Polymorphism.

Module Original.
Minks.Struct Small
  over  carrier : Type
  with  selected : Algebra.HasPoint.
End Original.

Module Type Base.
Minks.Struct Carrier
  over  Original.carrier : Type
  with  selected : Algebra.HasPoint.
End Base.

Module Extend (B : Base).
Minks.Struct Large
  over  Original.carrier : Type
  with  B.selected : Algebra.HasPoint,
        extra : Algebra.HasPoint.
End Extend.

Module Actual <: Base.
Minks.Struct Carrier
  over  Original.carrier : Type
  with  Original.selected : Algebra.HasPoint.

(** A reused key already has a view. Supply the two names in [Base]. *)
Definition ViewSelected := Carrier.
Definition ViewSelected_selected := @Carrier_selected.
End Actual.

Module Applied := Extend Actual.
Import Original Applied.
Fail Check LargeToSmall.
Definition pick {S : Small} (_ : S) := Small_selected S.
Example forwarded (S : Large) (x : S)
  : pick x = Large_selected S := eq_refl.
End ReusedOrigin.
