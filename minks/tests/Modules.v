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
