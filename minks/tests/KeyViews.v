From Stdlib Require Import Utf8.
From Minks Require Import all.
From MinksExamples Require Algebra.

Set Universe Polymorphism.

(** An alias has the original record and selector, including when
    accessed through a qualified name without opening the module. *)

Minks.Inspect Algebra.ViewHasMul.
Minks.Inspect Algebra.ViewHasMagma.
Fail Check ViewHasMagma.
Fail Check Algebra.MakeViewHasMagma.

Example exact_view : Algebra.ViewHasMagma = Algebra.Magma
  := eq_refl.

Example renamed_selector (M : Algebra.Magma)
  : Algebra.ViewHasMul_hasMul M = Algebra.ViewHasMagma_hasMagma M
  := eq_refl.

(** A transparent view also denotes its backing structure as a parent
    or a fixed export. Neither operation introduces another origin. *)

Minks.Struct Extended
  extends Algebra.ViewHasMul
  with  extra : Algebra.HasPoint [carrier]
  exports Extra [Algebra.ViewHasMagma].

Check ExtendedToMagma : Extended → Algebra.Magma.
Check ExtendedToExtra : ∀ e : Extended, Extra (ExtendedToMagma e).

(** Every spelling in a chain of renames selects the same component. *)

Module Renames.
Minks.Struct Marked (A : Type)
  with  chosen : Algebra.HasPoint [A],
        chosen as middle, middle as selected.

Example shared (A : Type) (v : ViewChosen A)
  : ViewMiddle_middle A v = ViewSelected_selected A v
  := eq_refl.
End Renames.

(** An early minimal record can be reused by a later structure.
    Inserting another intermediate layout preserves the early edge. *)

Module Insertion.
Minks.Struct Large
  over  input : Type
  with  first : Algebra.HasPoint,
        second : Algebra.HasPoint,
        third : Algebra.HasPoint.
Minks.Inspect ViewSecond.
Check MakeViewSecond : ∀ X, Algebra.HasPoint X → ViewSecond.
Fail Check ViewSecond_first.
Fail Check ViewSecond1.

(** An unkeyed class witness alone cannot choose the second role. *)

Fail Definition unkeyed (A : Type) (p : Algebra.HasPoint A)
  : ViewSecond
  := A.

Minks.Struct Medium with  first, second.
Minks.Struct Later with  second.
Minks.Struct Larger
  extends Medium
  with  fourth : Algebra.HasPoint.

Check LargerOfMedium.
Fail Check LargeOfViewSecond.
Fail Check LaterToViewSecond.
Fail Check ViewSecondToLater.

Example inferred (x : Large) : (x : ViewSecond) = LargeToViewSecond x
  := eq_refl.

Example stable (x : Large)
  : ViewSecond_second (LargeToViewSecond x) = Large_second x
  := eq_refl.

Example through_medium (x : Large)
  : MediumToViewSecond (LargeToMedium x) = LargeToViewSecond x
  := eq_refl.

Elpi Query minks.struct lp:{{
  sigma cs paths via early parent\
    coq.CS.db cs, coq.coercion.db paths,
    std.forall ["LargeToViewSecond", "MediumToViewSecond", "LargerToMedium"]
      (name\ sigma r\ coq.locate name r, std.mem cs (cs-instance _ _ r)),
    coq.locate "LargerToViewSecond" via,
    not (std.mem cs (cs-instance _ _ via)),
    coq.locate "LargeToViewSecond" early,
    not (std.mem paths (coercion early _ _ _)),
    coq.locate "LargerToMedium" parent,
    std.mem paths (coercion parent _ _ _).
}}.
End Insertion.

(** Explicit and implicit inputs survive a nontrivial closure. The
    other point and the unused Section variable contribute no field. *)

Module Parameters.
Section Inputs.
Context {X : Type} (unused : bool).
Minks.Struct Pair {A : Type} (n : nat)
  with  value : Algebra.HasPoint [A],
        selected : Algebra.HasPoint [X].
End Inputs.

Check @MakeViewSelected : ∀ X A n, Algebra.HasPoint X → @ViewSelected X A n.
Check @MakeViewValue : ∀ A n, Algebra.HasPoint A → @ViewValue A n.

Example generalize {X A : Type} (n : nat) (v : @ViewSelected X A n)
  : ViewSelected_selected n v = @ViewSelected_selected X A n v
  := eq_refl.

Minks.Struct Indexed {A : Type} (n : nat)
  with  here as custom : Algebra.HasPoint [A].

Example inferred_input {A : Type} (n : nat) (x : @ViewHere A n)
  : ViewHere_here n x = custom n x
  := eq_refl.

Minks.Inspect ViewSelected.
End Parameters.

Module Type Input.
  Monomorphic Parameter X : Type.
End Input.
Module Build (P : Input).
  Section LocalInput.
  Let T := P.X.
  Minks.Struct Chosen
    with  element : Algebra.HasPoint [T],
          other : Algebra.HasPoint [T].
  End LocalInput.
End Build.
Module Actual.
  Monomorphic Definition X := nat.
End Actual.
Module Result := Build Actual.
Check Result.MakeViewElement : Algebra.HasPoint nat → Result.ViewElement.
Minks.Inspect Result.ViewElement.
Minks.Struct Renamed
  extends Result.Chosen
  with  element as pick.
Example substituted (v : Result.ViewElement)
  : ViewPick_pick v = Result.ViewElement_element v
  := eq_refl.

(** Local conflicts with user declarations reject the whole command.
    Different component origins can still reuse the same spelling. *)

Module Occupied.
Minks.Struct Once
  over  source : Type
  with  source as alternate.
Minks.Struct New
  over  alternate : Type.

Example first_meaning : ViewAlternate = Once := eq_refl.
Example other_meaning : ViewAlternate1 = New := eq_refl.

Definition ViewBusy := nat.
Fail Minks.Struct Collision over  busy : Type.
Fail Check Collision.
Definition ViewLabel_label := true.
Fail Minks.Struct Labelled over  label : Type.
Fail Check Labelled.
End Occupied.
