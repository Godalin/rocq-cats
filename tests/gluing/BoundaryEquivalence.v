From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Gluing.BoundaryEquivalence.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.gluing Require Import Gluing GluingChangeExponential.

(** * Actual Boundary Equivalence and Selected Data *)

Program Definition ReaderBoundaryN : ExpChangeReaderF ⇒ ExpChangeReaderF
  := MakeNat {|nt X := ExpChangeSwapN X|} {|nat_naturality := _|}.
Next Obligation. exact (nat_naturality ExpChangeSwapN f). Qed.

Definition reader_boundary_iso : ReaderBoundaryN ⦂ _ ≅N _
  := exp_change_swap_iso.

Definition ReaderBoundaryF := GluingBoundaryF ReaderBoundaryN.
Definition ReaderBoundaryInvF
  := GluingBoundaryF (InvN ReaderBoundaryN reader_boundary_iso).
Definition ReaderBoundaryUnit := gluing_boundary_unit_iso ReaderBoundaryN reader_boundary_iso.
Definition ReaderBoundaryCounit := gluing_boundary_counit_iso ReaderBoundaryN reader_boundary_iso.

Example reader_boundary_reverses
  : comma_arrow (ReaderBoundaryF ExpChangeProbe) (3%nat, false) true = (3%nat, false)
  := eq_refl.

Example reader_boundary_roundtrip
  : comma_arrow (ReaderBoundaryInvF (ReaderBoundaryF ExpChangeProbe))
      (3%nat, false) true = (3%nat, true)
  := eq_refl.

Example reader_boundary_unit_value
  : comma_left (ReaderBoundaryUnit.1 ExpChangeProbe) (3%nat, true) = (3%nat, true)
  := eq_refl.

Example reader_boundary_unit_inverse_token
  : snd (func_proper
      (comma_left ((ReaderBoundaryUnit.2 ExpChangeProbe).1))
      (3%nat, false) (3%nat, true) (eq_refl, true)) = true
  := eq_refl.

Example reader_boundary_forward_triangle
  := comma_boundary_triangle_l IdF ReaderBoundaryN reader_boundary_iso ExpChangeProbe.

Example reader_boundary_reverse_triangle
  := comma_boundary_triangle_r IdF ReaderBoundaryN reader_boundary_iso ExpChangeProbe.

Example reader_boundary_actual_rewrite (X : Gluing ExpChangeReaderF)
    (f g : Hom X X) (H : f ≈ g)
  : fmap ReaderBoundaryF f ≈ fmap ReaderBoundaryF g.
Proof. rewrite H. reflexivity. Qed.

Fail Example reader_boundary_native_identity
  : comma_arrow (ReaderBoundaryF ExpChangeProbe) (3%nat, false) true = (3%nat, true)
  := eq_refl.

(** ** Independent Diagram Universes

    No object representative or Hom/equality bound is shared by the
    endpoint categories. The unit and counit remain full natural isomorphisms. *)

Section IndependentBoundary.
Universes oa ha ea la ob hb eb lb oc hc ec lc.
Constraint ha < ea, ea < oa, oa < la, la < hb.
Constraint hb < eb, eb < ob, ob < lb, lb < ec.
Constraint ec < hc, hc < oc, oc < lc.
Context {A : Cat@{oa ha ea la la}} {B : Cat@{ob hb eb lb lb}}.
Context {C : Cat@{oc hc ec lc lc}}.
Context (F : Fct A C) {G G' : Fct B C} (β : G ⇒ G') (Hβ : β ⦂ G ≅N G').

Definition independent_boundary_unit := CommaBoundaryUnitN F β Hβ.
Definition independent_boundary_counit := CommaBoundaryCounitN F β Hβ.
Definition independent_boundary_unit_iso := comma_boundary_unit_iso F β Hβ.
Definition independent_boundary_counit_iso := comma_boundary_counit_iso F β Hβ.
Definition independent_boundary_triangle_l := comma_boundary_triangle_l F β Hβ.
Definition independent_boundary_triangle_r := comma_boundary_triangle_r F β Hβ.
End IndependentBoundary.

(** ** Reversed Diagram Universes

    Reverse the strict orders without changing any construction. *)

Section ReversedBoundary.
Universes oa ha ea la ob hb eb lb oc hc ec lc.
Constraint hc < ec, ec < oc, oc < lc, lc < eb.
Constraint eb < hb, hb < ob, ob < lb, lb < ea.
Constraint ea < ha, ha < oa, oa < la.
Context {A : Cat@{oa ha ea la la}} {B : Cat@{ob hb eb lb lb}}.
Context {C : Cat@{oc hc ec lc lc}}.
Context (F : Fct A C) {G G' : Fct B C} (β : G ⇒ G') (Hβ : β ⦂ G ≅N G').

Definition reversed_boundary_unit := CommaBoundaryUnitN F β Hβ.
Definition reversed_boundary_counit := CommaBoundaryCounitN F β Hβ.
Definition reversed_boundary_unit_iso := comma_boundary_unit_iso F β Hβ.
Definition reversed_boundary_counit_iso := comma_boundary_counit_iso F β Hβ.
Definition reversed_boundary_triangle_l := comma_boundary_triangle_l F β Hβ.
Definition reversed_boundary_triangle_r := comma_boundary_triangle_r F β Hβ.
End ReversedBoundary.
