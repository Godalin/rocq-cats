From Minks Require Import all.

Set Universe Polymorphism.

(** @lang both
    A documented component and its selected packed view. *)

Minks.Mixin HasExportPoint (A : Type)
  :=
  { export_point : A }.

(** @lang both
    The relative interface retains the same selected point. *)

Minks.Struct ExportPointed
  over carrier : Type
  with  hasExportPoint as selected_export_point : HasExportPoint
  exports ExportPointOn [carrier].

(** @lang both
    An extension shares the inherited point and names its own projection. *)

Minks.Mixin HasExportSecond (A : Type)
  extends HasExportPoint A
  :=
  { export_second : A }.

Minks.Struct ExportTwoPoints
  extends ExportPointed
  with  hasExportSecond as selected_export_second : HasExportSecond.

Definition selected_point (P : ExportPointed)
  : P
  := @export_point _ (selected_export_point P).

Example packed_point_computes (A : Type) (p : HasExportPoint A)
  : selected_point (MakeExportPointed A p) = @export_point A p.
Proof. reflexivity. Qed.

Definition inherited_point (P : ExportTwoPoints)
  : P
  := @export_point _ (ExportTwoPoints_hasExportPoint P).

Definition second_point (P : ExportTwoPoints)
  : P
  := @export_second _ _ (selected_export_second P).

Definition native_carrier (P : ExportPointed)
  : Type
  := ExportPointed_carrier P.
