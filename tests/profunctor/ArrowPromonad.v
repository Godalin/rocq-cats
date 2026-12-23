From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.OfArrow.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadOps.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** Consume the existing noncommuting effect model through both constructions.
    The lift wrapper must not erase effect order or select another context. *)
Module Model.
Module E := Effects.
Definition P := FctPromonadOps E.A.
Definition H := PromonadOps_hasPromonadOps P.
Definition R := PromonadCompCat P H.
Definition A := ArrowPromonadRoundTrip E.MC E.A.
Definition flip : P (BoolS,BoolS) := Lift E.flip.
Definition reset : P (BoolS,BoolS) := Lift E.reset.

Example sequence_native (b : bool)
  : lower (@comp R BoolS BoolS BoolS reset flip) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example sequence_noncommuting (b : bool)
  : lower (@comp R BoolS BoolS BoolS reset flip) b <>
      lower (@comp R BoolS BoolS BoolS flip reset) b.
Proof. destruct b; vm_compute; discriminate. Qed.
Example context_native (b : bool)
  : lower (@arrow_context E.C R E.MC A
    (Arrow_hasArrow A) BoolS BoolS BoolS flip) b
    = negb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example pure_native (b : bool)
  : lower (@fmap E.C R A BoolS BoolS E.flip) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example lower_raise_native (b : bool)
  : ((FctPromonadLowerRaiseIso E.A).1 BoolS) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example raise_lower_native (b : bool)
  : lower ((FctPromonadRaiseLowerIso E.A).1 BoolS) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example lower_selected
  : @fmap R (@ComputationCat E.C E.K E.MC E.A)
      (FctPromonadLowerF E.A) BoolS BoolS flip = E.flip := eq_refl.
End Model.
