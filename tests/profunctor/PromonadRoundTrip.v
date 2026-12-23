From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.RoundTrip.
From Cats.Set.Category Require Import
  Core
  Promonad.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadOps.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** The existing noncommuting effect model returns without losing order,
    selecting a new value, or changing the named inverse. *)
Module Model.
Module E := Effects.
Definition F := PromonadPureF E.O E.H.
Definition R := PromonadReturn E.O E.H.
Definition up := PromonadReturnRaiseN E.O E.H.
Definition down := PromonadReturnLowerN E.O E.H.
Definition SP := ConstPromonadStrength E.MC E.M.
Definition HS := ConstPromonadIsStrength E.MC E.M.
Definition RS := PromonadReturnStrength E.MC E.O E.H SP HS.
Definition x : R (BoolS,BoolS) := up (BoolS,BoolS) E.flip.
Definition y : R (BoolS,BoolS) := up (BoolS,BoolS) E.reset.
Definition seq (a b : R (BoolS,BoolS)) : R (BoolS,BoolS)
  := @promonad_seq E.C R (FctHasPromonadOps F) BoolS BoolS BoolS a b.

Example selected_inverse
  : ((PromonadReturnIso E.O E.H).2 (BoolS,BoolS)).1 = down (BoolS,BoolS)
  := eq_refl.
Example original_value_preserved : down (BoolS,BoolS) x = E.flip := eq_refl.
Example sequence_computes (b : bool) : down (BoolS,BoolS) (seq x y) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example order_preserved (b : bool)
  : down (BoolS,BoolS) (seq x y) b <> down (BoolS,BoolS) (seq y x) b.
Proof. destruct b; vm_compute; discriminate. Qed.
Example inverse_computes (b : bool)
  : down (BoolS,BoolS) (up (BoolS,BoolS) E.flip) b = negb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example context_computes (b : bool)
  : down (BoolS,BoolS)
      (@prof_strength E.C E.MC R RS BoolS BoolS BoolS x) b = negb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
End Model.
