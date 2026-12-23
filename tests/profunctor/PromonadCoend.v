From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.Coend
  Cat.Profunctor.Associator
  Cat.Profunctor.Compose
  Algebra.Monoid.Category.
From Cats.Set.Category Require Import
  Core
  Coend
  Promonad.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadOps
  StrongCoherence.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** Actual generated coends over a genuinely small base carry a
    noncommuting effect monoid. No universal large-base model is asserted. *)
Module Model.
Module S := SmallModel.
Module E := Effects.
Definition P := ConstPromonadOps S.C E.M.
Definition H := PromonadOps_hasPromonadOps P.
Definition SP : HasProfStrength (MC := S.MC) P := ConstPromonadStrength S.MC E.M.
#[local] Existing Instance SP.
Definition HS := ConstPromonadIsStrength S.MC E.M.
Program Definition choice
    (Q P : Fct ((S.C^op) ×C S.C) (SetCat@{Set Set _ _}))
  : HasProfComp S.C S.C S.C Q P
  := {|hasProfCompCoend X Y := SetCat_Coend S.C (ProfCompKernel Q P X Y)|}.
#[local] Existing Instance choice.
Definition m := PromonadCompN P H.
Definition associativity := promonad_coend_mul_assoc P H.
Definition strength := promonad_coend_mul_strength S.MC P H SP HS.
Definition pair (x y : E.M) : (P ∘Pr P) (tt,tt) := ιPr[P; P; tt] (x,y).
Definition left x y z : (P ∘Pr P) (tt,tt)
  := ProfCompMapN IdN m (tt,tt) (ιPr[P; P ∘Pr P; tt] (pair x y,z)).
Definition right x y z : (P ∘Pr P) (tt,tt)
  := ProfCompMapN m IdN (tt,tt)
      (prof_associator P P P
        (ιPr[P; P ∘Pr P; tt] (pair x y,z))).

Example pair_computes (b : bool) : m (tt,tt) (pair E.flip E.reset) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example pair_noncommuting (b : bool)
  : m (tt,tt) (pair E.flip E.reset) b <> m (tt,tt) (pair E.reset E.flip) b.
Proof. destruct b; vm_compute; discriminate. Qed.
Example left_computes (b : bool) : m (tt,tt) (left E.flip E.reset E.flip) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example right_computes (b : bool) : m (tt,tt) (right E.flip E.reset E.flip) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example strength_computes (b : bool)
  : m (tt,tt)
      (@prof_strength S.C S.MC (P ∘Pr P) (ProfCompStrength S.MC P P)
        tt tt tt (pair E.flip E.reset)) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
End Model.
