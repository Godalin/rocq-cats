From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.OfMonoid.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadMonoid.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** Extract the actual generated-coend model and rebuild it. Compare
    selected maps and computations, never the stored law records. *)
Module Model.
Module B := PromonadMonoid.Model.
Definition H
  := MonoidHasPromonadOps B.S.MC B.S.HC B.Q
    (MonoidObj_hasMonoidObj B.O).
Definition HS
  := MonoidPromonadIsStrength B.S.MC B.S.HC B.Q
    (MonoidObj_hasMonoidObj B.O).
Definition R
  := MonoidPromonadOps B.S.MC B.S.HC B.Q (MonoidObj_hasMonoidObj B.O).
Definition O := StrongPromonadMonoidObj B.S.MC B.S.HC B.Q H HS.
Definition A
  := ArrowOfPromonadOps B.S.MC B.Q H
    (StrongProf_hasProfStrength B.Q) HS.
Definition unit_comparison
  := monoid_promonad_reassemble_unit B.S.MC B.S.HC B.Q
    (MonoidObj_hasMonoidObj B.O).
Definition mul_comparison
  := monoid_promonad_reassemble_mul B.S.MC B.S.HC B.Q
    (MonoidObj_hasMonoidObj B.O).
Example selected_parent
  : PromonadOpsToFct R = (B.Q : Fct ((B.S.C^op) ×C B.S.C) SetCat) := eq_refl.
Example selected_operations
  : PromonadOps_hasPromonadOps R = H
  := eq_refl.
Example pure_selected
  : @promonad_pure B.S.C B.Q H tt tt tt = (e[B.O]).1 (tt,tt) (Lift tt) := eq_refl.
Definition pair (x y : B.Q (tt,tt))
  := @prof_comp_inject B.S.C B.S.C B.S.C B.Q B.Q tt tt
      (@hasProfCompCoend B.S.C B.S.C B.S.C B.Q B.Q (B.S.HC B.Q B.Q) tt tt) tt (x,y).
Example extracted_sequence (b : bool)
  : (@promonad_seq B.S.C B.Q H tt tt tt B.M.E.flip B.M.E.reset) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example extracted_noncommuting (b : bool)
  : (@promonad_seq B.S.C B.Q H tt tt tt B.M.E.flip B.M.E.reset) b <>
    (@promonad_seq B.S.C B.Q H tt tt tt B.M.E.reset B.M.E.flip) b.
Proof. destruct b; vm_compute; discriminate. Qed.
Example rebuilt_unit (b : bool) : (e[O]).1 (tt,tt) (Lift tt) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example rebuilt_mul (b : bool)
  : (m[O]).1 (tt,tt) (pair B.M.E.flip B.M.E.reset) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example extracted_context (b : bool)
  : (@arrow_context B.S.C (PromonadCompCat B.Q H) B.S.MC A
    (Arrow_hasArrow A) tt tt tt B.M.E.flip) b
    = negb b.
Proof. destruct b; vm_compute; reflexivity. Qed.
End Model.
