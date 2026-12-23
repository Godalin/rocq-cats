From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.Monoid.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import
  PromonadCoend
  StrongCoherence.

Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** Package the actual generated-coend effect model, retaining its selected
    carrier/strength/operations. Multiplication still does not commute. *)
Module Model.
Module M := PromonadCoend.Model.
Module S := SmallModel.
Definition Q : @StrongProf _ S.MC := MakeStrongProf M.P M.SP.
Definition O := StrongPromonadMonoidObj S.MC S.HC Q M.H M.HS.
Example selected_carrier : (O : @Ob (@StrongProfCat _ S.MC)) = Q := eq_refl.
Example selected_strength
  : StrongProf_hasProfStrength (O : @Ob (@StrongProfCat _ S.MC)) = M.SP
  := eq_refl.
Example selected_multiplication
  : (m[O]).1 = @PromonadCompN S.C M.P M.H (S.HC Q Q) := eq_refl.
Definition left_law
  := monoid_obj_unit_l (@isMonoidObj _ _ _ (MonoidObj_hasMonoidObj O)).
Definition right_law
  := monoid_obj_unit_r (@isMonoidObj _ _ _ (MonoidObj_hasMonoidObj O)).
Definition assoc_law
  := monoid_obj_assoc (@isMonoidObj _ _ _ (MonoidObj_hasMonoidObj O)).

Example unit_computes (b : bool) : (e[O]).1 (tt,tt) (Lift tt) b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example multiplication_computes (b : bool)
  : (m[O]).1 (tt,tt)
      (@prof_comp_inject S.C S.C S.C Q Q tt tt
        (@hasProfCompCoend S.C S.C S.C Q Q (S.HC Q Q) tt tt) tt
        (M.E.flip,M.E.reset)) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example multiplication_noncommuting (b : bool)
  : (m[O]).1 (tt,tt)
      (@prof_comp_inject S.C S.C S.C Q Q tt tt
        (@hasProfCompCoend S.C S.C S.C Q Q (S.HC Q Q) tt tt) tt
        (M.E.flip,M.E.reset)) b <>
    (m[O]).1 (tt,tt)
      (@prof_comp_inject S.C S.C S.C Q Q tt tt
        (@hasProfCompCoend S.C S.C S.C Q Q (S.HC Q Q) tt tt) tt
        (M.E.reset,M.E.flip)) b.
Proof. destruct b; vm_compute; discriminate. Qed.
End Model.
