From Cats Require Import Cat.Core Cat.Profunctor.Promonad.StrongCancellation.
From CatsTests.profunctor Require Import PromonadMapCancellation PromonadMorphism.
Local Open Scope monoidal_scope.
Module Model.
Module M := PromonadMapCancellation.Model.
Module E := PromonadMorphism.Model.
Definition composite_strength := prof_strength_hom_comp
  (SP := StrongProf_hasProfStrength M.A.B.Q)
  (SQ := StrongProf_hasProfStrength M.A.B.Q)
  (SR := StrongProf_hasProfStrength M.A.B.Q) M.A.I.1 M.E.M.a.1
  M.A.strength M.E.M.erase_strength.
Definition inner := StrongPromonadCancelledInner M.A.B.S.MC M.A.B.Q M.A.B.Q M.A.B.Q
  M.A.B.M.H M.A.B.M.H M.E.M.a.1 M.A.I.1 composite_strength
  M.A.pure M.A.sequencing M.M.faithful M.A.strength.
Definition inner_diagrams := strong_promonad_cancelled_inner_hom M.A.B.S.MC M.A.B.Q M.A.B.Q M.A.B.Q
  M.A.B.M.H M.A.B.M.H M.A.B.M.H M.E.M.a.1 M.A.I.1 M.cu M.cm composite_strength
  M.A.pure M.A.sequencing M.M.faithful M.A.strength M.A.B.S.HC M.A.B.M.HS M.A.B.M.HS.
Definition Q := MakeStrongProf M.T.Q M.T.SQ.
Definition outer seed := StrongPromonadCancelledOuter M.T.B.S.MC M.T.B.Q Q Q
  M.T.B.M.H M.T.HQ M.T.a IdN M.T.strength M.T.pure M.T.sequencing (M.T.full seed) M.T.strength.
Definition outer_diagrams seed := strong_promonad_cancelled_outer_hom M.T.B.S.MC M.T.B.Q Q Q
  M.T.B.M.H M.T.HQ M.T.HQ M.T.a IdN M.T.pure M.T.sequencing M.T.strength
  M.T.pure M.T.sequencing (M.T.full seed) M.T.strength M.T.B.S.HC
  (M.T.descended seed) (M.T.descended seed).
Example retained_inner : inner.1 = M.E.M.a.1 := eq_refl.
Example retained_outer seed (f : Q (tt,tt)) : (outer seed).1 (tt,tt) f = f := eq_refl.
Definition mapped := @ProfCompMapN M.A.B.S.C M.A.B.S.C M.A.B.S.C
  M.A.B.Q M.A.B.Q M.A.B.Q M.A.B.Q (M.A.B.S.HC M.A.B.Q M.A.B.Q)
  (M.A.B.S.HC M.A.B.Q M.A.B.Q) inner.1 inner.1.
Example full_left : inner.1 (tt,tt) ((m[M.A.B.O]).1 (tt,tt) E.pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Example full_right : (m[M.A.B.O]).1 (tt,tt) (mapped (tt,tt) E.pair) true = true.
Proof. vm_compute; reflexivity. Qed.
End Model.
