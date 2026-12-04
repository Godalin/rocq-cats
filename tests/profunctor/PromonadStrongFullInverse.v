From Cats Require Import Cat.Core Cat.Profunctor.Promonad.StrongFullInverse.
From CatsTests.profunctor Require Import PromonadFullInverse PromonadMorphism.
Local Open Scope monoidal_scope.
Module Model.
Module M := PromonadFullInverse.Model.
Module A := M.A.
Module E := PromonadMorphism.Model.
Definition a : StrongProfHomS (MC := A.B.S.MC) A.B.Q A.B.Q := (A.I.1; A.strength).
Definition inverse := StrongPromonadFullInverseMap A.B.S.MC A.B.Q A.B.Q
  A.B.M.H A.B.M.H a A.pure A.sequencing M.H.
Definition iso := StrongPromonadFullMonoidIso A.B.S.MC A.B.Q A.B.Q
  A.B.M.H A.B.M.H a A.pure A.sequencing M.H A.B.S.HC A.B.M.HS A.B.M.HS.
Example original_forward : iso.1.1 = a := eq_refl.
Example original_backward : ((iso.2).1).1 = inverse := eq_refl.
Example selected_preimage (f : A.B.Q (tt,tt))
  : inverse.1 (tt,tt) f = (fst M.H tt tt f).1 := eq_refl.
Definition mapped := @ProfCompMapN A.B.S.C A.B.S.C A.B.S.C
  A.B.Q A.B.Q A.B.Q A.B.Q (A.B.S.HC A.B.Q A.B.Q)
  (A.B.S.HC A.B.Q A.B.Q) inverse.1 inverse.1.
Example full_left : inverse.1 (tt,tt) ((m[A.B.O]).1 (tt,tt) E.pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Example full_right : (m[A.B.O]).1 (tt,tt) (mapped (tt,tt) E.pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Definition inverse_diagrams := strong_promonad_full_inverse_hom A.B.S.MC A.B.Q A.B.Q
  A.B.M.H A.B.M.H a A.pure A.sequencing M.H A.B.S.HC A.B.M.HS A.B.M.HS.
End Model.
