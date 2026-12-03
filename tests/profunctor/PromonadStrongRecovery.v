From Cats Require Import Cat.Core Cat.Profunctor.Promonad.StrongRecovery.
From CatsTests.profunctor Require Import PromonadPureRecovery PromonadMorphism.
Local Open Scope monoidal_scope.
Module Model.
Module T := PromonadPureRecovery.Model.
Module E := PromonadMorphism.Model.
Definition a := StrongPromonadRecoveredMap T.A.B.S.MC T.A.B.Q T.A.B.Q
  T.A.B.M.H T.A.B.M.H T.A.B.M.HS T.A.B.M.HS T.m T.HF T.N T.HN T.A.strength.
Definition diagrams := strong_promonad_recovered_hom T.A.B.S.MC T.A.B.Q T.A.B.Q
  T.A.B.M.H T.A.B.M.H T.A.B.M.HS T.A.B.M.HS T.m T.HF T.N T.HN T.A.strength T.A.B.S.HC.
Example original_component (X Y : T.A.B.S.C) : a.1 (X,Y) = T.m X Y := eq_refl.
Example original_context : a.2 = T.A.strength := eq_refl.
Definition mapped := @ProfCompMapN T.A.B.S.C T.A.B.S.C T.A.B.S.C
  T.A.B.Q T.A.B.Q T.A.B.Q T.A.B.Q (T.A.B.S.HC T.A.B.Q T.A.B.Q)
  (T.A.B.S.HC T.A.B.Q T.A.B.Q) a.1 a.1.
Example full_left : a.1 (tt,tt) ((m[T.A.B.O]).1 (tt,tt) E.pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Example full_right : (m[T.A.B.O]).1 (tt,tt) (mapped (tt,tt) E.pair) true = true.
Proof. vm_compute; reflexivity. Qed.
Example nonidentity : a.1 (tt,tt) T.A.B.M.E.reset true <> T.A.B.M.E.reset true.
Proof. vm_compute; discriminate. Qed.
End Model.
