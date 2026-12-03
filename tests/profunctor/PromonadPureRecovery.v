From Cats Require Import Cat.Core Cat.Profunctor.Promonad.PureRecovery.
From CatsTests.profunctor Require Import PromonadInverse.
Module Model.
Module A := PromonadInverse.Model.
Definition m (X Y : A.B.S.C) := A.I.1 (X,Y).
Definition HF := @isFct A.K A.K A.F.
Definition N := PromonadGivenPureN A.B.Q A.B.Q A.B.M.H A.B.M.H m HF A.pure.
Definition HN (X : A.B.S.C) : @HomEq A.K X X (N X) (@id A.K X) := reflexivity _.
Definition recovered := PromonadComparisonRecoveredN A.B.Q A.B.Q A.B.M.H A.B.M.H m HF N HN.
Definition pure := promonad_comparison_recovery_pure A.B.Q A.B.Q A.B.M.H A.B.M.H m HF N HN.
Example component_retained (X Y : A.B.S.C) : recovered (X,Y) = m X Y := eq_refl.
Example reset_computes (b : bool) : recovered (tt,tt) A.B.M.E.reset b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example sequence_computes (b : bool)
  : recovered (tt,tt) (@comp A.K tt tt tt A.B.M.E.reset A.B.M.E.flip) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example reverse_sequence_computes (b : bool)
  : recovered (tt,tt) (@comp A.K tt tt tt A.B.M.E.flip A.B.M.E.reset) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
End Model.
