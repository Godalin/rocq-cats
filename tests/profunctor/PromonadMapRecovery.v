From Cats Require Import Cat.Core Cat.Profunctor.Promonad.MapRecovery.
From CatsTests.profunctor Require Import PromonadInverse.
Module Model.
Module A := PromonadInverse.Model.
Definition m (X Y : A.B.S.C) := A.I.1 (X,Y).
Definition recovered := PromonadRecoveredN A.B.Q A.B.Q A.B.M.H A.B.M.H m
  (@isFct A.K A.K A.F) A.pure.
Definition compare := PromonadRecoveredCompareIso A.B.Q A.B.Q A.B.M.H A.B.M.H m
  (@isFct A.K A.K A.F) A.pure.
Example component_retained (X Y : A.B.S.C) : recovered (X,Y) = m X Y := eq_refl.
Example reset_computes (b : bool) : recovered (tt,tt) A.B.M.E.reset b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example sequence_computes (b : bool)
  : recovered (tt,tt) (@comp A.K tt tt tt A.B.M.E.reset A.B.M.E.flip) b = true.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example reverse_sequence_computes (b : bool)
  : recovered (tt,tt) (@comp A.K tt tt tt A.B.M.E.flip A.B.M.E.reset) b = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Example inverse_computes (b : bool) : (compare.2 tt).1 b = b.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma original_map : recovered ≈N A.I.1.
Proof. intros [X Y] f. reflexivity. Qed.
End Model.
