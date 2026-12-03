From Cats Require Import Cat.Core Cat.Profunctor.Promonad.ConjugationComparison.
From CatsTests.profunctor Require Import PromonadConjugationCoherence PromonadConjugationFull.
Module State.
Module M := PromonadConjugationCoherence.Model.
Definition criterion := promonad_relative_conjugate_fixed_iff M.P M.P M.H M.H IdN M.pure M.sequencing M.E M.D.
Definition commute := promonad_relative_conjugate_commute_iff M.P M.P M.H M.H IdN M.pure M.sequencing M.E M.D.
Definition relative := PromonadBoundaryComp M.P M.H M.E (PromonadBoundaryInv M.P M.H M.D).
Definition N := PromonadConjugateN M.P M.P M.H M.H IdN M.pure M.sequencing relative.
Example relative_forward : relative.1 tt (true,false) = (true,true) := eq_refl.
Example relative_inverse : (relative.2 tt).1 (true,false) = (false,false) := eq_refl.
Example relative_reset : N (tt,tt) M.reset (false,false) = (false,true) := eq_refl.
Lemma different_conjugations : (M.aE ≈N PromonadConjugateN M.P M.P M.H M.H IdN M.pure M.sequencing M.D) → False.
Proof. intro H. specialize (H (tt,tt) M.reset (false,false)). destruct H as [H _]. discriminate H. Qed.
Lemma relative_not_fixed : (N ≈N IdN) → False.
Proof. intro H. exact (different_conjugations (snd criterion H)). Qed.
End State.
Module Central.
Module B := PromonadConjugationFull.Positive.
Definition I : PromonadPureF B.P B.H ≅N PromonadPureF B.P B.H := (IdN; nat_id_iso _).
Definition left := PromonadConjugateN B.P B.P B.H B.H IdN B.pure B.sequencing B.E.
Definition right := PromonadConjugateN B.P B.P B.H B.H IdN B.pure B.sequencing I.
Lemma equality : left ≈N right.
Proof. intros XY x. transitivity x; [exact (B.fixed XY x)|symmetry; exact (promonad_conjugate_id B.P B.P B.H B.H IdN B.pure B.sequencing XY x)]. Qed.
Definition fixed := fst (promonad_relative_conjugate_fixed_iff B.P B.P B.H B.H IdN B.pure B.sequencing B.E I) equality.
Definition commute := fst (promonad_relative_conjugate_commute_iff B.P B.P B.H B.H IdN B.pure B.sequencing B.E I) equality.
Example distinct_boundaries : B.E.1 tt <> I.1 tt.
Proof. discriminate. Qed.
Example true_effect : left (tt,tt) true = true := eq_refl.
Example false_effect : right (tt,tt) false = false := eq_refl.
End Central.
