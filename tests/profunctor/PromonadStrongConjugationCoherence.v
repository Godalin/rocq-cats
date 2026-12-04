From Cats Require Import Cat.Core Cat.Profunctor.Promonad.StrongConjugationCoherence.
From CatsTests.profunctor Require Import PromonadStrongConjugation.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.
Module Model.
Module B := PromonadStrongConjugation.Model.
Module M := B.B.
Lemma boundaryD (Z X : M.S.C)
  : @HomEq M.K (Z ⊗ X) (Z ⊗ X) (M.D.1 (Z ⊗ X)) ((prof_strength (S := B.SP) Z) (M.D.1 X)).
Proof. intros [x y]. split; reflexivity. Qed.
Definition twice := StrongPromonadConjugateTwiceMap M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.E B.boundary M.D boundaryD.
Definition combined := StrongPromonadConjugateCombinedMap M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.E B.boundary M.D boundaryD.
Definition composition := strong_promonad_conjugate_comp M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.E B.boundary M.D boundaryD.
Definition undo := StrongPromonadConjugateUndoMap M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.E B.boundary.
Definition undo_law := strong_promonad_conjugate_undo M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.E B.boundary.
Definition inverse_context := promonad_boundary_inv_context M.S.MC M.P M.H B.SP B.HS M.E B.boundary.
Definition undo_diagrams := strong_promonad_conjugate_hom M.S.MC M.P M.P M.H M.H M.aE M.HuE M.HmE
  B.SP B.SP B.a.2 B.HS (PromonadBoundaryInv M.P M.H M.E) inverse_context M.S.HC B.HS.
Example twice_reset : twice.1 (tt,tt) M.reset (false,false) = (false,true) := eq_refl.
Example combined_reset : combined.1 (tt,tt) M.reset (false,false) = (false,true) := eq_refl.
Example undo_reset : undo.1 (tt,tt) M.reset (false,false) = (false,false) := eq_refl.
Definition computation_undo := PromonadConjugateUndoIso M.P M.P M.H M.H IdN M.pure M.sequencing M.E.
Example undo_comparison_inverse (s : M.State) : (computation_undo.2 tt).1 s = s := eq_refl.
End Model.
