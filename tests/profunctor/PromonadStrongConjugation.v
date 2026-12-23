From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.StrongConjugation.
From Cats.Set.Category Require Import Promonad.
From CatsTests.profunctor Require Import PromonadConjugationCoherence.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.
Module Model.
Module B := PromonadConjugationCoherence.Model.
Definition SP := ConstPromonadStrength B.S.MC B.M.
Definition HS := ConstPromonadIsStrength B.S.MC B.M.
Definition Ha := prof_strength_hom_id (SP := SP).
Lemma boundary (Z X : B.S.C)
  : @HomEq B.K (Z ⊗ X) (Z ⊗ X) (B.E.1 (Z ⊗ X)) ((prof_strength (S := SP) Z) (B.E.1 X)).
Proof. intros [x y]. split; reflexivity. Qed.
Definition a := StrongPromonadConjugateMap B.S.MC B.P B.P B.H B.H IdN B.pure B.sequencing
  SP SP Ha HS B.E boundary.
Definition diagrams := strong_promonad_conjugate_hom B.S.MC B.P B.P B.H B.H IdN B.pure B.sequencing
  SP SP Ha HS B.E boundary B.S.HC HS.
Definition inverse_boundary := promonad_conjugate_inverse_context B.S.MC B.P B.H SP HS B.E boundary.
Definition Q := MakeStrongProf B.P SP.
Definition O := StrongPromonadMonoidObj B.S.MC B.S.HC Q B.H HS.
Definition pair := @prof_comp_inject B.S.C B.S.C B.S.C Q Q tt tt
  (@hasProfCompCoend B.S.C B.S.C B.S.C Q Q (B.S.HC Q Q) tt tt) tt (B.flip1,B.reset).
Definition mapped := @ProfCompMapN B.S.C B.S.C B.S.C Q Q Q Q (B.S.HC Q Q) (B.S.HC Q Q) a.1 a.1.
Example original_operation (f : B.P (tt,tt)) (s : B.State)
  : a.1 (tt,tt) f s = B.aE (tt,tt) f s := eq_refl.
Example full_left : a.1 (tt,tt) ((m[O]).1 (tt,tt) pair) (false,false) = (true,false).
Proof. vm_compute; reflexivity. Qed.
Example full_right : (m[O]).1 (tt,tt) (mapped (tt,tt) pair) (false,false) = (true,false).
Proof. vm_compute; reflexivity. Qed.
End Model.
