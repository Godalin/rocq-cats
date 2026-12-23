From Cats Require Import
  Cat.Core
  Cat.Profunctor.Promonad.StrongConjugationComparison.
From Cats.Set.Category Require Import Promonad.
From Cats Require Import Data.Bool.Group.
From CatsTests.profunctor Require Import PromonadStrongConjugationCoherence PromonadRelativeConjugation.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope ob_scope.
Module State.
Module S := PromonadStrongConjugationCoherence.Model.
Module M := S.M.
Module B := S.B.
Definition left := StrongPromonadRelativeLeftHom M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.E B.boundary M.S.HC B.HS.
Definition right := StrongPromonadRelativeRightHom M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.D S.boundaryD M.S.HC B.HS.
Definition criterion := strong_promonad_relative_hom_iff M.S.MC M.P M.P M.H M.H IdN M.pure M.sequencing
  B.SP B.SP B.Ha B.HS M.E B.boundary M.D S.boundaryD M.S.HC B.HS.
Definition context := promonad_relative_boundary_context M.S.MC M.P M.H B.SP B.HS M.E B.boundary M.D S.boundaryD.
Example left_reset : left.1.1 (tt,tt) M.reset (false,false) = (true,false) := eq_refl.
Example right_reset : right.1.1 (tt,tt) M.reset (false,false) = (false,false) := eq_refl.
Lemma not_equal : (left ≈S right) → False.
Proof. intro H. exact (PromonadRelativeConjugation.State.different_conjugations H). Qed.
End State.
Module Central.
Module B := PromonadRelativeConjugation.Central.B.
Module S := State.M.S.
Definition SP := ConstPromonadStrength S.MC BoolS_Monoid.
Definition HS := ConstPromonadIsStrength S.MC BoolS_Monoid.
Definition Ha := prof_strength_hom_id (SP := SP).
Definition I := PromonadRelativeConjugation.Central.I.
Lemma HE (Z X : S.C) : @HomEq B.K (Z ⊗ X) (Z ⊗ X)
  (B.E.1 (Z ⊗ X)) ((prof_strength (S := SP) Z) (B.E.1 X)).
Proof. reflexivity. Qed.
Lemma HD (Z X : S.C) : @HomEq B.K (Z ⊗ X) (Z ⊗ X)
  (I.1 (Z ⊗ X)) ((prof_strength (S := SP) Z) (I.1 X)).
Proof. reflexivity. Qed.
Definition left := StrongPromonadRelativeLeftHom S.MC B.P B.P B.H B.H IdN B.pure B.sequencing
  SP SP Ha HS B.E HE S.HC HS.
Definition right := StrongPromonadRelativeRightHom S.MC B.P B.P B.H B.H IdN B.pure B.sequencing
  SP SP Ha HS I HD S.HC HS.
Lemma equal : left ≈S right.
Proof. exact PromonadRelativeConjugation.Central.equality. Qed.
Definition auto := StrongPromonadRelativeAuto S.MC B.P B.P B.H B.H IdN B.pure B.sequencing
  SP SP Ha HS B.E HE I HD equal.
Definition context := strong_promonad_relative_auto_context S.MC B.P B.P B.H B.H IdN B.pure B.sequencing
  SP SP Ha HS B.E HE I HD equal.
Definition inverse_context := strong_promonad_relative_auto_inverse_context S.MC B.P B.P B.H B.H IdN B.pure B.sequencing
  SP SP Ha HS B.E HE I HD equal.
Example auto_forward : auto.1 tt = true := eq_refl.
Example auto_inverse : (auto.2 tt).1 = true := eq_refl.
Example nonidentity : auto.1 tt <> @id B.K tt.
Proof. discriminate. Qed.
Definition Q := MakeStrongProf B.P SP.
Definition O := StrongPromonadMonoidObj S.MC S.HC Q B.H HS.
Definition pair := @prof_comp_inject S.C S.C S.C Q Q tt tt
  (@hasProfCompCoend S.C S.C S.C Q Q (S.HC Q Q) tt tt) tt (true,false).
Definition mapped := @ProfCompMapN S.C S.C S.C Q Q Q Q (S.HC Q Q) (S.HC Q Q) left.1.1 left.1.1.
Example full_left : left.1.1 (tt,tt) ((m[O]).1 (tt,tt) pair) = true.
Proof. vm_compute; reflexivity. Qed.
Example full_right : (m[O]).1 (tt,tt) (mapped (tt,tt) pair) = true.
Proof. vm_compute; reflexivity. Qed.
End Central.

Module CompleteRight.
Module C := Central.
Definition mapped := @ProfCompMapN C.S.C C.S.C C.S.C C.Q C.Q C.Q C.Q
  (C.S.HC C.Q C.Q) (C.S.HC C.Q C.Q) C.right.1.1 C.right.1.1.
Example full_left : C.right.1.1 (tt,tt) ((m[C.O]).1 (tt,tt) C.pair) = true.
Proof. vm_compute; reflexivity. Qed.
Example full_right : (m[C.O]).1 (tt,tt) (mapped (tt,tt) C.pair) = true.
Proof. vm_compute; reflexivity. Qed.
End CompleteRight.
