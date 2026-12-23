From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback
  DTT.Sigma
  DTT.SigmaComparison
  DTT.SigmaSubstitution
  DTT.SigmaComparisonSubstitution.
From CatsTests.dtt Require Import UnitModel SigmaModel SigmaSubstitutionModel.
Local Existing Instance EC.
Definition neg_square := sigma_context_sub_square E Neg model_sigma alternative_sigma.
Definition neg_inverse := sigma_context_sub_inverse_square E Neg model_sigma alternative_sigma.
Definition neg_terms := sigma_compare_sub E Neg model_sigma alternative_sigma pair.
Definition collapse_square := sigma_context_sub_square E collapse model_sigma alternative_sigma.
Definition collapse_inverse := sigma_context_sub_inverse_square E collapse model_sigma alternative_sigma.
Definition collapse_terms := sigma_compare_sub E collapse model_sigma alternative_sigma pair.
Definition left := sigma_compare_resp E (sigma_type_sub E Neg model_sigma)
  (sigma_type_sub E Neg alternative_sigma) pair[Neg]Tm[E].
Definition right := (sigma_compare_resp E model_sigma alternative_sigma pair)[Neg]Tm[E].
Example first_left : (left false).1 = true.
Proof. reflexivity. Qed.
(* The deep reindexed coordinate is compared only by its specified equality. *)
Definition second_left_specified := neg_terms true.
Example second_right : (right true).2 = false.
Proof. reflexivity. Qed.
Example changed_value : (right true).2 <> (pair[Neg]Tm[E] true).2.
Proof. change (false <> true). discriminate. Qed.
Example rewrite_comparison : sigma_fst E (sigma_type_sub E Neg alternative_sigma) left
  ≈S sigma_fst E (sigma_type_sub E Neg alternative_sigma) right.
Proof. unfold left, right. rewrite neg_terms. reflexivity. Qed.
