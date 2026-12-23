From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats Require Import
  DTT.CwF
  DTT.Sigma
  DTT.SigmaComparison.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.
Definition compared := sigma_compare_resp E model_sigma alternative_sigma pair.
Example compared_false_native : (compared false).2 = false.
Proof. reflexivity. Qed.
Example compared_true_native : (compared true).2 = false.
Proof. reflexivity. Qed.
Example changed_native : ~ @eq bool (compared false).2 (pair false).2.
Proof. change (false <> true). discriminate. Qed.
Example coordinates_kept : sigma_split_resp E alternative_sigma compared
  ≈S sigma_split_resp E model_sigma pair.
Proof. apply sigma_compare_split. Qed.
Example identity_comparison : sigma_compare_resp E model_sigma model_sigma pair ≈S pair.
Proof. apply sigma_compare_id. Qed.
Example inverse_comparison : sigma_compare_resp E alternative_sigma model_sigma compared ≈S pair.
Proof. apply sigma_compare_inv. Qed.
Example three_candidate_path : sigma_compare_resp E alternative_sigma model_sigma compared
  ≈S sigma_compare_resp E model_sigma model_sigma pair.
Proof. apply sigma_compare_comp. Qed.
Example pairing_compatible : compared ≈S sigma_pair E alternative_sigma a b.
Proof. apply sigma_compare_pair. Qed.
Example first_kept : sigma_fst E alternative_sigma compared ≈S sigma_fst E model_sigma pair.
Proof. apply sigma_compare_fst. Qed.
