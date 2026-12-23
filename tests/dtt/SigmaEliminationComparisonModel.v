From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Section.
From Cats Require Import
  DTT.CwF
  DTT.Context.Section
  DTT.Sigma
  DTT.SigmaComparison
  DTT.SigmaElimination
  DTT.SigmaEliminationComparison.
From CatsTests.dtt Require Import UnitModel SigmaModel SigmaEliminationModel.
Local Existing Instance EC.
Definition context_comparison := sigma_context_iso E model_sigma alternative_sigma.
Example stored_forward : context_comparison.1 = join_alt ∘r split_map.
Proof. reflexivity. Qed.
Example stored_backward : context_comparison.2.1 = join_map ∘r split_map.
Proof. reflexivity. Qed.
Example changed_native : (context_comparison.1 (true; (false; true))).2.2 = false.
Proof. reflexivity. Qed.
Example same_base_native : (context_comparison.1 (true; (false; true))).1 = true.
Proof. reflexivity. Qed.
Example backward_native : (context_comparison.2.1 (true; (false; true))).2.2 = true.
Proof. reflexivity. Qed.
Definition over_base := sigma_context_base E model_sigma alternative_sigma.
Definition coordinates := sigma_context_coordinates E model_sigma alternative_sigma.
Definition context_identity := sigma_context_id E model_sigma.
Definition context_composition := sigma_context_comp E model_sigma alternative_sigma model_sigma.
Definition section_comparison := sigma_context_term E model_sigma alternative_sigma pair.
Definition boundary := sigma_elim_compare_boundary E model_sigma alternative_sigma P.
Definition transported := sigma_elim_compare_branch_resp E model_sigma alternative_sigma P boundary branch.
Definition alternative_elimination := sigma_elim_resp E alternative_sigma
  P[(sigma_context_iso E alternative_sigma model_sigma).1]Ty[E] transported.
Definition compatibility := sigma_elim_compare E model_sigma alternative_sigma P boundary branch.
Example original_value_native : eliminated (true; (true; false)) = true.
Proof. reflexivity. Qed.
Example alternative_value_native : alternative_elimination (true; (true; false)) = true.
Proof. reflexivity. Qed.
Example alternative_false_native : alternative_elimination (true; (false; true)) = false.
Proof. reflexivity. Qed.

From CatsTests.dtt Require Import SigmaEliminationSubstitutionModel.
Definition varying_boundary := sigma_elim_compare_boundary E model_sigma alternative_sigma
  SigmaEliminationSubstitutionModel.motive.
Definition varying_compatibility := sigma_elim_compare E model_sigma alternative_sigma
  SigmaEliminationSubstitutionModel.motive varying_boundary SigmaEliminationSubstitutionModel.branch.
Definition varying_true := varying_compatibility (true; (true; false)).
Definition varying_false := varying_compatibility (false; (false; true)).
Definition varying_boundary_independence := sigma_elim_compare_branch_boundary E
  model_sigma alternative_sigma SigmaEliminationSubstitutionModel.motive.
Example comparison_not_native_identity
  : ~ @eq bool (context_comparison.1 (true; (false; true))).2.2 true.
Proof. change (false <> true). discriminate. Qed.
