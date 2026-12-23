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
  DTT.SigmaSubstitution
  DTT.SigmaComposition.
From CatsTests.dtt Require Import UnitModel SigmaModel SigmaSubstitutionModel.
Local Existing Instance EC.
Definition comparison := sigma_composition_iso E Neg collapse model_sigma.
Definition alternate := sigma_composition_iso E Neg collapse alternative_sigma.
Definition base := sigma_composition_base E Neg collapse model_sigma.
Definition upper := sigma_composition_upper E Neg collapse model_sigma.
Definition alternate_base := sigma_composition_base E Neg collapse alternative_sigma.
Definition alternate_upper := sigma_composition_upper E Neg collapse alternative_sigma.
Definition square := sigma_composition_square E Neg collapse model_sigma comparison.1 base upper.
Definition unique := sigma_composition_unique E Neg collapse model_sigma comparison.1 base upper.
Definition inverse_square := sigma_composition_inverse_square E Neg collapse model_sigma comparison.1 base upper.
Definition alternate_square := sigma_composition_square E Neg collapse alternative_sigma alternate.1 alternate_base alternate_upper.
Definition pairs := sigma_composition_pair E Neg collapse model_sigma comparison.1 base upper
  (context_proj E B[Neg^+[E, A]]Ty[E][collapse^+[E, A[Neg]Ty[E]]]Ty[E])
  (context_var E B[Neg^+[E, A]]Ty[E][collapse^+[E, A[Neg]Ty[E]]]Ty[E]).
Example kept_base : (comparison.1 ((false; true); false)).1.1 = false.
Proof. reflexivity. Qed.
Example kept_first : (comparison.1 ((false; true); false)).1.2 = true.
Proof. reflexivity. Qed.
Example alternate_first : (alternate.1 ((false; true); false)).1.2 = true.
Proof. reflexivity. Qed.
Example inverse_base : (comparison.2.1 ((false; true); false)).1.1 = false.
Proof. reflexivity. Qed.
Example upper_base : (((@comp SetCat BoolS BoolS BoolS Neg collapse)^+[E, A])^+[E, B]
  (comparison.1 ((false; true); false))).1.1 = true.
Proof. reflexivity. Qed.
Example different_base : (comparison.1 ((false; true); false)).1.1 <>
    (((@comp SetCat BoolS BoolS BoolS Neg collapse)^+[E, A])^+[E, B] (comparison.1 ((false; true); false))).1.1.
Proof. change (false <> true). discriminate. Qed.
Definition presentation_independence := sigma_composition_candidate_independent E Neg collapse model_sigma alternative_sigma.
Example rewrite_boundary : comparison.1 ≈ alternate.1.
Proof. rewrite presentation_independence. reflexivity. Qed.
