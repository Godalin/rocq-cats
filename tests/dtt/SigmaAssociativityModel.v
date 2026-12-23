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
  DTT.SigmaPresentation
  DTT.SigmaAssociativity.
From CatsTests.dtt Require Import UnitModel SigmaModel SigmaSubstitutionModel SigmaConversionModel.
Local Existing Instance EC.
Definition left := sigma_associativity_left E Neg collapse Neg model_sigma.
Definition right := sigma_associativity_right E Neg collapse Neg model_sigma.
Definition forward := sigma_associativity_forward E Neg collapse Neg model_sigma.
Definition inverse := sigma_associativity_inverse E Neg collapse Neg model_sigma.
Definition square := sigma_associativity_inverse_square E Neg collapse Neg model_sigma.
Definition alternate_forward := sigma_associativity_forward E Neg collapse Neg alternative_sigma.
Definition alternate_inverse := sigma_associativity_inverse E Neg collapse Neg alternative_sigma.
Example left_base : (left.1 ((false; true); false)).1.1 = false.
Proof. reflexivity. Qed.
Example right_base : (right.1 ((false; true); false)).1.1 = false.
Proof. reflexivity. Qed.
Example left_first : (left.1 ((false; true); false)).1.2 = true.
Proof. reflexivity. Qed.
Example right_first : (right.1 ((false; true); false)).1.2 = true.
Proof. reflexivity. Qed.
Example inverse_base : (left.2.1 ((false; true); false)).1.1 = false.
Proof. reflexivity. Qed.
Example distinct_first : (left.1 ((false; false); true)).1.2 <>
    (left.1 ((false; true); false)).1.2.
Proof. change (false <> true). discriminate. Qed.
Example rewrite_paths : left.1 ≈ right.1.
Proof. rewrite forward. reflexivity. Qed.

Definition triple_base := sigma_associativity_base E Neg collapse Neg model_sigma.
Definition branch_pair := sigma_associativity_pair E Neg collapse Neg model_sigma
  (context_proj E B[Neg^+[E, A]]Ty[E][collapse^+[E, A[Neg]Ty[E]]]Ty[E]
    [Neg^+[E, A[Neg]Ty[E][collapse]Ty[E]]]Ty[E])
  (context_var E B[Neg^+[E, A]]Ty[E][collapse^+[E, A[Neg]Ty[E]]]Ty[E]
    [Neg^+[E, A[Neg]Ty[E][collapse]Ty[E]]]Ty[E]).

(* Nonidentical code flags and independent Type-valued equality tokens. *)
Local Existing Instance FC.
Definition alias_false := sigma_presentation_iso F aliases_converted alias_candidate e_result.
Definition alias_true := sigma_presentation_iso F aliases_converted alias_candidate e_result_alt.
Definition alias_witness := sigma_presentation_witness_independent F
  aliases_converted alias_candidate e_result e_result_alt.
Definition self_boundary : S1 ≈S S1 := λ x, (eq_refl, true).
Definition alias_comp := sigma_presentation_comp F aliases_converted alias_candidate aliases_converted
  e_result (symmetry e_result) self_boundary.
Definition alias_id := sigma_presentation_id F aliases_converted self_boundary.
Definition alias_base := sigma_presentation_base F aliases_converted alias_candidate e_result.
Definition alias_square := sigma_presentation_inverse_square F aliases_converted alias_candidate e_result.
Example token_false : snd (e_result true) = false.
Proof. reflexivity. Qed.
Example token_true : snd (e_result_alt true) = true.
Proof. reflexivity. Qed.
Example tokens_distinct : snd (e_result true) <> snd (e_result_alt true).
Proof. change (false <> true). discriminate. Qed.
Example rewrite_witness : alias_false.1 ≈ alias_true.1.
Proof. rewrite alias_witness. reflexivity. Qed.
