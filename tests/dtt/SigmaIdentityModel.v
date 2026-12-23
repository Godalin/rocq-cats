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
  DTT.SigmaComparison
  DTT.SigmaIdentity.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.
Definition normalized := sigma_identity_candidate E model_sigma.
Definition alternate := sigma_identity_candidate E alternative_sigma.
Definition forward := sigma_identity_forward E model_sigma.
Definition inverse := sigma_identity_inverse E model_sigma.
Definition alternate_forward := sigma_identity_forward E alternative_sigma.
Definition alternate_inverse := sigma_identity_inverse E alternative_sigma.
Definition terms := sigma_identity_term E model_sigma pair[id]Tm[E].
Definition alternate_terms := sigma_identity_term E alternative_sigma pair[id]Tm[E].
Definition pairing := sigma_identity_pair E model_sigma
  (context_proj E B[id^+[E, A]]Ty[E]) (context_var E B[id^+[E, A]]Ty[E]).
Example base_native : (normalized.1.1 (true; (true; false))).1.1 = true.
Proof. reflexivity. Qed.
Example first_native : (normalized.1.1 (true; (true; false))).1.2 = true.
Proof. reflexivity. Qed.
Example inverse_first_native : (normalized.1.2.1 ((true; false); true)).2.1 = false.
Proof. reflexivity. Qed.
Example alternate_inverse_first_native : (alternate.1.2.1 ((true; false); true)).2.1 = false.
Proof. reflexivity. Qed.
Example rewrite_term : sigma_fst E normalized
    (sigma_compare_resp E (sigma_type_sub E id model_sigma) normalized pair[id]Tm[E])
    ≈S sigma_fst E normalized pair[id]Tm[E].
Proof. rewrite terms. reflexivity. Qed.
Example distinct_first : (normalized.1.1 (true; (false; true))).1.2 <>
    (normalized.1.1 (true; (true; false))).1.2.
Proof. change (false <> true). discriminate. Qed.
