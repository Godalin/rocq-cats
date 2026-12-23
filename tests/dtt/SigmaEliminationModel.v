From Cats.Set Require Import Constant.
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
  DTT.SigmaElimination.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.
Definition P : Ty E (BoolS ▹[E] S) := @const_resp _ Codes first_code.
Program Definition result : Tm E (BoolS ▹[E] S) P
  := MakeSectionS_resp (λ x, x.2.1) {|section_proper := _|}.
Next Obligation.
  destruct x as [x [a b]], y as [y [c d]], p as [p [q r]].
  cbn in p. destruct p. cbn in q. exact q.
Qed.
Definition branch := result[model_sigma.1.2.1]Tm[E].
Definition eliminated := sigma_elim_resp E model_sigma P branch.
Example generic_eta : eliminated ≈S result.
Proof. apply sigma_elim_η. Qed.
Example generic_beta : eliminated[model_sigma.1.2.1]Tm[E] ≈S branch.
Proof. apply sigma_elim_β. Qed.
Example uniquely_determined : result ≈S eliminated.
Proof. apply sigma_elim_unique. reflexivity. Qed.
Example at_true : sigma_elim_at E model_sigma P branch (pair^Sec[E, S]).1 true = true.
Proof. reflexivity. Qed.
Example at_false : sigma_elim_at E model_sigma P branch (pair^Sec[E, S]).1 false = false.
Proof. reflexivity. Qed.
Example stored_inverse : sigma_elim_resp E alternative_sigma P
    result[alternative_sigma.1.2.1]Tm[E] ≈S result.
Proof. apply sigma_elim_η. Qed.
