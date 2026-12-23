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
  DTT.SigmaSubstitution.
From CatsTests.dtt Require Import UnitModel SigmaModel.
Local Existing Instance EC.
Definition reindexed := sigma_type_sub E Neg model_sigma.
Example selected_codes : is_sigma_type E A[Neg]Ty[E] S[Neg]Ty[E] B[Neg^+[E, A]]Ty[E].
Proof. exact reindexed. Defined.
Definition actual_square := sigma_reindex_square E Neg model_sigma.
Definition actual_inverse := sigma_reindex_inverse_square E Neg model_sigma.
Example first_native : ((reindexed.1.1 (true; (true; false))).1).2 = true.
Proof. reflexivity. Qed.
Example base_native : (reindexed.1.1 (true; (true; false))).1.1 = true.
Proof. reflexivity. Qed.
Example inverse_native : (reindexed.1.2.1 ((true; true); false)).2.1 = true.
Proof. reflexivity. Qed.
Example true_branch_square
  : (((Neg^+[E, A])^+[E, B]) ∘ reindexed.1.1) (true; (true; false))
      ≈S ((false; true); false).
Proof. exact (snd actual_square (true; (true; false))). Qed.
Example false_branch_square
  : (((Neg^+[E, A])^+[E, B]) ∘ reindexed.1.1) (false; (false; true))
      ≈S ((true; false); true).
Proof. exact (snd actual_square (false; (false; true))). Qed.
Example inverse_second_native : (reindexed.1.2.1 ((true; true); false)).2.2 = false.
Proof. reflexivity. Qed.
Example inverse_false_native : (reindexed.1.2.1 ((false; false); true)).2.2 = true.
Proof. reflexivity. Qed.
Definition other_reindexed := sigma_type_sub E Neg alternative_sigma.
Example other_square := sigma_reindex_square E Neg alternative_sigma.
Definition model_pair_square := sigma_type_sub_pair E Neg model_sigma
  (context_proj E B[Neg^+[E, A]]Ty[E]) (context_var E B[Neg^+[E, A]]Ty[E]).
Example other_inverse_false_native
  : (other_reindexed.1.2.1 ((false; false); true)).2.2 = false.
Proof. reflexivity. Qed.

From Cats.Set Require Import Constant.
Definition collapse : BoolS →r BoolS := @const_resp BoolS BoolS false.
Definition collapsed := sigma_type_sub E collapse model_sigma.
Example collapse_keeps_new_base : (collapsed.1.1 (true; (true; false))).1.1 = true.
Proof. reflexivity. Qed.
Example collapse_old_base
  : collapse ((collapsed.1.1 (true; (true; false))).1.1) = false.
Proof. reflexivity. Qed.
Definition collapse_square := sigma_reindex_square E collapse model_sigma.
