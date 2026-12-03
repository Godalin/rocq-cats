From Cats Require Import Instance.Bool.CocyclePairStableInverseCriterion Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode ((false,false),(false,true)).
Definition B := BoolPairEndDecode ((false,false),(true,true)).
Definition Z := BoolPairEndDecode BoolPairEndZero.
Ltac finite_eq := apply (snd (bool_pair_end_code_eq_iff _ _)); reflexivity.
Example no_commute_sandwich : ((B ∘Nv A) ∘Nv B) ≈N B.
Proof. finite_eq. Qed.
Example no_commute_cancel : (BoolPairIterateN A 3 ∘Nv B) ≈N BoolPairIterateN A 2.
Proof. finite_eq. Qed.
Example commute_missing : ¬ ((A ∘Nv B) ≈N (B ∘Nv A)).
Proof. intro E. apply (fst (bool_pair_end_code_eq_iff _ _)) in E. discriminate E. Qed.
Example no_sandwich_commute : (Z ∘Nv A) ≈N (A ∘Nv Z).
Proof. finite_eq. Qed.
Example no_sandwich_cancel : (BoolPairIterateN Z 3 ∘Nv A) ≈N BoolPairIterateN Z 2.
Proof. finite_eq. Qed.
Example sandwich_missing : ¬ (((A ∘Nv Z) ∘Nv A) ≈N A).
Proof. intro E. apply (fst (bool_pair_end_code_eq_iff _ _)) in E. discriminate E. Qed.
Example no_cancel_commute : (A ∘Nv Z) ≈N (Z ∘Nv A).
Proof. finite_eq. Qed.
Example no_cancel_sandwich : ((Z ∘Nv A) ∘Nv Z) ≈N Z.
Proof. finite_eq. Qed.
Example cancel_missing : ¬ ((BoolPairIterateN A 3 ∘Nv Z) ≈N BoolPairIterateN A 2).
Proof. intro E. apply (fst (bool_pair_end_code_eq_iff _ _)) in E. discriminate E. Qed.
Example original_candidate :
 (A ∘Nv BoolPairStableInverseN A) ≈N (BoolPairStableInverseN A ∘Nv A) ∧
 ((BoolPairStableInverseN A ∘Nv A) ∘Nv BoolPairStableInverseN A) ≈N BoolPairStableInverseN A ∧
 (BoolPairIterateN A 3 ∘Nv BoolPairStableInverseN A) ≈N BoolPairIterateN A 2.
Proof. apply (snd (bool_pair_stable_inverse_iff A (BoolPairStableInverseN A))). reflexivity. Qed.
Section Unknown.
Context (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (C : (a ∘Nv b) ≈N (b ∘Nv a)) (S : ((b ∘Nv a) ∘Nv b) ≈N b)
 (T : (BoolPairIterateN a 3 ∘Nv b) ≈N BoolPairIterateN a 2).
Example actual_rewrite : b ≈N BoolPairStableInverseN a.
Proof. setoid_rewrite (bool_pair_stable_inverse_unique a b C S T). reflexivity. Qed.
End Unknown.
