From Cats Require Import Instance.Bool.CocyclePairBicommutant
 Instance.Bool.CocyclePairDecomposition Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural.

Definition Z := BoolPairEndDecode BoolPairEndZero.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition P := BoolPairEndDecode BoolPairEndProjection.

(* A scalar commutant contains all maps; its double commutant does not. *)
Example zero_commutes_projection : (Z ∘Nv P) ≈N (P ∘Nv Z).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)).
  repeat rewrite bool_pair_end_encode_comp. reflexivity.
Qed.

Example nilpotent_not_in_zero_bicommutant
  : ¬ (∀ h : BoolPairCocycleModel ⇒ BoolPairCocycleModel,
      (Z ∘Nv h) ≈N (h ∘Nv Z) → (N ∘Nv h) ≈N (h ∘Nv N)).
Proof.
  intro H. pose proof (H P zero_commutes_projection) as K.
  apply (fst (bool_pair_end_code_eq_iff _ _)) in K.
  repeat rewrite bool_pair_end_encode_comp in K. discriminate K.
Qed.

Example fourth_map_in_bicommutant (a h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (a ∘Nv h) ≈N (h ∘Nv a))
  : (BoolPairSumN a IdN ∘Nv h) ≈N (h ∘Nv BoolPairSumN a IdN).
Proof.
  apply (snd (bool_pair_bicommutant a (BoolPairSumN a IdN))).
  - right; right; right. reflexivity.
  - exact H.
Qed.

Example native_projection_test
  : BoolPairEndEncode (N ∘Nv P) = BoolPairEndZero.
Proof. reflexivity. Qed.

Example native_other_order : BoolPairEndEncode (P ∘Nv N) = BoolPairNilpotentCode.
Proof. reflexivity. Qed.

Example specified_rewrite (a b h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (E : b ≈N BoolPairSumN a IdN) (H : (a ∘Nv h) ≈N (h ∘Nv a))
  : (b ∘Nv h) ≈N (h ∘Nv b).
Proof. rewrite E. exact (fourth_map_in_bicommutant a h H). Qed.
