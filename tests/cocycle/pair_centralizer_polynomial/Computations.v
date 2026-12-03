From Cats Require Import Instance.Bool.CocyclePairCentralizerPolynomial
 Instance.Bool.CocyclePairDecomposition Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural.

Definition N := BoolPairEndDecode BoolPairNilpotentCode.

Lemma nilpotent_nonzero : ¬ N ≈N BoolPairEndDecode BoolPairEndZero.
Proof.
  intro H. apply (fst (bool_pair_end_code_eq_iff _ _)) in H.
  repeat rewrite bool_pair_end_encode_decode in H. discriminate H.
Qed.

Lemma nilpotent_nonidentity : ¬ N ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Proof.
  intro H. apply (fst (bool_pair_end_code_eq_iff _ _)) in H.
  unfold N in H. rewrite bool_pair_end_encode_decode in H. discriminate H.
Qed.

Example all_nilpotent_commuting_maps h
  : (N ∘Nv h) ≈N (h ∘Nv N) ↔
    h ≈N BoolPairEndDecode BoolPairEndZero ∨ h ≈N IdN ∨ h ≈N N ∨ h ≈N BoolPairSumN N IdN.
Proof. exact (bool_pair_commuting_polynomial N nilpotent_nonzero nilpotent_nonidentity h). Qed.

Example nilpotent_commutant_comm (h k : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (H : (N ∘Nv h) ≈N (h ∘Nv N)) (K : (N ∘Nv k) ≈N (k ∘Nv N)) : (h ∘Nv k) ≈N (k ∘Nv h).
Proof. exact (bool_pair_commutant_comm N nilpotent_nonzero nilpotent_nonidentity h k H K). Qed.

(* The scalar boundary really admits noncommuting members. *)
Example scalar_boundary
  : BoolPairEndComp BoolPairNilpotentCode ((false,true),(true,false)) <>
    BoolPairEndComp ((false,true),(true,false)) BoolPairNilpotentCode.
Proof. discriminate. Qed.

Example native_fourth_map
  : BoolPairEndEncode (BoolPairSumN N IdN) = ((true,false),(true,true)).
Proof. reflexivity. Qed.
