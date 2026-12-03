From Cats Require Import Instance.Bool.CocyclePairCyclicSampling
 Instance.Bool.CocyclePairPolynomialCoordinates Instance.Bool.CocyclePairDecomposition
 Instance.Bool.CocyclePairOrbits Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.

Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition S := BoolPairEndDecode ((false,true),(true,false)).

Example native_nilpotent_vector : BoolPairCyclicVector (BoolPairEndEncode N) = (false,true).
Proof. reflexivity. Qed.
Example native_swap_vector : BoolPairCyclicVector (BoolPairEndEncode S) = (true,false).
Proof. reflexivity. Qed.
Example native_diagonal_vector : BoolPairCyclicVector (BoolPairEndEncode P) = (true,true).
Proof. reflexivity. Qed.

Example native_nilpotent_sample p
  : BoolPairCyclicSample N (BoolPairPolynomialN N p) = (snd p, fst p).
Proof. destruct p as [u v]. destruct u,v; reflexivity. Qed.
Example native_swap_sample p
  : BoolPairCyclicSample S (BoolPairPolynomialN S p) = p.
Proof. destruct p as [u v]. destruct u,v; reflexivity. Qed.
Example native_diagonal_sample p
  : BoolPairCyclicSample P (BoolPairPolynomialN P p) = (xorb (fst p) (snd p), fst p).
Proof. destruct p as [u v]. destruct u,v; reflexivity. Qed.

Example native_nilpotent_basis_reverse
  : BoolPairEndAdj (BoolPairCyclicBasis BoolPairNilpotentCode) = ((false,true),(true,false)).
Proof. reflexivity. Qed.

Example given_commuting_maps h k
  (H : (N ∘Nv h) ≈N (h ∘Nv N)) (K : (N ∘Nv k) ≈N (k ∘Nv N))
  : h ≈N k ↔ BoolPairCyclicSample N h = BoolPairCyclicSample N k.
Proof. exact (bool_pair_cyclic_sample_eq_iff N ltac:(discriminate) ltac:(discriminate) h k H K). Qed.

(* Without commutation, one sample does not detect maps, even at a non-scalar base. *)
Example noncommuting_collision : BoolPairCyclicSample P IdN = BoolPairCyclicSample P S.
Proof. reflexivity. Qed.

Example swap_not_identity : ¬ S ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Proof.
  intro E. apply (fst (bool_pair_end_code_eq_iff _ _)) in E.
  unfold S in E. rewrite bool_pair_end_encode_decode in E. discriminate E.
Qed.

(* At a scalar base the same collision occurs even for commuting maps. *)
Example scalar_collision : BoolPairCyclicSample IdN IdN = BoolPairCyclicSample IdN S.
Proof. reflexivity. Qed.

Example scalar_commutation : (IdN ∘Nv S) ≈N (S ∘Nv IdN).
Proof.
  apply (snd (bool_pair_end_code_eq_iff _ _)). repeat rewrite bool_pair_end_encode_comp. reflexivity.
Qed.

Example sample_rewrite (a b h k : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (E : a ≈N b) (K : h ≈N k) : BoolPairCyclicSample a h = BoolPairCyclicSample b k.
Proof. setoid_rewrite (bool_pair_cyclic_sample_proper a b E h k K). reflexivity. Qed.
