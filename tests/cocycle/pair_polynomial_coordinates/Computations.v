From Cats Require Import Instance.Bool.CocyclePairPolynomialCoordinates
 Instance.Bool.CocyclePairDecomposition Instance.Bool.CocyclePairOrbits
 Instance.Bool.CocycleModel Cat.Core Cat.Functor.Core Cat.Natural.

Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition S := BoolPairEndDecode ((false,true),(true,false)).
Definition P := BoolPairEndDecode BoolPairEndProjection.

Example native_nilpotent p : BoolPairPolynomialCoord N (BoolPairPolynomialN N p) = p.
Proof. destruct p as [u v]. destruct u,v; reflexivity. Qed.

Example native_swap p : BoolPairPolynomialCoord S (BoolPairPolynomialN S p) = p.
Proof. destruct p as [u v]. destruct u,v; reflexivity. Qed.

Example native_diagonal p : BoolPairPolynomialCoord P (BoolPairPolynomialN P p) = p.
Proof. destruct p as [u v]. destruct u,v; reflexivity. Qed.

Example original_map_retained (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  : BoolPairPolynomialN a (false,true) = a.
Proof. reflexivity. Qed.

Example unknown_native_nilpotent (u v : bool)
  : BoolPairPolynomialCoordCode BoolPairNilpotentCode
      ((u,false),(v,u)) = (xorb u (andb v false), v).
Proof. reflexivity. Qed.

Example nilpotent_reconstruct h (H : (N ∘Nv h) ≈N (h ∘Nv N))
  : BoolPairPolynomialN N (BoolPairPolynomialCoord N h) ≈N h.
Proof. exact (bool_pair_polynomial_reconstruct N ltac:(discriminate) ltac:(discriminate) h H). Qed.

Example unique_nilpotent p q : BoolPairPolynomialN N p ≈N BoolPairPolynomialN N q ↔ p = q.
Proof. exact (bool_pair_polynomial_unique N ltac:(discriminate) ltac:(discriminate) p q). Qed.

(* Scalars really identify distinct parameter pairs. *)
Example scalar_collision
  : BoolPairPolynomialN (BoolPairEndDecode BoolPairEndZero) (false,false) ≈N
    BoolPairPolynomialN (BoolPairEndDecode BoolPairEndZero) (false,true).
Proof. reflexivity. Qed.

Example scalar_parameters_distinct : (false,false) <> (false,true).
Proof. discriminate. Qed.

Example actual_rewrite p q (E : p = q)
  : BoolPairPolynomialN N p ≈N BoolPairPolynomialN N q.
Proof. rewrite E. reflexivity. Qed.

Example map_rewrite (a b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  p (E : a ≈N b) : BoolPairPolynomialN a p ≈N BoolPairPolynomialN b p.
Proof. setoid_rewrite E. reflexivity. Qed.

Example coordinate_rewrite (a b h k : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (E : a ≈N b) (K : h ≈N k)
  : BoolPairPolynomialCoord a h = BoolPairPolynomialCoord b k.
Proof.
  setoid_rewrite (bool_pair_polynomial_coord_proper a b E h k K). reflexivity.
Qed.
