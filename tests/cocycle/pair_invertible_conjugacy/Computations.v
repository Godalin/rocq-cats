From Cats Require Import Instance.Bool.CocyclePairInvertibleConjugacy Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural Algebra.Monoid.Conjugation.
Definition S := BoolPairEndDecode ((true,false),(true,true)).
Definition R := BoolPairEndDecode ((true,true),(true,false)).
Definition I := BoolPairInvertibleConjugatingIso S.
Example shear_normal : @fmap _ _ (EndMonoidConjugationF I) tt tt S ≈N
 BoolPairEndDecode ((false,true),(true,false)).
Proof. apply bool_pair_invertible_actual_conjugacy. reflexivity. Qed.
Example reverse_cycle_normal : @fmap _ _ (EndMonoidConjugationF (BoolPairInvertibleConjugatingIso R)) tt tt R ≈N
 BoolPairEndDecode ((false,true),(true,true)).
Proof. apply bool_pair_invertible_actual_conjugacy. reflexivity. Qed.
Example order_two : (S ∘Nv S) ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example order_three : ((R ∘Nv R) ∘Nv R) ≈N (IdN : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example native_reverse_roundtrip : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((I.2.1 ∘Nv I.1) 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example native_normal : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((@fmap _ _ (EndMonoidConjugationF I) tt tt S) 2 Triangle) = (false,true).
Proof. reflexivity. Qed.
Example actual_rewrite : @fmap _ _ (EndMonoidConjugationF I) tt tt S ≈N
 BoolPairEndDecode ((false,true),(true,false)).
Proof. setoid_rewrite shear_normal. reflexivity. Qed.
Fail Definition cycle_not_order_two : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 ((R ∘Nv R) 2 Triangle) = (true,false) := eq_refl.
Section Unknown.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel).
Example stored_inverse : (BoolPairInvertibleConjugatingIso a).2.1 = BoolPairEndDecode
 (BoolPairEndAdj (BoolPairInvertibleConjugator (BoolPairEndEncode a))).
Proof. reflexivity. Qed.
End Unknown.
