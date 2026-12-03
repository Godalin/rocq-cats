From Cats Require Import Instance.Bool.CocyclePairCentralizerClosure Instance.Bool.CocycleModel
 Instance.Bool.CocyclePairCanonicalDecomposition Cat.Core Cat.Functor.Core Cat.Natural.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition CodeH : BoolPairEndCode := ((true,true),(true,true)).
Definition CodeK : BoolPairEndCode := ((false,false),(true,false)).
Definition MemberH := BoolPairCentralizerN N CodeH.
Definition MemberK := BoolPairCentralizerN N CodeK.
Example native_product_coordinate : BoolPairCentralizerCoord N (MemberH ∘Nv MemberK) = BoolPairNilpotentCode.
Proof. reflexivity. Qed.
Example native_sum_coordinate : BoolPairCentralizerCoord N (BoolPairSumN MemberH MemberK) = BoolPairEndId.
Proof. reflexivity. Qed.
Example native_stable_inverse_coordinate : BoolPairCentralizerCoord N (BoolPairStableInverseN MemberH) =
 ((true,false),(true,true)).
Proof. reflexivity. Qed.
Example original_product := bool_pair_centralizer_comp N CodeH CodeK.
Example original_sum := bool_pair_centralizer_sum N CodeH CodeK.
Example original_stable_inverse := bool_pair_centralizer_stable_inverse N CodeH.
Example original_identity := bool_pair_centralizer_identity N.
Example original_zero := bool_pair_centralizer_zero N.
Definition GivenInverse := bool_pair_centralizer_inverse N CodeH eq_refl.
Example units_sum_not_invertible : ¬ is_cocycle_homotopy_equiv (BoolPairSumN MemberH MemberH).
Proof.
 intro E. pose proof (bool_pair_end_inverse_det _ E) as D. discriminate D.
Qed.
Example actual_rewrite : (MemberH ∘Nv MemberK) ≈N
 BoolPairCentralizerN N (BoolPairCentralizerCoord N (MemberH ∘Nv MemberK)).
Proof. setoid_rewrite (bool_pair_centralizer_comp N CodeH CodeK). reflexivity. Qed.
Section Unknown.
Context (a a' h h' : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (E : a ≈N a') (K : h ≈N h').
Example coordinate_rewrite : BoolPairCentralizerCoord a h = BoolPairCentralizerCoord a' h'.
Proof. setoid_rewrite (bool_pair_centralizer_coord_proper a a' E h h' K). reflexivity. Qed.
Example native_selected_frame : BoolPairCentralizerCoord a h =
 BoolPairEndComp (BoolPairEndComp (BoolPairConjugator (BoolPairEndEncode a)) (BoolPairEndEncode h))
 (BoolPairEndAdj (BoolPairConjugator (BoolPairEndEncode a))).
Proof. reflexivity. Qed.
End Unknown.
