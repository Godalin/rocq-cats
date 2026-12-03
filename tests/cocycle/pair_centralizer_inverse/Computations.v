From Cats Require Import Instance.Bool.CocyclePairCentralizerInverse Instance.Bool.CocycleModel
 Cat.Core Cat.Isomorphism Cat.Functor.Core Cat.Natural.
Section NativeFlags.
Context (a b e f : bool).
Let d : BoolPairEndCode := ((a,b),(e,f)).
Example zero_flag : BoolPairCentralizerDet BoolPairEndZero d = BoolPairEndDet d.
Proof. reflexivity. Qed.
Example identity_flag : BoolPairCentralizerDet BoolPairEndId d = BoolPairEndDet d.
Proof. reflexivity. Qed.
Example projection_flag : BoolPairCentralizerDet BoolPairEndProjection d = andb a f.
Proof. reflexivity. Qed.
Example nilpotent_flag : BoolPairCentralizerDet BoolPairNilpotentCode d = a.
Proof. reflexivity. Qed.
Example swap_flag : BoolPairCentralizerDet ((false,true),(true,false)) d = xorb a b.
Proof. reflexivity. Qed.
Example cycle_flag : BoolPairCentralizerDet ((false,true),(true,true)) d = orb a b.
Proof. reflexivity. Qed.
End NativeFlags.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition Z := BoolPairEndDecode BoolPairEndZero.
Definition InputCode : BoolPairEndCode := ((true,true),(true,true)).
Definition Positive : BoolPairCentralizerDet (BoolPairEndEncode N) InputCode = true := eq_refl.
Definition Inverse := bool_pair_centralizer_inverse N InputCode Positive.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example native_reverse : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (Inverse.1 2 Triangle) = (true,true).
Proof. reflexivity. Qed.
Example original_reverse_commutes := bool_pair_centralizer_reverse_sound N InputCode Positive.
Example actual_rewrite : (N ∘Nv Inverse.1) ≈N (Inverse.1 ∘Nv N).
Proof. setoid_rewrite (bool_pair_centralizer_reverse_sound N InputCode Positive). reflexivity. Qed.
Example singular_commutes : (N ∘Nv Z) ≈N (Z ∘Nv N).
Proof. apply (snd (bool_pair_end_code_eq_iff _ _)). reflexivity. Qed.
Example singular_excluded : ¬ (∃ d : BoolPairEndCode, Z ≈N BoolPairCentralizerN N d ∧
 BoolPairCentralizerDet (BoolPairEndEncode N) d = true).
Proof.
 intro E. pose proof (snd (bool_pair_centralizer_invertible_iff N Z) E) as [_ H].
 pose proof (bool_pair_end_inverse_det Z H) as K. discriminate K.
Qed.
Section Unknown.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel) (d : BoolPairEndCode)
 (D D' : BoolPairCentralizerDet (BoolPairEndEncode a) d = true).
Example original_selected_inverse : (bool_pair_centralizer_inverse a d D).1 =
 BoolPairEndDecode (BoolPairEndAdj (BoolPairCentralizerCode (BoolPairEndEncode a) d)).
Proof. reflexivity. Qed.
Example independent_law_data : (bool_pair_centralizer_inverse a d D).1 =
 (bool_pair_centralizer_inverse a d D').1.
Proof. reflexivity. Qed.
Example any_given_reverse (K : @is_iso (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ (BoolPairCentralizerN a d))
 : (bool_pair_centralizer_inverse a d D).1 ≈N K.1.
Proof. exact (bool_pair_centralizer_inverse_selected a d D K). Qed.
End Unknown.
