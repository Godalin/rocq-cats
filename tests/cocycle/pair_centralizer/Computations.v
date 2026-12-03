From Cats Require Import Instance.Bool.CocyclePairCentralizer Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Section NativeForms.
Context (a b e f : bool).
Let d : BoolPairEndCode := ((a,b),(e,f)).
Example zero_form : BoolPairCentralizerForm BoolPairEndZero d = d.
Proof. reflexivity. Qed.
Example identity_form : BoolPairCentralizerForm BoolPairEndId d = d.
Proof. reflexivity. Qed.
Example projection_form : BoolPairCentralizerForm BoolPairEndProjection d = ((a,false),(false,f)).
Proof. reflexivity. Qed.
Example nilpotent_form : BoolPairCentralizerForm BoolPairNilpotentCode d = ((a,false),(e,a)).
Proof. reflexivity. Qed.
Example swap_form : BoolPairCentralizerForm ((false,true),(true,false)) d = ((a,b),(b,a)).
Proof. reflexivity. Qed.
Example cycle_form : BoolPairCentralizerForm ((false,true),(true,true)) d = ((a,b),(b,xorb a b)).
Proof. reflexivity. Qed.
End NativeForms.
Definition N := BoolPairEndDecode BoolPairNilpotentCode.
Definition P := BoolPairEndDecode BoolPairEndProjection.
Definition S := BoolPairEndDecode ((false,true),(true,false)).
Definition InputCode : BoolPairEndCode := ((true,true),(true,true)).
Definition Commuter := BoolPairCentralizerN N InputCode.
Example actual_commutes := bool_pair_centralizer_sound N InputCode.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (false,true).
Example native_actual_commuter : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (Commuter 2 Triangle) = (true,true).
Proof. reflexivity. Qed.
Example outside_projection_family : ¬ (∃ d : BoolPairEndCode, S ≈N BoolPairCentralizerN P d).
Proof.
 intro E. pose proof (snd (bool_pair_centralizer_iff P S) E) as C.
 apply (fst (bool_pair_end_code_eq_iff _ _)) in C. discriminate C.
Qed.
Section Unknown.
Context (a a' b : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (E : a ≈N a') (K : (a ∘Nv b) ≈N (b ∘Nv a)) (d : BoolPairEndCode).
Example actual_rewrite : BoolPairCentralizerN a d ≈N BoolPairCentralizerN a' d.
Proof. setoid_rewrite E. reflexivity. Qed.
Example supplied_map_recovery := bool_pair_centralizer_complete a b K.
Example native_selected_data : BoolPairCentralizerN a d =
 BoolPairEndDecode (BoolPairCentralizerCode (BoolPairEndEncode a) d).
Proof. reflexivity. Qed.
End Unknown.
