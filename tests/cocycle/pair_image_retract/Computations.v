From Cats Require Import Instance.Bool.CocyclePairImageRetract Instance.Bool.CocycleModel
 Cat.Core Cat.Functor.Core Cat.Natural.
Definition A := BoolPairEndDecode BoolPairNilpotentCode.
Definition P := BoolPairImageProjector A.
Definition Triangle := two_cocycle_triangle_resp (M := BoolPairMonoid) (true,false).
Example projector_keeps_image : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (P 2 Triangle) = (true,false).
Proof. reflexivity. Qed.
Example original_kills_image : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (A 2 Triangle) = (false,false).
Proof. reflexivity. Qed.
Example original_lands_in_image : (P ∘Nv A) ≈N A.
Proof. apply bool_pair_image_projector_map. reflexivity. Qed.
Example projector_rewrite : (P ∘Nv P) ≈N P.
Proof. setoid_rewrite (bool_pair_image_projector_idempotent A). reflexivity. Qed.
Fail Definition wrong_projector : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
 (P 2 Triangle) = (false,false) := eq_refl.
Section Unknown.
Context (a : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
 (X : Fct (Δ^op) SetCat@{Set Set _ _}) (x : X ⇒ BoolPairCocycleModel).
Example retained_factor : BoolPairImageRetractFactor a X x =
 (BoolPairRankOneRetractionN (BoolPairEndEncode a) ∘Nv x).
Proof. reflexivity. Qed.
Example fixed_factor := bool_pair_image_fixed_iff a X x.
Example unique_factor := bool_pair_image_retract_factor_unique a X x.
End Unknown.
