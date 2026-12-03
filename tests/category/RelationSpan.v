From Cats Require Import
  Cat.Core Cat.Morphism Cat.Product.Core Cat.RelationSpan Cat.Pullback
  Cat.Coequalizer Cat.RegularEpi Cat.RegularEpiKernelPair
  Topos.Core Topos.EffectiveEquivalence Topos.RelationSpan.

(** Raw input and respectfulness need no product choice. *)

Section RawSpan.
Context {C : Cat} {R A Q : C} (r s : Hom R A)
  (x x' y : Hom Q A) (F : x ≈ x') (M : relation_span r s x y).
Example actual_relation_rewrite : relation_span r s x' y.
Proof. setoid_rewrite <- F. exact M. Qed.
Example transported_factor
  : (relation_span_congr r s F (reflexivity y) M).1 = M.1 := eq_refl.
Context {D : C} (a : Hom D Q).
Example original_substitution_factor
  : (relation_span_subst r s M a).1 = M.1 ∘ a := eq_refl.
End RawSpan.

(** Both display conversions keep the original factor and relation object. *)

Section ProductDisplay.
Context {C : Cat} `{HP : !HasProduct C} {R A Q : C}
  (r s : Hom R A) (J : is_jointly_monic r s) (x y : Hom Q A)
  (M : relation_span r s x y) (N : is_factored_through ⟨r,s⟩ ⟨x,y⟩).
Example original_object : (RelationSpanSub r s J : C) = R := eq_refl.
Example original_pair : (sub_mono _ (RelationSpanSub r s J) : Hom R (A × A)) = ⟨r,s⟩ := eq_refl.
Example forward_factor : (relation_span_pair_factor r s M).1 = M.1 := eq_refl.
Example backward_factor : (pair_factor_relation_span r s N).1 = N.1 := eq_refl.
End ProductDisplay.

(** Quotient choices and UP mediation are reused, not chosen again. *)

Section OriginalQuotient.
Context (C : Topos) {R A Z : C} (r s : Hom R A) (J : is_jointly_monic r s)
  (ER : ∀ Q : C, Equivalence (@relation_span C R A r s Q))
  (h : Hom A Z) (L : h ∘ r ≈ h ∘ s).
Example original_quotient : RelationSpanQuotient r s J
  = EquivalenceQuotient (RelationSpanSub r s J) := eq_refl.
Example original_projection : relation_span_quotient r s J
  = equivalence_quotient (RelationSpanSub r s J) := eq_refl.
Example original_regular_up : (relation_span_quotient_regular r s J ER).2.2.2
  = equivalence_quotient_universal (RelationSpanSub r s J)
      (relation_span_sub_equivalence r s J ER) := eq_refl.
Example same_descent : (snd (relation_span_quotient_universal r s J ER) Z h L).1
  = relation_span_descend r s J ER h L := eq_refl.
Example beta_rewrite {Q : C} (a b : Hom Q A) (F : a ≈ b)
  : (relation_span_descend r s J ER h L ∘ relation_span_quotient r s J) ∘ a ≈ h ∘ b.
Proof. rewrite relation_span_descend_beta, F. reflexivity. Qed.
End OriginalQuotient.
