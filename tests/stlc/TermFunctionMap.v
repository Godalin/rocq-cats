From Cats Require Import
  STLC.TermFunctionMap
  STLC.TermCurryNaturality
  STLC.TermRepresentableCurry
  STLC.TermCartesianPresheaf
  STLC.TermPresheaf
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Functor.FiniteProducts
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.

(** * Actual Two-Sided Function Map Consumers *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** renaming_below *)

Section renaming_below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A D E T U V W : Ty B).
Let C := CtxCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let P (S : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh S.
Local Instance renaming_below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let duplicate (S : Ty B) : P S ⇒ P (ty_prod S S) :=
  TermProductPairN S S ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let project (S L : Ty B) : P (ty_prod S L) ⇒ P S :=
  PointwiseFstN (C^op) SetCat@{b e _ l} (P S) (P L) ∘Nv TermProductSplitN S L.
Context (d d' : P D ⇒ P A) (j : P E ⇒ P D) (g g' : P U ⇒ P V) (h : P V ⇒ P W).
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)) (a : Tm Γ (ty_prod A T)).
Let dom : P (ty_arr A U) ⇒ P (ty_arr (ty_prod A T) U) :=
  TermDomainMapN A (ty_prod A T) U (project A T).
Let both : P (ty_arr A U) ⇒ P (ty_arr (ty_prod A T) (ty_prod U U)) :=
  TermFunctionMapN A (ty_prod A T) U (ty_prod U U) (project A T) (duplicate U).
Let direct : P (ty_arr A U) ⇒ P (ty_arr (ty_prod A T) (ty_prod U U)) :=
  TermRepresentableCurryN (ty_arr A U) (ty_prod A T) (ty_prod U U)
    (duplicate U ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN (project A T))).

Example renaming_below_domain_lambda_native
  : dom Γ f = tm_lam (tm_app (f⟨(@ren_weaken B Γ (ty_prod A T))⟩) (tm_fst (# 𝟘))) := eq_refl.
Example renaming_below_identity_lambda_native
  : TermDomainMapN A A U IdN Γ f =
      tm_lam (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_below_two_stage_native
  : both Γ f = tm_lam (tm_pair
      (tm_app ((dom Γ f)⟨(@ren_weaken B Γ (ty_prod A T))⟩) (# 𝟘))
      (tm_app ((dom Γ f)⟨(@ren_weaken B Γ (ty_prod A T))⟩) (# 𝟘))) := eq_refl.
Example renaming_below_single_stage_native
  : direct Γ f = tm_lam (tm_pair
      (tm_app (f⟨(@ren_weaken B Γ (ty_prod A T))⟩) (tm_fst (# 𝟘)))
      (tm_app (f⟨(@ren_weaken B Γ (ty_prod A T))⟩) (tm_fst (# 𝟘)))) := eq_refl.
Example renaming_below_domain_beta
  : @carrier_equiv (P U Γ) (tm_app (dom Γ f) a) (tm_app f (tm_fst a)).
Proof. exact (term_domain_map_β A (ty_prod A T) U (project A T) f a). Qed.
Example renaming_below_both_beta
  : @carrier_equiv (P (ty_prod U U) Γ) (tm_app (both Γ f) a)
      (tm_pair (tm_app f (tm_fst a)) (tm_app f (tm_fst a))).
Proof. exact (term_function_map_β A (ty_prod A T) U (ty_prod U U)
  (project A T) (duplicate U) f a). Qed.
Example renaming_below_single_stage_comparison : both ≈N direct.
Proof. exact (term_function_map_curry A (ty_prod A T) U (ty_prod U U)
  (project A T) (duplicate U)). Qed.
Example renaming_below_interchange
  : (TermDomainMapN A (ty_prod A T) (ty_prod U U) (project A T) ∘Nv
      TermCodomainMapN A U (ty_prod U U) (duplicate U)) ≈N both.
Proof. exact (term_function_map_interchange A (ty_prod A T) U (ty_prod U U)
  (project A T) (duplicate U)). Qed.
Example renaming_below_domain_identity : TermDomainMapN A A U IdN ≈N IdN.
Proof. exact (term_domain_map_id A U). Qed.
Example renaming_below_domain_composition
  : TermDomainMapN A A U (project A A ∘Nv duplicate A) ≈N
      (TermDomainMapN (ty_prod A A) A U (duplicate A) ∘Nv
        TermDomainMapN A (ty_prod A A) U (project A A)).
Proof. exact (term_domain_map_comp A (ty_prod A A) A U (project A A) (duplicate A)). Qed.
Example renaming_below_both_identity : TermFunctionMapN A A U U IdN IdN ≈N IdN.
Proof. exact (term_function_map_id A U). Qed.
Example renaming_below_both_composition
  : TermFunctionMapN A E U W (d ∘Nv j) (h ∘Nv g) ≈N
      (TermFunctionMapN D E V W j h ∘Nv TermFunctionMapN A D U V d g).
Proof. exact (term_function_map_comp A D E U V W d j g h). Qed.
Example renaming_below_concrete_composition
  : TermFunctionMapN A A U U (project A A ∘Nv duplicate A) (project U U ∘Nv duplicate U) ≈N
      (TermFunctionMapN (ty_prod A A) A (ty_prod U U) U (duplicate A) (project U U) ∘Nv
        TermFunctionMapN A (ty_prod A A) U (ty_prod U U) (project A A) (duplicate U)).
Proof. exact (term_function_map_comp A (ty_prod A A) A U (ty_prod U U) U
  (project A A) (duplicate A) (duplicate U) (project U U)). Qed.
Example renaming_below_domain_actual_rewrite (H : d ≈N d')
  : (TermDomainMapN A D U d ∘Nv IdN) ≈N (TermDomainMapN A D U d' ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_below_both_actual_rewrite (H : d ≈N d') (K : g ≈N g')
  : (TermFunctionMapN A D U V d g ∘Nv IdN) ≈N
      (TermFunctionMapN A D U V d' g' ∘Nv IdN).
Proof. rewrite H, K. reflexivity. Qed.
Example renaming_below_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((both Γ f)⟨ρ⟩) (both Δ (f⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality both (fmap inclusion ρ) f) as H.
  change (TmEq@{b e _} (both Δ (f[RenSub ρ])) ((both Γ f)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_below_no_native_identity : TermDomainMapN A A U IdN Γ f = f := eq_refl.
Fail Definition renaming_below_no_native_two_stage : both Γ f = direct Γ f := eq_refl.
Fail Definition renaming_below_no_native_interchange
  : (TermDomainMapN A (ty_prod A T) (ty_prod U U) (project A T) ∘Nv
      TermCodomainMapN A U (ty_prod U U) (duplicate U)) Γ f = both Γ f := eq_refl.

Example renaming_below_projection_duplicate_identity
  : TermFunctionMapN A A U U (project A A ∘Nv duplicate A) (project U U ∘Nv duplicate U) ≈N IdN.
Proof.
  transitivity (TermFunctionMapN A A U U IdN IdN).
  - apply term_function_map_proper; intros Ξ t; apply tm_eq_product_β1.
  - exact (term_function_map_id A U).
Qed.
Fail Definition renaming_below_no_native_loop_identity
  : TermFunctionMapN A A U U (project A A ∘Nv duplicate A) (project U U ∘Nv duplicate U) Γ f = f
      := eq_refl.
End renaming_below.

(** ** renaming_above *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (A D E T U V W : Ty B).
Let C := CtxCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let P (S : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh S.
Local Instance renaming_above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let duplicate (S : Ty B) : P S ⇒ P (ty_prod S S) :=
  TermProductPairN S S ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let project (S L : Ty B) : P (ty_prod S L) ⇒ P S :=
  PointwiseFstN (C^op) SetCat@{b e _ l} (P S) (P L) ∘Nv TermProductSplitN S L.
Context (d d' : P D ⇒ P A) (j : P E ⇒ P D) (g g' : P U ⇒ P V) (h : P V ⇒ P W).
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)) (a : Tm Γ (ty_prod A T)).
Let dom : P (ty_arr A U) ⇒ P (ty_arr (ty_prod A T) U) :=
  TermDomainMapN A (ty_prod A T) U (project A T).
Let both : P (ty_arr A U) ⇒ P (ty_arr (ty_prod A T) (ty_prod U U)) :=
  TermFunctionMapN A (ty_prod A T) U (ty_prod U U) (project A T) (duplicate U).
Let direct : P (ty_arr A U) ⇒ P (ty_arr (ty_prod A T) (ty_prod U U)) :=
  TermRepresentableCurryN (ty_arr A U) (ty_prod A T) (ty_prod U U)
    (duplicate U ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN (project A T))).

Example renaming_above_domain_lambda_native
  : dom Γ f = tm_lam (tm_app (f⟨(@ren_weaken B Γ (ty_prod A T))⟩) (tm_fst (# 𝟘))) := eq_refl.
Example renaming_above_identity_lambda_native
  : TermDomainMapN A A U IdN Γ f =
      tm_lam (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_above_two_stage_native
  : both Γ f = tm_lam (tm_pair
      (tm_app ((dom Γ f)⟨(@ren_weaken B Γ (ty_prod A T))⟩) (# 𝟘))
      (tm_app ((dom Γ f)⟨(@ren_weaken B Γ (ty_prod A T))⟩) (# 𝟘))) := eq_refl.
Example renaming_above_single_stage_native
  : direct Γ f = tm_lam (tm_pair
      (tm_app (f⟨(@ren_weaken B Γ (ty_prod A T))⟩) (tm_fst (# 𝟘)))
      (tm_app (f⟨(@ren_weaken B Γ (ty_prod A T))⟩) (tm_fst (# 𝟘)))) := eq_refl.
Example renaming_above_domain_beta
  : @carrier_equiv (P U Γ) (tm_app (dom Γ f) a) (tm_app f (tm_fst a)).
Proof. exact (term_domain_map_β A (ty_prod A T) U (project A T) f a). Qed.
Example renaming_above_both_beta
  : @carrier_equiv (P (ty_prod U U) Γ) (tm_app (both Γ f) a)
      (tm_pair (tm_app f (tm_fst a)) (tm_app f (tm_fst a))).
Proof. exact (term_function_map_β A (ty_prod A T) U (ty_prod U U)
  (project A T) (duplicate U) f a). Qed.
Example renaming_above_single_stage_comparison : both ≈N direct.
Proof. exact (term_function_map_curry A (ty_prod A T) U (ty_prod U U)
  (project A T) (duplicate U)). Qed.
Example renaming_above_interchange
  : (TermDomainMapN A (ty_prod A T) (ty_prod U U) (project A T) ∘Nv
      TermCodomainMapN A U (ty_prod U U) (duplicate U)) ≈N both.
Proof. exact (term_function_map_interchange A (ty_prod A T) U (ty_prod U U)
  (project A T) (duplicate U)). Qed.
Example renaming_above_domain_identity : TermDomainMapN A A U IdN ≈N IdN.
Proof. exact (term_domain_map_id A U). Qed.
Example renaming_above_domain_composition
  : TermDomainMapN A A U (project A A ∘Nv duplicate A) ≈N
      (TermDomainMapN (ty_prod A A) A U (duplicate A) ∘Nv
        TermDomainMapN A (ty_prod A A) U (project A A)).
Proof. exact (term_domain_map_comp A (ty_prod A A) A U (project A A) (duplicate A)). Qed.
Example renaming_above_both_identity : TermFunctionMapN A A U U IdN IdN ≈N IdN.
Proof. exact (term_function_map_id A U). Qed.
Example renaming_above_both_composition
  : TermFunctionMapN A E U W (d ∘Nv j) (h ∘Nv g) ≈N
      (TermFunctionMapN D E V W j h ∘Nv TermFunctionMapN A D U V d g).
Proof. exact (term_function_map_comp A D E U V W d j g h). Qed.
Example renaming_above_concrete_composition
  : TermFunctionMapN A A U U (project A A ∘Nv duplicate A) (project U U ∘Nv duplicate U) ≈N
      (TermFunctionMapN (ty_prod A A) A (ty_prod U U) U (duplicate A) (project U U) ∘Nv
        TermFunctionMapN A (ty_prod A A) U (ty_prod U U) (project A A) (duplicate U)).
Proof. exact (term_function_map_comp A (ty_prod A A) A U (ty_prod U U) U
  (project A A) (duplicate A) (duplicate U) (project U U)). Qed.
Example renaming_above_domain_actual_rewrite (H : d ≈N d')
  : (TermDomainMapN A D U d ∘Nv IdN) ≈N (TermDomainMapN A D U d' ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_both_actual_rewrite (H : d ≈N d') (K : g ≈N g')
  : (TermFunctionMapN A D U V d g ∘Nv IdN) ≈N
      (TermFunctionMapN A D U V d' g' ∘Nv IdN).
Proof. rewrite H, K. reflexivity. Qed.
Example renaming_above_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((both Γ f)⟨ρ⟩) (both Δ (f⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality both (fmap inclusion ρ) f) as H.
  change (TmEq@{b e _} (both Δ (f[RenSub ρ])) ((both Γ f)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_above_no_native_identity : TermDomainMapN A A U IdN Γ f = f := eq_refl.
Fail Definition renaming_above_no_native_two_stage : both Γ f = direct Γ f := eq_refl.
Fail Definition renaming_above_no_native_interchange
  : (TermDomainMapN A (ty_prod A T) (ty_prod U U) (project A T) ∘Nv
      TermCodomainMapN A U (ty_prod U U) (duplicate U)) Γ f = both Γ f := eq_refl.

Example renaming_above_projection_duplicate_identity
  : TermFunctionMapN A A U U (project A A ∘Nv duplicate A) (project U U ∘Nv duplicate U) ≈N IdN.
Proof.
  transitivity (TermFunctionMapN A A U U IdN IdN).
  - apply term_function_map_proper; intros Ξ t; apply tm_eq_product_β1.
  - exact (term_function_map_id A U).
Qed.
Fail Definition renaming_above_no_native_loop_identity
  : TermFunctionMapN A A U U (project A A ∘Nv duplicate A) (project U U ∘Nv duplicate U) Γ f = f
      := eq_refl.
End renaming_above.
