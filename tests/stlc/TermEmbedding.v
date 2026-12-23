From Cats Require Import
  STLC.TermEmbedding
  STLC.TermPresheaf
  STLC.TermCurryNaturality
  STLC.TermCartesianPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.FullyFaithful
  Cat.Functor.Product
  Cat.Functor.FiniteProducts
  Cat.Induced
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.

(** * Actual Term Representation and Indexed-Image Inversion *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** renaming_below *)

Section renaming_below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A U : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Let HF : is_fully_faithful F := term_syntax_fully_faithful.
Let I := FullyFaithfulInverseF F HF.
Local Instance renaming_below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (Γ Δ : Ctx B) (a : Tm Γ A).
Context (σ τ : @Hom T A U) (α β : P A ⇒ P U) (ξ : Sub Γ (∅ ▻ A)).
Example renaming_below_action_native
  : fmap F σ Γ a = (σ U 𝟘)[sub_empty ▻Sub a] := eq_refl.
Example renaming_below_preimage_native
  : term_syntax_preimage α U 𝟘 = α (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_below_full_package_native
  : fully_faithful_preimage F HF α U 𝟘 = α (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_below_inverse_functor_native
  : (@fmap _ _ I A U α) U 𝟘 = α (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_below_yoneda_component_native
  : (TermSyntaxYonedaIso).1 A Γ a A 𝟘 = a := eq_refl.
Example renaming_below_yoneda_inverse_component_native
  : InvN (TermSyntaxYonedaIso).1 (TermSyntaxYonedaIso).2 A Γ ξ = ξ A 𝟘 := eq_refl.
Example renaming_below_generic_unit_native
  : (FullyFaithfulUnitIso F HF).1 A A 𝟘 = (# 𝟘) := eq_refl.
Example renaming_below_image_preimage : fmap F (term_syntax_preimage α) ≈N α.
Proof. exact (term_syntax_image_preimage α). Qed.
Example renaming_below_preimage_image : @HomEq T A U (term_syntax_preimage (fmap F σ)) σ.
Proof. exact (term_syntax_preimage_image σ). Qed.
Example renaming_below_faithfulness (H : fmap F σ ≈N fmap F τ) : @HomEq T A U σ τ.
Proof. exact (term_syntax_faithful A U σ τ H). Qed.
Example renaming_below_preimage_rewrite (H : α ≈N β)
  : @HomEq T A U (term_syntax_preimage α) (term_syntax_preimage β).
Proof. rewrite H. reflexivity. Qed.
Example renaming_below_image_rewrite (H : @HomEq T A U σ τ)
  : (fmap F σ ∘Nv IdN) ≈N (fmap F τ ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_below_image_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((fmap F σ Γ a)⟨ρ⟩) (fmap F σ Δ (a⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (fmap F σ) (fmap inclusion ρ) a) as H.
  change (TmEq@{b e _} (fmap F σ Δ (a[RenSub ρ])) ((fmap F σ Γ a)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.

(** A real projection arrow, not an arbitrary syntax map placeholder. *)
Let projection : @Hom T (ty_prod A U) A := sub_empty ▻Sub tm_fst (# 𝟘).
Example renaming_below_projection_native (p : Tm Γ (ty_prod A U))
  : fmap F projection Γ p = tm_fst p := eq_refl.

(** Lift a function-result duplication through the complete inverse package. *)
Let duplicate : P U ⇒ P (ty_prod U U) := TermProductPairN U U ∘Nv
  PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let mapped : P (ty_arr A U) ⇒ P (ty_arr A (ty_prod U U)) :=
  TermCodomainMapN A U (ty_prod U U) duplicate.
Example renaming_below_mapped_preimage_native
  : (@fmap _ _ I (ty_arr A U) (ty_arr A (ty_prod U U)) mapped) (ty_arr A (ty_prod U U)) 𝟘 =
      tm_lam (tm_pair (tm_app (# (↑v 𝟘)) (# 𝟘)) (tm_app (# (↑v 𝟘)) (# 𝟘))) := eq_refl.
Example renaming_below_projection_beta
  : TmEq@{b e _} (fmap F projection Γ (tm_pair a ((σ U 𝟘)[sub_empty ▻Sub a]))) a.
Proof. exact (tm_eq_product_β1 a ((σ U 𝟘)[sub_empty ▻Sub a])). Qed.
Fail Definition renaming_below_no_native_projection_beta
  : fmap F projection Γ (tm_pair a ((σ U 𝟘)[sub_empty ▻Sub a])) = a := eq_refl.
End renaming_below.

(** ** renaming_above *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (A U : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Let HF : is_fully_faithful F := term_syntax_fully_faithful.
Let I := FullyFaithfulInverseF F HF.
Local Instance renaming_above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (Γ Δ : Ctx B) (a : Tm Γ A).
Context (σ τ : @Hom T A U) (α β : P A ⇒ P U) (ξ : Sub Γ (∅ ▻ A)).
Example renaming_above_action_native
  : fmap F σ Γ a = (σ U 𝟘)[sub_empty ▻Sub a] := eq_refl.
Example renaming_above_preimage_native
  : term_syntax_preimage α U 𝟘 = α (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_above_full_package_native
  : fully_faithful_preimage F HF α U 𝟘 = α (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_above_inverse_functor_native
  : (@fmap _ _ I A U α) U 𝟘 = α (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_above_yoneda_component_native
  : (TermSyntaxYonedaIso).1 A Γ a A 𝟘 = a := eq_refl.
Example renaming_above_yoneda_inverse_component_native
  : InvN (TermSyntaxYonedaIso).1 (TermSyntaxYonedaIso).2 A Γ ξ = ξ A 𝟘 := eq_refl.
Example renaming_above_generic_unit_native
  : (FullyFaithfulUnitIso F HF).1 A A 𝟘 = (# 𝟘) := eq_refl.
Example renaming_above_image_preimage : fmap F (term_syntax_preimage α) ≈N α.
Proof. exact (term_syntax_image_preimage α). Qed.
Example renaming_above_preimage_image : @HomEq T A U (term_syntax_preimage (fmap F σ)) σ.
Proof. exact (term_syntax_preimage_image σ). Qed.
Example renaming_above_faithfulness (H : fmap F σ ≈N fmap F τ) : @HomEq T A U σ τ.
Proof. exact (term_syntax_faithful A U σ τ H). Qed.
Example renaming_above_preimage_rewrite (H : α ≈N β)
  : @HomEq T A U (term_syntax_preimage α) (term_syntax_preimage β).
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_image_rewrite (H : @HomEq T A U σ τ)
  : (fmap F σ ∘Nv IdN) ≈N (fmap F τ ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_image_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((fmap F σ Γ a)⟨ρ⟩) (fmap F σ Δ (a⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (fmap F σ) (fmap inclusion ρ) a) as H.
  change (TmEq@{b e _} (fmap F σ Δ (a[RenSub ρ])) ((fmap F σ Γ a)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.

(** A real projection arrow, not an arbitrary syntax map placeholder. *)
Let projection : @Hom T (ty_prod A U) A := sub_empty ▻Sub tm_fst (# 𝟘).
Example renaming_above_projection_native (p : Tm Γ (ty_prod A U))
  : fmap F projection Γ p = tm_fst p := eq_refl.

(** Lift a function-result duplication through the complete inverse package. *)
Let duplicate : P U ⇒ P (ty_prod U U) := TermProductPairN U U ∘Nv
  PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let mapped : P (ty_arr A U) ⇒ P (ty_arr A (ty_prod U U)) :=
  TermCodomainMapN A U (ty_prod U U) duplicate.
Example renaming_above_mapped_preimage_native
  : (@fmap _ _ I (ty_arr A U) (ty_arr A (ty_prod U U)) mapped) (ty_arr A (ty_prod U U)) 𝟘 =
      tm_lam (tm_pair (tm_app (# (↑v 𝟘)) (# 𝟘)) (tm_app (# (↑v 𝟘)) (# 𝟘))) := eq_refl.
Example renaming_above_projection_beta
  : TmEq@{b e _} (fmap F projection Γ (tm_pair a ((σ U 𝟘)[sub_empty ▻Sub a]))) a.
Proof. exact (tm_eq_product_β1 a ((σ U 𝟘)[sub_empty ▻Sub a])). Qed.
Fail Definition renaming_above_no_native_projection_beta
  : fmap F projection Γ (tm_pair a ((σ U 𝟘)[sub_empty ▻Sub a])) = a := eq_refl.
End renaming_above.
