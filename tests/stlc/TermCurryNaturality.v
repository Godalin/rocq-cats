From Cats Require Import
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

(** * Concrete Curry Naturality Consumers *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** renaming_below *)

Section renaming_below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z T A U V W : Ty B).
Let C := CtxCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let P (S : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh S.
Local Instance renaming_below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let duplicate (S : Ty B) : P S ⇒ P (ty_prod S S) :=
  TermProductPairN S S ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let project (S D : Ty B) : P (ty_prod S D) ⇒ P S :=
  PointwiseFstN (C^op) SetCat@{b e _ l} (P S) (P D) ∘Nv TermProductSplitN S D.
Let paired : PointwiseProductF (P Z) (P A) ⇒ P (ty_prod Z A) := TermProductPairN Z A.
Let M := ty_prod (ty_prod Z A) (ty_prod Z A).
Let Q := PointwiseProductF (P Z) (P A).
Context (α : Q ⇒ P U) (g g' : P U ⇒ P V) (h : P V ⇒ P W).
Context (Γ Δ : Ctx B) (y : Tm Γ (ty_prod Z T)) (u : Tm Γ U).
Context (f : Tm Γ (ty_arr A U)) (a : Tm Γ A).

Example renaming_below_projection_native : project Z T Γ y = tm_fst y := eq_refl.
Example renaming_below_duplicate_native : duplicate U Γ u = tm_pair u u := eq_refl.
Example renaming_below_mapped_lambda_native
  : TermCodomainMapN A U (ty_prod U U) (duplicate U) Γ f =
      tm_lam (tm_pair (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘))
        (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘))) := eq_refl.
Example renaming_below_identity_lambda_native
  : TermCodomainMapN A U U IdN Γ f =
      tm_lam (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_below_composite_lambda_native
  : TermCodomainMapN A U U (project U U ∘Nv duplicate U) Γ f =
      tm_lam (tm_fst (tm_pair
        (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘))
        (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)))) := eq_refl.
Example renaming_below_mapped_beta
  : @carrier_equiv (P (ty_prod U U) Γ)
      (tm_app (TermCodomainMapN A U (ty_prod U U) (duplicate U) Γ f) a)
      (tm_pair (tm_app f a) (tm_app f a)).
Proof. exact (term_codomain_map_β A U (ty_prod U U) (duplicate U) f a). Qed.
Example renaming_below_identity : TermCodomainMapN A U U IdN ≈N IdN.
Proof. exact (term_codomain_map_id A U). Qed.
Example renaming_below_composition
  : TermCodomainMapN A U W (h ∘Nv g) ≈N
      (TermCodomainMapN A V W h ∘Nv TermCodomainMapN A U V g).
Proof. exact (term_codomain_map_comp A U V W g h). Qed.
Example renaming_below_result_naturality
  : TermRepresentableCurryN Z A V (g ∘Nv α) ≈N
      (TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α).
Proof. exact (term_curry_result Z A U V α g). Qed.
Example renaming_below_parameter_projection
  : TermRepresentableCurryN (ty_prod Z T) A U
      (α ∘Nv PointwiseProductN (project Z T) IdN) ≈N
      (TermRepresentableCurryN Z A U α ∘Nv project Z T).
Proof. exact (term_curry_parameter (ty_prod Z T) Z A U α (project Z T)). Qed.
Example renaming_below_parameter_identity
  : TermRepresentableCurryN Z A U (α ∘Nv PointwiseProductN IdN IdN) ≈N
      TermRepresentableCurryN Z A U α.
Proof. exact (term_curry_parameter_id Z A U α). Qed.
Example renaming_below_parameter_composition
  : TermRepresentableCurryN Z A U
      (α ∘Nv PointwiseProductN (project Z Z ∘Nv duplicate Z) IdN) ≈N
      ((TermRepresentableCurryN Z A U α ∘Nv project Z Z) ∘Nv duplicate Z).
Proof. exact (term_curry_parameter_comp Z (ty_prod Z Z) Z A U α (project Z Z) (duplicate Z)). Qed.
Example renaming_below_map_actual_rewrite (H : g ≈N g')
  : (TermCodomainMapN A U V g ∘Nv IdN) ≈N (TermCodomainMapN A U V g' ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.

(** A mixed square with actual projection and captured pair duplication. *)
Let direct : P (ty_prod Z T) ⇒ P (ty_arr A M) :=
  TermRepresentableCurryN (ty_prod Z T) A M
    ((duplicate (ty_prod Z A) ∘Nv paired) ∘Nv PointwiseProductN (project Z T) IdN).
Let indirect : P (ty_prod Z T) ⇒ P (ty_arr A M) :=
  (TermCodomainMapN A (ty_prod Z A) M (duplicate (ty_prod Z A)) ∘Nv
    TermRepresentableCurryN Z A (ty_prod Z A) paired) ∘Nv project Z T.
Example renaming_below_mixed : direct ≈N indirect.
Proof. exact (term_curry_mixed (ty_prod Z T) Z A (ty_prod Z A) M paired (project Z T)
  (duplicate (ty_prod Z A))). Qed.
Example renaming_below_mixed_lambda_native
  : direct Γ y = tm_lam (tm_pair
      (tm_pair (tm_fst (y⟨(@ren_weaken B Γ A)⟩)) (# 𝟘))
      (tm_pair (tm_fst (y⟨(@ren_weaken B Γ A)⟩)) (# 𝟘))) := eq_refl.
Example renaming_below_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((TermCodomainMapN A U V g Γ f)⟨ρ⟩)
      (TermCodomainMapN A U V g Δ (f⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (TermCodomainMapN A U V g) (fmap inclusion ρ) f) as H.
  change (TmEq@{b e _}
    (TermCodomainMapN A U V g Δ (f[RenSub ρ]))
    ((TermCodomainMapN A U V g Γ f)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_below_no_native_identity
  : TermCodomainMapN A U U IdN Γ f = f := eq_refl.
Fail Definition renaming_below_no_native_composition
  : TermCodomainMapN A U U (project U U ∘Nv duplicate U) Γ f =
      (TermCodomainMapN A (ty_prod U U) U (project U U) ∘Nv
        TermCodomainMapN A U (ty_prod U U) (duplicate U)) Γ f := eq_refl.
Fail Definition renaming_below_no_native_mixed : direct Γ y = indirect Γ y := eq_refl.
End renaming_below.

(** ** renaming_above *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z T A U V W : Ty B).
Let C := CtxCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let P (S : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh S.
Local Instance renaming_above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let duplicate (S : Ty B) : P S ⇒ P (ty_prod S S) :=
  TermProductPairN S S ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let project (S D : Ty B) : P (ty_prod S D) ⇒ P S :=
  PointwiseFstN (C^op) SetCat@{b e _ l} (P S) (P D) ∘Nv TermProductSplitN S D.
Let paired : PointwiseProductF (P Z) (P A) ⇒ P (ty_prod Z A) := TermProductPairN Z A.
Let M := ty_prod (ty_prod Z A) (ty_prod Z A).
Let Q := PointwiseProductF (P Z) (P A).
Context (α : Q ⇒ P U) (g g' : P U ⇒ P V) (h : P V ⇒ P W).
Context (Γ Δ : Ctx B) (y : Tm Γ (ty_prod Z T)) (u : Tm Γ U).
Context (f : Tm Γ (ty_arr A U)) (a : Tm Γ A).

Example renaming_above_projection_native : project Z T Γ y = tm_fst y := eq_refl.
Example renaming_above_duplicate_native : duplicate U Γ u = tm_pair u u := eq_refl.
Example renaming_above_mapped_lambda_native
  : TermCodomainMapN A U (ty_prod U U) (duplicate U) Γ f =
      tm_lam (tm_pair (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘))
        (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘))) := eq_refl.
Example renaming_above_identity_lambda_native
  : TermCodomainMapN A U U IdN Γ f =
      tm_lam (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_above_composite_lambda_native
  : TermCodomainMapN A U U (project U U ∘Nv duplicate U) Γ f =
      tm_lam (tm_fst (tm_pair
        (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘))
        (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)))) := eq_refl.
Example renaming_above_mapped_beta
  : @carrier_equiv (P (ty_prod U U) Γ)
      (tm_app (TermCodomainMapN A U (ty_prod U U) (duplicate U) Γ f) a)
      (tm_pair (tm_app f a) (tm_app f a)).
Proof. exact (term_codomain_map_β A U (ty_prod U U) (duplicate U) f a). Qed.
Example renaming_above_identity : TermCodomainMapN A U U IdN ≈N IdN.
Proof. exact (term_codomain_map_id A U). Qed.
Example renaming_above_composition
  : TermCodomainMapN A U W (h ∘Nv g) ≈N
      (TermCodomainMapN A V W h ∘Nv TermCodomainMapN A U V g).
Proof. exact (term_codomain_map_comp A U V W g h). Qed.
Example renaming_above_result_naturality
  : TermRepresentableCurryN Z A V (g ∘Nv α) ≈N
      (TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α).
Proof. exact (term_curry_result Z A U V α g). Qed.
Example renaming_above_parameter_projection
  : TermRepresentableCurryN (ty_prod Z T) A U
      (α ∘Nv PointwiseProductN (project Z T) IdN) ≈N
      (TermRepresentableCurryN Z A U α ∘Nv project Z T).
Proof. exact (term_curry_parameter (ty_prod Z T) Z A U α (project Z T)). Qed.
Example renaming_above_parameter_identity
  : TermRepresentableCurryN Z A U (α ∘Nv PointwiseProductN IdN IdN) ≈N
      TermRepresentableCurryN Z A U α.
Proof. exact (term_curry_parameter_id Z A U α). Qed.
Example renaming_above_parameter_composition
  : TermRepresentableCurryN Z A U
      (α ∘Nv PointwiseProductN (project Z Z ∘Nv duplicate Z) IdN) ≈N
      ((TermRepresentableCurryN Z A U α ∘Nv project Z Z) ∘Nv duplicate Z).
Proof. exact (term_curry_parameter_comp Z (ty_prod Z Z) Z A U α (project Z Z) (duplicate Z)). Qed.
Example renaming_above_map_actual_rewrite (H : g ≈N g')
  : (TermCodomainMapN A U V g ∘Nv IdN) ≈N (TermCodomainMapN A U V g' ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.

(** A mixed square with actual projection and captured pair duplication. *)
Let direct : P (ty_prod Z T) ⇒ P (ty_arr A M) :=
  TermRepresentableCurryN (ty_prod Z T) A M
    ((duplicate (ty_prod Z A) ∘Nv paired) ∘Nv PointwiseProductN (project Z T) IdN).
Let indirect : P (ty_prod Z T) ⇒ P (ty_arr A M) :=
  (TermCodomainMapN A (ty_prod Z A) M (duplicate (ty_prod Z A)) ∘Nv
    TermRepresentableCurryN Z A (ty_prod Z A) paired) ∘Nv project Z T.
Example renaming_above_mixed : direct ≈N indirect.
Proof. exact (term_curry_mixed (ty_prod Z T) Z A (ty_prod Z A) M paired (project Z T)
  (duplicate (ty_prod Z A))). Qed.
Example renaming_above_mixed_lambda_native
  : direct Γ y = tm_lam (tm_pair
      (tm_pair (tm_fst (y⟨(@ren_weaken B Γ A)⟩)) (# 𝟘))
      (tm_pair (tm_fst (y⟨(@ren_weaken B Γ A)⟩)) (# 𝟘))) := eq_refl.
Example renaming_above_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((TermCodomainMapN A U V g Γ f)⟨ρ⟩)
      (TermCodomainMapN A U V g Δ (f⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (TermCodomainMapN A U V g) (fmap inclusion ρ) f) as H.
  change (TmEq@{b e _}
    (TermCodomainMapN A U V g Δ (f[RenSub ρ]))
    ((TermCodomainMapN A U V g Γ f)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_above_no_native_identity
  : TermCodomainMapN A U U IdN Γ f = f := eq_refl.
Fail Definition renaming_above_no_native_composition
  : TermCodomainMapN A U U (project U U ∘Nv duplicate U) Γ f =
      (TermCodomainMapN A (ty_prod U U) U (project U U) ∘Nv
        TermCodomainMapN A U (ty_prod U U) (duplicate U)) Γ f := eq_refl.
Fail Definition renaming_above_no_native_mixed : direct Γ y = indirect Γ y := eq_refl.
End renaming_above.
