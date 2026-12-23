From Cats Require Import
  STLC.TermFunctionCategory
  STLC.TermInternalComposition
  STLC.TermEmbedding
  STLC.TermPresheaf
  STLC.TermCartesianPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.FullyFaithful
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.ContextCategory
  Cat.Functor.FiniteProducts
  Cat.Functor.Product.
From Cats.Set.Category Require Import
  Core
  Product.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Complete syntax categories at the strict below renaming bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z Y A U V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance below_pc : HasProduct T := TyCat_HasProduct B.
Local Instance below_ec : HasExponential below_pc := TyCat_HasExponential B.
Local Instance below_setp : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
(** Pin semantic b/e/l from About; remaining independent auxiliary bounds are inferred. *)
Let K : Cat@{b l l l l}
  := TermFunctionCat@{b e l
       _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} Z.
Let S := @ExpContextCat T below_pc below_ec Z.
Let R : Fct S K := TermContextSyntaxF Z.
Let H : is_fully_faithful R := term_context_syntax_fully_faithful Z.
Context (α : @Hom K A U) (β : @Hom K U V) (σ : @Hom S A U).
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (ρ : Ren Δ Γ).
Example below_identity_native
 : @Cats.Cat.Core.id K A Γ z = TermIdentityN Z A Γ z := eq_refl.
Example below_composition_native
 : @Cats.Cat.Core.comp K A U V β α Γ z = TermComposeN Z A U V β α Γ z := eq_refl.
Example below_image_native : fmap R σ Γ z = (σ (ty_arr A U) 𝟘)[sub_empty ▻Sub z] := eq_refl.
Example below_preimage_native : fully_faithful_preimage R H α (ty_arr A U) 𝟘 = α (∅ ▻ Z) (# 𝟘) := eq_refl.
Example below_full_path : fmap R (fully_faithful_preimage R H α) ≈ α.
Proof. exact (fully_faithful_image_preimage R H α). Qed.
Example below_source_path : fully_faithful_preimage R H (fmap R σ) ≈ σ.
Proof. exact (fully_faithful_preimage_image R H σ). Qed.
Fail Definition below_no_native_full : fmap R (fully_faithful_preimage R H α) Γ z = α Γ z := eq_refl.
Context (p : P Y ⇒ P Z) (y : Tm Γ Y).
Example below_reindex_native
 : fmap (TermFunctionReindexF p) α Γ y = α Γ (p Γ y) := eq_refl.
Let square := TermContextReindexIso p.
Example below_square_forward_native : square.1 A Γ y = TermIdentityN Y A Γ y := eq_refl.
Example below_square_inverse_native : InvN square.1 square.2 A Γ y = TermIdentityN Y A Γ y := eq_refl.
Example below_square_path : (fmap R σ ∘Nv p) ≈N
 fmap F (@Cats.Cat.Core.comp T Y Z (ty_arr A U) σ (term_syntax_preimage p)).
Proof.
 pose proof (nat_naturality square.1 σ) as L.
 change (TermComposeN Y A U U (TermIdentityN Y U) (fmap R σ ∘Nv p) ≈N
  TermComposeN Y A A U (fmap F (@Cats.Cat.Core.comp T Y Z (ty_arr A U) σ (term_syntax_preimage p)))
   (TermIdentityN Y A)) in L.
 rewrite term_compose_id_l, term_compose_id_r in L. exact L.
Qed.
Example below_rename : TmEq@{b e _} ((α Γ z)⟨ρ⟩) (α Δ (z⟨ρ⟩)).
Proof.
 pose proof (nat_naturality α
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) z) as L.
 change (TmEq@{b e _} (α Δ (z[RenSub ρ])) ((α Γ z)[RenSub ρ])) in L.
 rewrite !subst_ren in L. symmetry. exact L.
Qed.
Example below_rewrite (α' : @Hom K A U) (E : α ≈ α')
 : fmap (TermFunctionReindexF p) α ≈ fmap (TermFunctionReindexF p) α'.
Proof. rewrite E. reflexivity. Qed.
Let projection : P (ty_prod Z A) ⇒ P Z :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P Z) (P A) ∘Nv TermProductSplitN Z A.
Example below_actual_projection (t : Tm Γ (ty_prod Z A))
 : fmap (TermFunctionReindexF projection) α Γ t = α Γ (tm_fst t) := eq_refl.
Example below_actual_identity_preimage
 : fully_faithful_preimage R H (TermIdentityN Z A) (ty_arr A A) 𝟘 =
 (tm_lam (tm_snd (tm_pair (# (↑v 𝟘)) (# 𝟘))))[sub_empty ▻Sub (# 𝟘)] := eq_refl.
End below.

(** Complete syntax categories at the strict above renaming bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z Y A U V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance above_pc : HasProduct T := TyCat_HasProduct B.
Local Instance above_ec : HasExponential above_pc := TyCat_HasExponential B.
Local Instance above_setp : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
(** Pin semantic b/e/l from About; remaining independent auxiliary bounds are inferred. *)
Let K : Cat@{b l l l l}
  := TermFunctionCat@{b e l
       _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} Z.
Let S := @ExpContextCat T above_pc above_ec Z.
Let R : Fct S K := TermContextSyntaxF Z.
Let H : is_fully_faithful R := term_context_syntax_fully_faithful Z.
Context (α : @Hom K A U) (β : @Hom K U V) (σ : @Hom S A U).
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (ρ : Ren Δ Γ).
Example above_identity_native
 : @Cats.Cat.Core.id K A Γ z = TermIdentityN Z A Γ z := eq_refl.
Example above_composition_native
 : @Cats.Cat.Core.comp K A U V β α Γ z = TermComposeN Z A U V β α Γ z := eq_refl.
Example above_image_native : fmap R σ Γ z = (σ (ty_arr A U) 𝟘)[sub_empty ▻Sub z] := eq_refl.
Example above_preimage_native : fully_faithful_preimage R H α (ty_arr A U) 𝟘 = α (∅ ▻ Z) (# 𝟘) := eq_refl.
Example above_full_path : fmap R (fully_faithful_preimage R H α) ≈ α.
Proof. exact (fully_faithful_image_preimage R H α). Qed.
Example above_source_path : fully_faithful_preimage R H (fmap R σ) ≈ σ.
Proof. exact (fully_faithful_preimage_image R H σ). Qed.
Fail Definition above_no_native_full : fmap R (fully_faithful_preimage R H α) Γ z = α Γ z := eq_refl.
Context (p : P Y ⇒ P Z) (y : Tm Γ Y).
Example above_reindex_native
 : fmap (TermFunctionReindexF p) α Γ y = α Γ (p Γ y) := eq_refl.
Let square := TermContextReindexIso p.
Example above_square_forward_native : square.1 A Γ y = TermIdentityN Y A Γ y := eq_refl.
Example above_square_inverse_native : InvN square.1 square.2 A Γ y = TermIdentityN Y A Γ y := eq_refl.
Example above_square_path : (fmap R σ ∘Nv p) ≈N
 fmap F (@Cats.Cat.Core.comp T Y Z (ty_arr A U) σ (term_syntax_preimage p)).
Proof.
 pose proof (nat_naturality square.1 σ) as L.
 change (TermComposeN Y A U U (TermIdentityN Y U) (fmap R σ ∘Nv p) ≈N
  TermComposeN Y A A U (fmap F (@Cats.Cat.Core.comp T Y Z (ty_arr A U) σ (term_syntax_preimage p)))
   (TermIdentityN Y A)) in L.
 rewrite term_compose_id_l, term_compose_id_r in L. exact L.
Qed.
Example above_rename : TmEq@{b e _} ((α Γ z)⟨ρ⟩) (α Δ (z⟨ρ⟩)).
Proof.
 pose proof (nat_naturality α
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) z) as L.
 change (TmEq@{b e _} (α Δ (z[RenSub ρ])) ((α Γ z)[RenSub ρ])) in L.
 rewrite !subst_ren in L. symmetry. exact L.
Qed.
Example above_rewrite (α' : @Hom K A U) (E : α ≈ α')
 : fmap (TermFunctionReindexF p) α ≈ fmap (TermFunctionReindexF p) α'.
Proof. rewrite E. reflexivity. Qed.
Let projection : P (ty_prod Z A) ⇒ P Z :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P Z) (P A) ∘Nv TermProductSplitN Z A.
Example above_actual_projection (t : Tm Γ (ty_prod Z A))
 : fmap (TermFunctionReindexF projection) α Γ t = α Γ (tm_fst t) := eq_refl.
Example above_actual_identity_preimage
 : fully_faithful_preimage R H (TermIdentityN Z A) (ty_arr A A) 𝟘 =
 (tm_lam (tm_snd (tm_pair (# (↑v 𝟘)) (# 𝟘))))[sub_empty ▻Sub (# 𝟘)] := eq_refl.
End above.
