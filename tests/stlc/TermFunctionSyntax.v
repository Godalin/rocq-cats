From Cats Require Import
  STLC.TermCartesianPresheaf
  Cat.Functor.FiniteProducts
  Cat.Product.Core.
From Cats.Set.Category Require Import Product.
From Cats Require Import
  STLC.TermFunctionSyntax
  STLC.TermFunctionIso
  STLC.TermFunctionMap
  STLC.TermEmbedding
  STLC.TermPresheaf
  STLC.TermIsoReflection
  STLC.TypeCategory
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Actual function action with strict below renaming bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A D U V : Ty B).
Let C := CtxCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct (TyCat@{b e l} B) (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Context (d : P D ≅N P A) (g : P U ≅N P V).
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)) (a : Tm Γ D) (ρ : Ren Δ Γ).
Example below_forward_native
 : TermFunctionSub A D U V d.1 g.1 (ty_arr D V) 𝟘 =
   TermFunctionMapN A D U V d.1 g.1 (∅ ▻ ty_arr A U) (# 𝟘) := eq_refl.
Example below_inverse_native
 : (TermFunctionSyntaxIso A D U V d g).2.1 (ty_arr A U) 𝟘 =
   TermFunctionInverseN A D U V d g (∅ ▻ ty_arr D V) (# 𝟘) := eq_refl.
Example below_application
 : TmEq@{b e _} (tm_app (fmap F (TermFunctionSub A D U V d.1 g.1) Γ f) a)
    (g.1 Γ (tm_app f (d.1 Γ a))).
Proof. exact (term_function_sub_β A D U V d.1 g.1 f a). Qed.
Example below_rewrite
 : (fmap F (TermFunctionSub A D U V d.1 g.1) ∘Nv IdN) ≈N
   (TermFunctionMapN A D U V d.1 g.1 ∘Nv IdN).
Proof. unfold F. rewrite (term_function_sub_image A D U V d.1 g.1). reflexivity. Qed.
Example below_rename
 : TmEq@{b e _}
   ((fmap F (TermFunctionSub A D U V d.1 g.1) Γ f)⟨ρ⟩)
   (fmap F (TermFunctionSub A D U V d.1 g.1) Δ (f⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (fmap F (TermFunctionSub A D U V d.1 g.1))
   (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) f) as H.
 change (TmEq@{b e _}
  (fmap F (TermFunctionSub A D U V d.1 g.1) Δ (f[RenSub ρ]))
  ((fmap F (TermFunctionSub A D U V d.1 g.1) Γ f)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
Local Instance below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let duplicate : P U ⇒ P (ty_prod U U) :=
 TermProductPairN U U ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let project : P (ty_prod A D) ⇒ P A :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P A) (P D) ∘Nv TermProductSplitN A D.
Example below_projection_duplication (p : Tm Γ (ty_prod A D))
 : TmEq@{b e _}
   (tm_app (fmap F (TermFunctionSub A (ty_prod A D) U (ty_prod U U) project duplicate) Γ f) p)
   (tm_pair (tm_app f (tm_fst p)) (tm_app f (tm_fst p))).
Proof. exact (term_function_sub_β A (ty_prod A D) U (ty_prod U U) project duplicate f p). Qed.
End below.

(** Actual function action with strict above renaming bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (A D U V : Ty B).
Let C := CtxCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct (TyCat@{b e l} B) (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Context (d : P D ≅N P A) (g : P U ≅N P V).
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)) (a : Tm Γ D) (ρ : Ren Δ Γ).
Example above_forward_native
 : TermFunctionSub A D U V d.1 g.1 (ty_arr D V) 𝟘 =
   TermFunctionMapN A D U V d.1 g.1 (∅ ▻ ty_arr A U) (# 𝟘) := eq_refl.
Example above_inverse_native
 : (TermFunctionSyntaxIso A D U V d g).2.1 (ty_arr A U) 𝟘 =
   TermFunctionInverseN A D U V d g (∅ ▻ ty_arr D V) (# 𝟘) := eq_refl.
Example above_application
 : TmEq@{b e _} (tm_app (fmap F (TermFunctionSub A D U V d.1 g.1) Γ f) a)
    (g.1 Γ (tm_app f (d.1 Γ a))).
Proof. exact (term_function_sub_β A D U V d.1 g.1 f a). Qed.
Example above_rewrite
 : (fmap F (TermFunctionSub A D U V d.1 g.1) ∘Nv IdN) ≈N
   (TermFunctionMapN A D U V d.1 g.1 ∘Nv IdN).
Proof. unfold F. rewrite (term_function_sub_image A D U V d.1 g.1). reflexivity. Qed.
Example above_rename
 : TmEq@{b e _}
   ((fmap F (TermFunctionSub A D U V d.1 g.1) Γ f)⟨ρ⟩)
   (fmap F (TermFunctionSub A D U V d.1 g.1) Δ (f⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (fmap F (TermFunctionSub A D U V d.1 g.1))
   (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) f) as H.
 change (TmEq@{b e _}
  (fmap F (TermFunctionSub A D U V d.1 g.1) Δ (f[RenSub ρ]))
  ((fmap F (TermFunctionSub A D U V d.1 g.1) Γ f)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
Local Instance above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let duplicate : P U ⇒ P (ty_prod U U) :=
 TermProductPairN U U ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let project : P (ty_prod A D) ⇒ P A :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P A) (P D) ∘Nv TermProductSplitN A D.
Example above_projection_duplication (p : Tm Γ (ty_prod A D))
 : TmEq@{b e _}
   (tm_app (fmap F (TermFunctionSub A (ty_prod A D) U (ty_prod U U) project duplicate) Γ f) p)
   (tm_pair (tm_app f (tm_fst p)) (tm_app f (tm_fst p))).
Proof. exact (term_function_sub_β A (ty_prod A D) U (ty_prod U U) project duplicate f p). Qed.
End above.
