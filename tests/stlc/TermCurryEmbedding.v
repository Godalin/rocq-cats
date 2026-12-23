From Cats Require Import
  STLC.TermCurryEmbedding
  STLC.TermCartesianEmbedding
  STLC.TermEmbedding
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product.
From Cats.Set.Category Require Import Core.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_sub_scope.

(** Actual selected syntax evaluation and lambda at the below bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z A U : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Context (σ : @Hom T (ty_prod Z A) U) (Γ Δ : Ctx B)
 (z : Tm Γ Z) (a : Tm Γ A) (f : Tm Γ (ty_arr A U)) (ρ : Ren Δ Γ).
Example below_eval_native
 : TermSyntaxEvalN A U Γ (f,a) =
   tm_app (tm_fst (tm_pair f a)) (tm_snd (tm_pair f a)) := eq_refl.
Example below_eval_specified
 : TmEq@{b e _} (TermSyntaxEvalN A U Γ (f,a)) (tm_app f a).
Proof. exact (term_syntax_eval A U Γ (f,a)). Qed.
Fail Definition below_no_native_eval
 : TermSyntaxEvalN A U Γ (f,a) = tm_app f a := eq_refl.
Example below_curry_compare := term_syntax_curry Z A U σ.
Example below_beta := term_syntax_curry_β Z A U σ.
Example below_rewrite
 : (TermSyntaxEvalN A U ∘Nv IdN) ≈N (TermApplicationN A U ∘Nv IdN).
Proof. rewrite (term_syntax_eval A U). reflexivity. Qed.
Let second : @Hom T (ty_prod Z A) A := sub_empty ▻Sub tm_snd (# 𝟘).
Example below_lambda_native
 : TermSyntaxCurryN Z A A second Γ z =
   tm_lam (tm_snd (tm_pair (z⟨(@ren_weaken B Γ A)⟩) (# 𝟘))) := eq_refl.
Example below_rename
 : TmEq@{b e _} ((TermSyntaxCurryN Z A U σ Γ z)⟨ρ⟩)
   (TermSyntaxCurryN Z A U σ Δ (z⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermSyntaxCurryN Z A U σ)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) z) as H.
 change (TmEq@{b e _} (TermSyntaxCurryN Z A U σ Δ (z[RenSub ρ]))
  ((TermSyntaxCurryN Z A U σ Γ z)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
End below.

(** Actual selected syntax evaluation and lambda at the above bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z A U : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermSyntaxF.
Context (σ : @Hom T (ty_prod Z A) U) (Γ Δ : Ctx B)
 (z : Tm Γ Z) (a : Tm Γ A) (f : Tm Γ (ty_arr A U)) (ρ : Ren Δ Γ).
Example above_eval_native
 : TermSyntaxEvalN A U Γ (f,a) =
   tm_app (tm_fst (tm_pair f a)) (tm_snd (tm_pair f a)) := eq_refl.
Example above_eval_specified
 : TmEq@{b e _} (TermSyntaxEvalN A U Γ (f,a)) (tm_app f a).
Proof. exact (term_syntax_eval A U Γ (f,a)). Qed.
Fail Definition above_no_native_eval
 : TermSyntaxEvalN A U Γ (f,a) = tm_app f a := eq_refl.
Example above_curry_compare := term_syntax_curry Z A U σ.
Example above_beta := term_syntax_curry_β Z A U σ.
Example above_rewrite
 : (TermSyntaxEvalN A U ∘Nv IdN) ≈N (TermApplicationN A U ∘Nv IdN).
Proof. rewrite (term_syntax_eval A U). reflexivity. Qed.
Let second : @Hom T (ty_prod Z A) A := sub_empty ▻Sub tm_snd (# 𝟘).
Example above_lambda_native
 : TermSyntaxCurryN Z A A second Γ z =
   tm_lam (tm_snd (tm_pair (z⟨(@ren_weaken B Γ A)⟩) (# 𝟘))) := eq_refl.
Example above_rename
 : TmEq@{b e _} ((TermSyntaxCurryN Z A U σ Γ z)⟨ρ⟩)
   (TermSyntaxCurryN Z A U σ Δ (z⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermSyntaxCurryN Z A U σ)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) z) as H.
 change (TmEq@{b e _} (TermSyntaxCurryN Z A U σ Δ (z[RenSub ρ]))
  ((TermSyntaxCurryN Z A U σ Γ z)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
End above.
