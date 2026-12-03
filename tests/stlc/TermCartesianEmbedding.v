From Cats Require Import STLC.TermCartesianEmbedding STLC.TermEmbedding
 STLC.TermCartesianPresheaf STLC.TermPresheaf STLC.TypeCategory STLC.Category
 STLC.RenamingCategory STLC.Set Cat.Core Cat.Natural Cat.Functor.Core Cat.Functor.Cartesian
 Cat.Functor.FiniteProducts Cat.Product.Core Cat.Terminal
 Instance.Set.Core Instance.Set.Product Instance.Set.Terminal.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_sub_scope.

(** Explicit preservation and chosen-data consumers at the below bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A U Z : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance below_st : HasTerminal T := TyCat_HasTerminal B.
Local Instance below_sp : HasProduct T := TyCat_HasProduct B.
Local Instance below_setp : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance below_np : HasProduct N := FctCat_HasProduct (C^op) SetCat@{b e _ l}.
Local Instance below_cart : IsCartF F below_st below_sp := TermSyntaxIsCartF.
Context (Γ : Ctx B) (a : Tm Γ A) (u : Tm Γ U).
Example below_inverse_native
 : (TermSyntaxProductIso A U).2.1 Γ (a,u) = tm_pair a u := eq_refl.
Example below_forward_native (t : Tm Γ (ty_prod A U))
 : (TermSyntaxProductIso A U).1 Γ t = (tm_fst t,tm_snd t) := eq_refl.
Example below_terminal_native (t : Tm Γ Z)
 : (term_syntax_terminal (P Z)).1 Γ t = tm_unit := eq_refl.
Example below_mediator_native (α : P Z ⇒ P A) (β : P Z ⇒ P U) (z : Tm Γ Z)
 : (term_syntax_product A U (P Z) α β).1 Γ z = tm_pair (α Γ z) (β Γ z) := eq_refl.
Example below_pairing (σ : @Hom T Z A) (τ : @Hom T Z U)
 : fmap F (@pair T below_sp A U Z σ τ) ≈N
   ((TermSyntaxProductIso A U).2.1 ∘Nv
    PointwisePairN (C^op) SetCat@{b e _ l} (fmap F σ) (fmap F τ)).
Proof. exact (@fct_pair T N F below_st below_sp below_np below_cart A U Z σ τ). Qed.
Example below_rewrite
 : ((TermSyntaxProductIso A U).1 ∘Nv IdN) ≈N (TermProductSplitN A U ∘Nv IdN).
Proof. rewrite (term_syntax_product_forward A U). reflexivity. Qed.
Example below_eta (t : Tm Γ (ty_prod A U))
 : TmEq@{b e _} ((TermSyntaxProductIso A U).2.1 Γ ((TermSyntaxProductIso A U).1 Γ t)) t.
Proof. exact (fst (TermSyntaxProductIso A U).2.2 Γ t). Qed.
Fail Definition below_no_native_eta (t : Tm Γ (ty_prod A U))
 : (TermSyntaxProductIso A U).2.1 Γ ((TermSyntaxProductIso A U).1 Γ t) = t := eq_refl.
Example below_rename (Δ : Ctx B) (ρ : Ren Δ Γ)
 : TmEq@{b e _}
   (((TermSyntaxProductIso A U).2.1 Γ (a,u))⟨ρ⟩)
   ((TermSyntaxProductIso A U).2.1 Δ (a⟨ρ⟩,u⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermSyntaxProductIso A U).2.1
   (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (a,u)) as H.
 change (TmEq@{b e _} (tm_pair (a[RenSub ρ]) (u[RenSub ρ]))
   ((tm_pair a u)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
End below.

(** Explicit preservation and chosen-data consumers at the above bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (A U Z : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance above_st : HasTerminal T := TyCat_HasTerminal B.
Local Instance above_sp : HasProduct T := TyCat_HasProduct B.
Local Instance above_setp : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Instance above_np : HasProduct N := FctCat_HasProduct (C^op) SetCat@{b e _ l}.
Local Instance above_cart : IsCartF F above_st above_sp := TermSyntaxIsCartF.
Context (Γ : Ctx B) (a : Tm Γ A) (u : Tm Γ U).
Example above_inverse_native
 : (TermSyntaxProductIso A U).2.1 Γ (a,u) = tm_pair a u := eq_refl.
Example above_forward_native (t : Tm Γ (ty_prod A U))
 : (TermSyntaxProductIso A U).1 Γ t = (tm_fst t,tm_snd t) := eq_refl.
Example above_terminal_native (t : Tm Γ Z)
 : (term_syntax_terminal (P Z)).1 Γ t = tm_unit := eq_refl.
Example above_mediator_native (α : P Z ⇒ P A) (β : P Z ⇒ P U) (z : Tm Γ Z)
 : (term_syntax_product A U (P Z) α β).1 Γ z = tm_pair (α Γ z) (β Γ z) := eq_refl.
Example above_pairing (σ : @Hom T Z A) (τ : @Hom T Z U)
 : fmap F (@pair T above_sp A U Z σ τ) ≈N
   ((TermSyntaxProductIso A U).2.1 ∘Nv
    PointwisePairN (C^op) SetCat@{b e _ l} (fmap F σ) (fmap F τ)).
Proof. exact (@fct_pair T N F above_st above_sp above_np above_cart A U Z σ τ). Qed.
Example above_rewrite
 : ((TermSyntaxProductIso A U).1 ∘Nv IdN) ≈N (TermProductSplitN A U ∘Nv IdN).
Proof. rewrite (term_syntax_product_forward A U). reflexivity. Qed.
Example above_eta (t : Tm Γ (ty_prod A U))
 : TmEq@{b e _} ((TermSyntaxProductIso A U).2.1 Γ ((TermSyntaxProductIso A U).1 Γ t)) t.
Proof. exact (fst (TermSyntaxProductIso A U).2.2 Γ t). Qed.
Fail Definition above_no_native_eta (t : Tm Γ (ty_prod A U))
 : (TermSyntaxProductIso A U).2.1 Γ ((TermSyntaxProductIso A U).1 Γ t) = t := eq_refl.
Example above_rename (Δ : Ctx B) (ρ : Ren Δ Γ)
 : TmEq@{b e _}
   (((TermSyntaxProductIso A U).2.1 Γ (a,u))⟨ρ⟩)
   ((TermSyntaxProductIso A U).2.1 Δ (a⟨ρ⟩,u⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermSyntaxProductIso A U).2.1
   (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (a,u)) as H.
 change (TmEq@{b e _} (tm_pair (a[RenSub ρ]) (u[RenSub ρ]))
   ((tm_pair a u)[RenSub ρ])) in H.
 rewrite !subst_ren in H. symmetry. exact H.
Qed.
End above.
