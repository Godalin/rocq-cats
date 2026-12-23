From Cats Require Import
  STLC.TermCurrySubstitution
  STLC.TermBinarySubstitution
  STLC.TermBinaryRecovery
  STLC.TermFunctionMap
  STLC.TermRepresentableCurry
  STLC.TermCartesianPresheaf
  STLC.TermPresheaf
  STLC.TermEmbedding
  STLC.TypeCategory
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
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Actual three-way curry paths at the below renaming bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z A U Y D V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α : PointwiseProductF (P Z) (P A) ⇒ P U)
 (p : P Y ⇒ P Z) (q : P D ⇒ P A) (s : P U ⇒ P V).
Context (Γ Δ : Ctx B) (y : Tm Γ Y) (ρ : Ren Δ Γ).
Let changed : PointwiseProductF (P Y) (P D) ⇒ P V := TermBinaryChangeN Z A U Y D V α p q s.
Let curried : P Y ⇒ P (ty_arr D V) := TermRepresentableCurryN Y D V changed.
Definition below_natural_square := term_curry_binary_change Z A U Y D V α p q s.
Definition below_source_square := term_curry_binary_sub Z A U Y D V α p q s.
Context (pi : P Y ≅N P Z) (qi : P D ≅N P A) (si : P U ≅N P V).
Definition below_inverse_l := term_curry_binary_inverse_l Z A U Y D V α pi qi si.
Context (β : PointwiseProductF (P Y) (P D) ⇒ P V).
Definition below_inverse_r := term_curry_binary_inverse_r Z A U Y D V β pi qi si.
Example below_selected_native
 : curried Γ y =
 (tm_lam (s ((∅ ▻ Y) ▻ D) (α ((∅ ▻ Y) ▻ D)
   (p ((∅ ▻ Y) ▻ D) (# (↑v 𝟘)),q ((∅ ▻ Y) ▻ D) (# 𝟘)))))[sub_empty ▻Sub y] := eq_refl.
Example below_recovered_native
 : term_syntax_preimage curried (ty_arr D V) 𝟘 =
 (tm_lam (s ((∅ ▻ Y) ▻ D) (α ((∅ ▻ Y) ▻ D)
   (p ((∅ ▻ Y) ▻ D) (# (↑v 𝟘)),q ((∅ ▻ Y) ▻ D) (# 𝟘)))))[sub_empty ▻Sub (# 𝟘)] := eq_refl.
Example below_rewrite
 : (curried ∘Nv IdN) ≈N
   (((TermFunctionMapN A D U V q s ∘Nv TermRepresentableCurryN Z A U α) ∘Nv p) ∘Nv IdN).
Proof.
 assert (K : curried ≈N ((TermFunctionMapN A D U V q s ∘Nv TermRepresentableCurryN Z A U α) ∘Nv p))
  by exact (term_curry_binary_change Z A U Y D V α p q s).
 rewrite K. reflexivity.
Qed.
Fail Definition below_no_native_square
 : curried Γ y = TermFunctionMapN A D U V q s Γ (TermRepresentableCurryN Z A U α Γ (p Γ y)) := eq_refl.
Example below_rename
 : TmEq@{b e _} ((curried Γ y)⟨ρ⟩) (curried Δ (y⟨ρ⟩)).
Proof.
 pose proof (nat_naturality curried
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) y) as K.
 change (TmEq@{b e _} (curried Δ (y[RenSub ρ])) ((curried Γ y)[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
Let fp : P (ty_prod (ty_arr A U) Y) ⇒ P (ty_arr A U) :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P (ty_arr A U)) (P Y) ∘Nv TermProductSplitN (ty_arr A U) Y.
Let ap : P (ty_prod A D) ⇒ P A :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P A) (P D) ∘Nv TermProductSplitN A D.
Let duplicate : P U ⇒ P (ty_prod U U) :=
 TermProductPairN U U ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let body : PointwiseProductF (P (ty_prod (ty_arr A U) Y)) (P (ty_prod A D)) ⇒ P (ty_prod U U) :=
 TermBinaryChangeN (ty_arr A U) A U (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U)
   (TermApplicationN A U) fp ap duplicate.
Let actual : P (ty_prod (ty_arr A U) Y) ⇒ P (ty_arr (ty_prod A D) (ty_prod U U)) :=
 TermRepresentableCurryN (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U) body.
Example below_actual_native (t : Tm Γ (ty_prod (ty_arr A U) Y))
 : actual Γ t = (tm_lam (tm_pair
  (tm_app (tm_fst (# (↑v 𝟘))) (tm_fst (# 𝟘)))
  (tm_app (tm_fst (# (↑v 𝟘))) (tm_fst (# 𝟘)))))[sub_empty ▻Sub t] := eq_refl.
Example below_actual_beta (t : Tm Γ (ty_prod (ty_arr A U) Y)) (a : Tm Γ (ty_prod A D))
 : TmEq@{b e _} (tm_app (actual Γ t) a)
  (tm_pair (tm_app (tm_fst t) (tm_fst a)) (tm_app (tm_fst t) (tm_fst a))).
Proof. exact (term_representable_curry_β (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U) body t a). Qed.
Definition below_actual_source := term_curry_binary_sub (ty_arr A U) A U
 (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U) (TermApplicationN A U) fp ap duplicate.
End below.

(** Actual three-way curry paths at the above renaming bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z A U Y D V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α : PointwiseProductF (P Z) (P A) ⇒ P U)
 (p : P Y ⇒ P Z) (q : P D ⇒ P A) (s : P U ⇒ P V).
Context (Γ Δ : Ctx B) (y : Tm Γ Y) (ρ : Ren Δ Γ).
Let changed : PointwiseProductF (P Y) (P D) ⇒ P V := TermBinaryChangeN Z A U Y D V α p q s.
Let curried : P Y ⇒ P (ty_arr D V) := TermRepresentableCurryN Y D V changed.
Definition above_natural_square := term_curry_binary_change Z A U Y D V α p q s.
Definition above_source_square := term_curry_binary_sub Z A U Y D V α p q s.
Context (pi : P Y ≅N P Z) (qi : P D ≅N P A) (si : P U ≅N P V).
Definition above_inverse_l := term_curry_binary_inverse_l Z A U Y D V α pi qi si.
Context (β : PointwiseProductF (P Y) (P D) ⇒ P V).
Definition above_inverse_r := term_curry_binary_inverse_r Z A U Y D V β pi qi si.
Example above_selected_native
 : curried Γ y =
 (tm_lam (s ((∅ ▻ Y) ▻ D) (α ((∅ ▻ Y) ▻ D)
   (p ((∅ ▻ Y) ▻ D) (# (↑v 𝟘)),q ((∅ ▻ Y) ▻ D) (# 𝟘)))))[sub_empty ▻Sub y] := eq_refl.
Example above_recovered_native
 : term_syntax_preimage curried (ty_arr D V) 𝟘 =
 (tm_lam (s ((∅ ▻ Y) ▻ D) (α ((∅ ▻ Y) ▻ D)
   (p ((∅ ▻ Y) ▻ D) (# (↑v 𝟘)),q ((∅ ▻ Y) ▻ D) (# 𝟘)))))[sub_empty ▻Sub (# 𝟘)] := eq_refl.
Example above_rewrite
 : (curried ∘Nv IdN) ≈N
   (((TermFunctionMapN A D U V q s ∘Nv TermRepresentableCurryN Z A U α) ∘Nv p) ∘Nv IdN).
Proof.
 assert (K : curried ≈N ((TermFunctionMapN A D U V q s ∘Nv TermRepresentableCurryN Z A U α) ∘Nv p))
  by exact (term_curry_binary_change Z A U Y D V α p q s).
 rewrite K. reflexivity.
Qed.
Fail Definition above_no_native_square
 : curried Γ y = TermFunctionMapN A D U V q s Γ (TermRepresentableCurryN Z A U α Γ (p Γ y)) := eq_refl.
Example above_rename
 : TmEq@{b e _} ((curried Γ y)⟨ρ⟩) (curried Δ (y⟨ρ⟩)).
Proof.
 pose proof (nat_naturality curried
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) y) as K.
 change (TmEq@{b e _} (curried Δ (y[RenSub ρ])) ((curried Γ y)[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
Let fp : P (ty_prod (ty_arr A U) Y) ⇒ P (ty_arr A U) :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P (ty_arr A U)) (P Y) ∘Nv TermProductSplitN (ty_arr A U) Y.
Let ap : P (ty_prod A D) ⇒ P A :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P A) (P D) ∘Nv TermProductSplitN A D.
Let duplicate : P U ⇒ P (ty_prod U U) :=
 TermProductPairN U U ∘Nv PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Let body : PointwiseProductF (P (ty_prod (ty_arr A U) Y)) (P (ty_prod A D)) ⇒ P (ty_prod U U) :=
 TermBinaryChangeN (ty_arr A U) A U (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U)
   (TermApplicationN A U) fp ap duplicate.
Let actual : P (ty_prod (ty_arr A U) Y) ⇒ P (ty_arr (ty_prod A D) (ty_prod U U)) :=
 TermRepresentableCurryN (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U) body.
Example above_actual_native (t : Tm Γ (ty_prod (ty_arr A U) Y))
 : actual Γ t = (tm_lam (tm_pair
  (tm_app (tm_fst (# (↑v 𝟘))) (tm_fst (# 𝟘)))
  (tm_app (tm_fst (# (↑v 𝟘))) (tm_fst (# 𝟘)))))[sub_empty ▻Sub t] := eq_refl.
Example above_actual_beta (t : Tm Γ (ty_prod (ty_arr A U) Y)) (a : Tm Γ (ty_prod A D))
 : TmEq@{b e _} (tm_app (actual Γ t) a)
  (tm_pair (tm_app (tm_fst t) (tm_fst a)) (tm_app (tm_fst t) (tm_fst a))).
Proof. exact (term_representable_curry_β (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U) body t a). Qed.
Definition above_actual_source := term_curry_binary_sub (ty_arr A U) A U
 (ty_prod (ty_arr A U) Y) (ty_prod A D) (ty_prod U U) (TermApplicationN A U) fp ap duplicate.
End above.
