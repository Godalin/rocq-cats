From Cats Require Import
  STLC.TermInternalComposition
  STLC.TermCartesianPresheaf
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Functor.FiniteProducts
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Exponential.InternalHom.
From Cats.Set.Category Require Import
  Core
  Product.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Original internal composition data and laws at the below bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z A U V W Y : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermEmbedding.TermSyntaxF.
Local Instance below_sp : HasProduct T := TyCat_HasProduct B.
Local Instance below_se : HasExponential below_sp := TyCat_HasExponential B.
Local Instance below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (h : P Z ⇒ P (ty_arr V W)) (g g' : P Z ⇒ P (ty_arr U V))
 (f f' : P Z ⇒ P (ty_arr A U)) (a : P Z ⇒ P A) (p : P Y ⇒ P Z)
 (Hg : g ≈N g') (Hf : f ≈N f').
Definition below_evaluation := term_compose_apply Z A U V g f a.
Definition below_unit_l := term_compose_id_l Z A U f.
Definition below_unit_r := term_compose_id_r Z A U f.
Definition below_assoc := term_compose_assoc Z A U V W h g f.
Definition below_identity_eval := term_identity_apply Z A a.
Definition below_parameter := term_compose_parameter Y Z A U V g f p.
Definition below_identity_parameter := term_identity_parameter Y Z A p.
Definition below_recover := term_compose_recover Z A U V g f.
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (ρ : Ren Δ Γ).
Example below_compose_native
 : TermComposeN Z A U V g f Γ z =
  fmap F (@internal_comp T below_sp below_se A U V) Γ (tm_pair (g Γ z) (f Γ z)) := eq_refl.
Example below_identity_native
 : TermIdentityN Z A Γ z =
  (tm_lam (tm_snd (tm_pair (# (↑v 𝟘)) (# 𝟘))))[sub_empty ▻Sub z] := eq_refl.
Example below_apply_native : TermApplyN Z A U f a Γ z = tm_app (f Γ z) (a Γ z) := eq_refl.
Example below_compose_rewrite : TermComposeN Z A U V g f ≈N TermComposeN Z A U V g' f'.
Proof. rewrite Hg, Hf. reflexivity. Qed.
Example below_apply_rewrite : TermApplyN Z A U f a ≈N TermApplyN Z A U f' a.
Proof. rewrite Hf. reflexivity. Qed.
Fail Definition below_no_native_left
 : TermComposeN Z A U U (TermIdentityN Z U) f Γ z = f Γ z := eq_refl.
Fail Definition below_no_native_right
 : TermComposeN Z A A U f (TermIdentityN Z A) Γ z = f Γ z := eq_refl.
Example below_rename
 : TmEq@{b e _} ((TermComposeN Z A U V g f Γ z)⟨ρ⟩)
  (TermComposeN Z A U V g f Δ (z⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermComposeN Z A U V g f)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) z) as K.
 change (TmEq@{b e _} (TermComposeN Z A U V g f Δ (z[RenSub ρ]))
   ((TermComposeN Z A U V g f Γ z)[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
Let projection : P (ty_prod (ty_arr A U) A) ⇒ P (ty_arr A U) :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P (ty_arr A U)) (P A) ∘Nv TermProductSplitN (ty_arr A U) A.
Definition below_actual_unit := term_compose_id_l (ty_prod (ty_arr A U) A) A U projection.
Example below_actual_native (t : Tm Γ (ty_prod (ty_arr A U) A))
 : TermComposeN (ty_prod (ty_arr A U) A) A U U
   (TermIdentityN (ty_prod (ty_arr A U) A) U) projection Γ t =
   TermInternalCompN A U U Γ (TermIdentityN (ty_prod (ty_arr A U) A) U Γ t,tm_fst t) := eq_refl.
End below.

(** Original internal composition data and laws at the above bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z A U V W Y : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T (FctCat (C^op) SetCat@{b e _ l}) := TermEmbedding.TermSyntaxF.
Local Instance above_sp : HasProduct T := TyCat_HasProduct B.
Local Instance above_se : HasExponential above_sp := TyCat_HasExponential B.
Local Instance above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (h : P Z ⇒ P (ty_arr V W)) (g g' : P Z ⇒ P (ty_arr U V))
 (f f' : P Z ⇒ P (ty_arr A U)) (a : P Z ⇒ P A) (p : P Y ⇒ P Z)
 (Hg : g ≈N g') (Hf : f ≈N f').
Definition above_evaluation := term_compose_apply Z A U V g f a.
Definition above_unit_l := term_compose_id_l Z A U f.
Definition above_unit_r := term_compose_id_r Z A U f.
Definition above_assoc := term_compose_assoc Z A U V W h g f.
Definition above_identity_eval := term_identity_apply Z A a.
Definition above_parameter := term_compose_parameter Y Z A U V g f p.
Definition above_identity_parameter := term_identity_parameter Y Z A p.
Definition above_recover := term_compose_recover Z A U V g f.
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (ρ : Ren Δ Γ).
Example above_compose_native
 : TermComposeN Z A U V g f Γ z =
  fmap F (@internal_comp T above_sp above_se A U V) Γ (tm_pair (g Γ z) (f Γ z)) := eq_refl.
Example above_identity_native
 : TermIdentityN Z A Γ z =
  (tm_lam (tm_snd (tm_pair (# (↑v 𝟘)) (# 𝟘))))[sub_empty ▻Sub z] := eq_refl.
Example above_apply_native : TermApplyN Z A U f a Γ z = tm_app (f Γ z) (a Γ z) := eq_refl.
Example above_compose_rewrite : TermComposeN Z A U V g f ≈N TermComposeN Z A U V g' f'.
Proof. rewrite Hg, Hf. reflexivity. Qed.
Example above_apply_rewrite : TermApplyN Z A U f a ≈N TermApplyN Z A U f' a.
Proof. rewrite Hf. reflexivity. Qed.
Fail Definition above_no_native_left
 : TermComposeN Z A U U (TermIdentityN Z U) f Γ z = f Γ z := eq_refl.
Fail Definition above_no_native_right
 : TermComposeN Z A A U f (TermIdentityN Z A) Γ z = f Γ z := eq_refl.
Example above_rename
 : TmEq@{b e _} ((TermComposeN Z A U V g f Γ z)⟨ρ⟩)
  (TermComposeN Z A U V g f Δ (z⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermComposeN Z A U V g f)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) z) as K.
 change (TmEq@{b e _} (TermComposeN Z A U V g f Δ (z[RenSub ρ]))
   ((TermComposeN Z A U V g f Γ z)[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
Let projection : P (ty_prod (ty_arr A U) A) ⇒ P (ty_arr A U) :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P (ty_arr A U)) (P A) ∘Nv TermProductSplitN (ty_arr A U) A.
Definition above_actual_unit := term_compose_id_l (ty_prod (ty_arr A U) A) A U projection.
Example above_actual_native (t : Tm Γ (ty_prod (ty_arr A U) A))
 : TermComposeN (ty_prod (ty_arr A U) A) A U U
   (TermIdentityN (ty_prod (ty_arr A U) A) U) projection Γ t =
   TermInternalCompN A U U Γ (TermIdentityN (ty_prod (ty_arr A U) A) U Γ t,tm_fst t) := eq_refl.
End above.
