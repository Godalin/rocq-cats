From Cats Require Import
  STLC.TermBinaryRecovery
  STLC.TermCurryEmbedding
  STLC.TermEmbedding
  STLC.TermCartesianPresheaf
  STLC.TermRepresentableCurry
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
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Binary operations and strict below renaming consumers. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z A U : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let Q := PointwiseProductF (P Z) (P A).
Context (α β : Q ⇒ P U) (H : α ≈N β) (σ : @Hom T (ty_prod Z A) U).
Definition below_round_target := term_binary_image_sub Z A U α.
Definition below_round_source := term_binary_sub_image Z A U σ.
Definition below_curry_image := term_binary_curry_image Z A U α.
Definition below_curry_sub := term_binary_curry_sub Z A U α.
Example below_read_native
 : TermBinarySub Z A U α U 𝟘 =
   α (∅ ▻ ty_prod Z A) (tm_fst (# 𝟘),tm_snd (# 𝟘)) := eq_refl.
Example below_source_rewrite : TermBinarySub Z A U α ≈ TermBinarySub Z A U β.
Proof. rewrite H. reflexivity. Qed.
Let pairing : Q ⇒ P (ty_prod Z A) := TermProductPairN Z A.
Example below_pair_native
 : TermBinarySub Z A (ty_prod Z A) pairing (ty_prod Z A) 𝟘 =
   tm_pair (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Example below_application_native
 : TermBinarySub (ty_arr A U) A U (TermApplicationN A U) U 𝟘 =
   tm_app (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Definition below_application_curry :=
 term_binary_curry_sub (ty_arr A U) A U (TermApplicationN A U).
Example below_pair_specified
 : TmEq@{b e _}
   (TermBinarySub Z A (ty_prod Z A) pairing (ty_prod Z A) 𝟘) (# 𝟘).
Proof. apply tm_eq_product_η. Qed.
Fail Definition below_no_native_pair
 : TermBinarySub Z A (ty_prod Z A) pairing (ty_prod Z A) 𝟘 = (# 𝟘) := eq_refl.
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (a : Tm Γ A) (ρ : Ren Δ Γ).
Example below_rename
 : TmEq@{b e _} ((TermBinaryImageN Z A U σ Γ (z,a))⟨ρ⟩)
   (TermBinaryImageN Z A U σ Δ (z⟨ρ⟩,a⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermBinaryImageN Z A U σ)
   (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (z,a)) as K.
 change (TmEq@{b e _} (TermBinaryImageN Z A U σ Δ (z[RenSub ρ],a[RenSub ρ]))
   ((TermBinaryImageN Z A U σ Γ (z,a))[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
End below.

(** Binary operations and strict above renaming consumers. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z A U : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let Q := PointwiseProductF (P Z) (P A).
Context (α β : Q ⇒ P U) (H : α ≈N β) (σ : @Hom T (ty_prod Z A) U).
Definition above_round_target := term_binary_image_sub Z A U α.
Definition above_round_source := term_binary_sub_image Z A U σ.
Definition above_curry_image := term_binary_curry_image Z A U α.
Definition above_curry_sub := term_binary_curry_sub Z A U α.
Example above_read_native
 : TermBinarySub Z A U α U 𝟘 =
   α (∅ ▻ ty_prod Z A) (tm_fst (# 𝟘),tm_snd (# 𝟘)) := eq_refl.
Example above_source_rewrite : TermBinarySub Z A U α ≈ TermBinarySub Z A U β.
Proof. rewrite H. reflexivity. Qed.
Let pairing : Q ⇒ P (ty_prod Z A) := TermProductPairN Z A.
Example above_pair_native
 : TermBinarySub Z A (ty_prod Z A) pairing (ty_prod Z A) 𝟘 =
   tm_pair (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Example above_application_native
 : TermBinarySub (ty_arr A U) A U (TermApplicationN A U) U 𝟘 =
   tm_app (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Definition above_application_curry :=
 term_binary_curry_sub (ty_arr A U) A U (TermApplicationN A U).
Example above_pair_specified
 : TmEq@{b e _}
   (TermBinarySub Z A (ty_prod Z A) pairing (ty_prod Z A) 𝟘) (# 𝟘).
Proof. apply tm_eq_product_η. Qed.
Fail Definition above_no_native_pair
 : TermBinarySub Z A (ty_prod Z A) pairing (ty_prod Z A) 𝟘 = (# 𝟘) := eq_refl.
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (a : Tm Γ A) (ρ : Ren Δ Γ).
Example above_rename
 : TmEq@{b e _} ((TermBinaryImageN Z A U σ Γ (z,a))⟨ρ⟩)
   (TermBinaryImageN Z A U σ Δ (z⟨ρ⟩,a⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (TermBinaryImageN Z A U σ)
   (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (z,a)) as K.
 change (TmEq@{b e _} (TermBinaryImageN Z A U σ Δ (z[RenSub ρ],a[RenSub ρ]))
   ((TermBinaryImageN Z A U σ Γ (z,a))[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
End above.
