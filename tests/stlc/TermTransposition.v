From Cats Require Import
  STLC.TermTransposition
  STLC.TermCurrySubstitution
  STLC.TermBinarySubstitution
  STLC.TermBinaryRecovery
  STLC.TermFunctionMap
  STLC.TermRepresentableCurry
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
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Complete natural-Hom comparison with strict below renaming bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z A U Y D V : Ty B).
Let C := CtxCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α β : PointwiseProductF (P Z) (P A) ⇒ P U) (H : α ≈N β)
 (k j : P Z ⇒ P (ty_arr A U)) (K : k ≈N j).
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let comparison : @HomSet N (PointwiseProductF (P Z) (P A)) (P U) ≅[SetCat@{l l _ _}]
  @HomSet N (P Z) (P (ty_arr A U)) := TermCurryHomIso Z A U.
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (a : Tm Γ A) (ρ : Ren Δ Γ).
Example below_forward_native : comparison.1 α Γ z = TermRepresentableCurryN Z A U α Γ z := eq_refl.
Example below_inverse_native : comparison.2.1 k Γ (z,a) = tm_app (k Γ z) a := eq_refl.
Example below_beta : comparison.2.1 (comparison.1 α) ≈N α.
Proof. exact (fst comparison.2.2 α). Qed.
Example below_eta : comparison.1 (comparison.2.1 k) ≈N k.
Proof. exact (snd comparison.2.2 k). Qed.
Example below_forward_rewrite : comparison.1 α ≈N comparison.1 β.
Proof. rewrite H. reflexivity. Qed.
Example below_inverse_rewrite : comparison.2.1 k ≈N comparison.2.1 j.
Proof. rewrite K. reflexivity. Qed.
Fail Definition below_no_native_beta
 : comparison.2.1 (comparison.1 α) Γ (z,a) = α Γ (z,a) := eq_refl.
Fail Definition below_no_native_eta
 : comparison.1 (comparison.2.1 k) Γ z = k Γ z := eq_refl.
Context (p : P Y ⇒ P Z) (q : P D ⇒ P A) (s : P U ⇒ P V).
Example below_natural_forward
 : (TermCurryHomIso Y D V).1 (TermBinaryChangeN Z A U Y D V α p q s) ≈N
  ((TermFunctionMapN A D U V q s ∘Nv comparison.1 α) ∘Nv p).
Proof. exact (term_curry_binary_change Z A U Y D V α p q s). Qed.
Example below_natural_inverse
 : (TermCurryHomIso Y D V).2.1 ((TermFunctionMapN A D U V q s ∘Nv k) ∘Nv p) ≈N
  TermBinaryChangeN Z A U Y D V (comparison.2.1 k) p q s.
Proof. exact (term_uncurry_change Z A U Y D V k p q s). Qed.
Definition below_source := term_uncurry_binary_sub Z A U k.
Example below_rename
 : TmEq@{b e _} ((comparison.2.1 k Γ (z,a))⟨ρ⟩)
  (comparison.2.1 k Δ (z⟨ρ⟩,a⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (comparison.2.1 k)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (z,a)) as L.
 change (TmEq@{b e _} (comparison.2.1 k Δ (z[RenSub ρ],a[RenSub ρ]))
  ((comparison.2.1 k Γ (z,a))[RenSub ρ])) in L.
 rewrite !subst_ren in L. symmetry. exact L.
Qed.
Let functions : P (ty_arr A U) ⇒ P (ty_arr A U) := IdN.
Let application : PointwiseProductF (P (ty_arr A U)) (P A) ⇒ P U :=
 (TermCurryHomIso (ty_arr A U) A U).2.1 functions.
Example below_application_native (f : Tm Γ (ty_arr A U))
 : application Γ (f,a) = tm_app f a := eq_refl.
Example below_application_sub_native
 : TermBinarySub (ty_arr A U) A U application U 𝟘 = tm_app (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Definition below_application_source := term_uncurry_binary_sub (ty_arr A U) A U functions.
End below.

(** Complete natural-Hom comparison with strict above renaming bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z A U Y D V : Ty B).
Let C := CtxCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α β : PointwiseProductF (P Z) (P A) ⇒ P U) (H : α ≈N β)
 (k j : P Z ⇒ P (ty_arr A U)) (K : k ≈N j).
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let comparison : @HomSet N (PointwiseProductF (P Z) (P A)) (P U) ≅[SetCat@{l l _ _}]
  @HomSet N (P Z) (P (ty_arr A U)) := TermCurryHomIso Z A U.
Context (Γ Δ : Ctx B) (z : Tm Γ Z) (a : Tm Γ A) (ρ : Ren Δ Γ).
Example above_forward_native : comparison.1 α Γ z = TermRepresentableCurryN Z A U α Γ z := eq_refl.
Example above_inverse_native : comparison.2.1 k Γ (z,a) = tm_app (k Γ z) a := eq_refl.
Example above_beta : comparison.2.1 (comparison.1 α) ≈N α.
Proof. exact (fst comparison.2.2 α). Qed.
Example above_eta : comparison.1 (comparison.2.1 k) ≈N k.
Proof. exact (snd comparison.2.2 k). Qed.
Example above_forward_rewrite : comparison.1 α ≈N comparison.1 β.
Proof. rewrite H. reflexivity. Qed.
Example above_inverse_rewrite : comparison.2.1 k ≈N comparison.2.1 j.
Proof. rewrite K. reflexivity. Qed.
Fail Definition above_no_native_beta
 : comparison.2.1 (comparison.1 α) Γ (z,a) = α Γ (z,a) := eq_refl.
Fail Definition above_no_native_eta
 : comparison.1 (comparison.2.1 k) Γ z = k Γ z := eq_refl.
Context (p : P Y ⇒ P Z) (q : P D ⇒ P A) (s : P U ⇒ P V).
Example above_natural_forward
 : (TermCurryHomIso Y D V).1 (TermBinaryChangeN Z A U Y D V α p q s) ≈N
  ((TermFunctionMapN A D U V q s ∘Nv comparison.1 α) ∘Nv p).
Proof. exact (term_curry_binary_change Z A U Y D V α p q s). Qed.
Example above_natural_inverse
 : (TermCurryHomIso Y D V).2.1 ((TermFunctionMapN A D U V q s ∘Nv k) ∘Nv p) ≈N
  TermBinaryChangeN Z A U Y D V (comparison.2.1 k) p q s.
Proof. exact (term_uncurry_change Z A U Y D V k p q s). Qed.
Definition above_source := term_uncurry_binary_sub Z A U k.
Example above_rename
 : TmEq@{b e _} ((comparison.2.1 k Γ (z,a))⟨ρ⟩)
  (comparison.2.1 k Δ (z⟨ρ⟩,a⟨ρ⟩)).
Proof.
 pose proof (nat_naturality (comparison.2.1 k)
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (z,a)) as L.
 change (TmEq@{b e _} (comparison.2.1 k Δ (z[RenSub ρ],a[RenSub ρ]))
  ((comparison.2.1 k Γ (z,a))[RenSub ρ])) in L.
 rewrite !subst_ren in L. symmetry. exact L.
Qed.
Let functions : P (ty_arr A U) ⇒ P (ty_arr A U) := IdN.
Let application : PointwiseProductF (P (ty_arr A U)) (P A) ⇒ P U :=
 (TermCurryHomIso (ty_arr A U) A U).2.1 functions.
Example above_application_native (f : Tm Γ (ty_arr A U))
 : application Γ (f,a) = tm_app f a := eq_refl.
Example above_application_sub_native
 : TermBinarySub (ty_arr A U) A U application U 𝟘 = tm_app (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Definition above_application_source := term_uncurry_binary_sub (ty_arr A U) A U functions.
End above.
