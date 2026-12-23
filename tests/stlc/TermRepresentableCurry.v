From Cats Require Import
  STLC.TermRepresentableCurry
  STLC.TermPresheaf
  STLC.TermCartesianPresheaf
  STLC.SubstitutionRepresentation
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

(** * Actual Binary Syntax Transposition Consumers *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** renaming_below *)

Section renaming_below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z A U : Ty B).
Let C := CtxCat@{b e l} B.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.
Local Instance renaming_below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let Q := PointwiseProductF (P Z) (P A).
Context (α β : Q ⇒ P U) (Γ Δ : Ctx B) (z : Tm Γ Z) (a : Tm Γ A).
Let curry : P Z ⇒ P (ty_arr A U) := TermRepresentableCurryN Z A U α.
Example renaming_below_original_lambda_native
  : term_representable_transpose Z A U α (ty_arr A U) var_zero =
      tm_lam (α ((∅ ▻ Z) ▻ A) (# (↑v 𝟘), # 𝟘)) := eq_refl.
Example renaming_below_curry_native
  : curry Γ z =
      (tm_lam (α ((∅ ▻ Z) ▻ A) (# (↑v 𝟘), # 𝟘)))[sub_empty ▻Sub z] := eq_refl.
Example renaming_below_binary_parameter_native
  : term_binary_sub Z A z a Z (↑v 𝟘) = z := eq_refl.
Example renaming_below_binary_argument_native
  : term_binary_sub Z A z a A 𝟘 = a := eq_refl.
Example renaming_below_beta
  : @carrier_equiv (P U Γ) (tm_app (curry Γ z) a) (α Γ (z,a)).
Proof. exact (term_representable_curry_β Z A U α z a). Qed.
Example renaming_below_nat_beta
  : (TermApplicationN A U ∘Nv PointwiseProductN curry IdN) ≈N α.
Proof. exact (term_representable_curry_nat_β Z A U α). Qed.
Example renaming_below_uniqueness (k : P Z ⇒ P (ty_arr A U))
    (H : (TermApplicationN A U ∘Nv PointwiseProductN k IdN) ≈N α)
  : k ≈N curry.
Proof. exact (term_representable_curry_unique Z A U α k H). Qed.
Example renaming_below_eta (k : P Z ⇒ P (ty_arr A U))
  : k ≈N TermRepresentableCurryN Z A U
      (TermApplicationN A U ∘Nv PointwiseProductN k IdN).
Proof. exact (term_representable_curry_η Z A U k). Qed.
Example renaming_below_actual_rewrite (H : α ≈N β)
  : (TermRepresentableCurryN Z A U α ∘Nv IdN) ≈N
      (TermRepresentableCurryN Z A U β ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_below_assignment_rewrite (H : α ≈N β)
  : TermBinaryAssignmentsN Z A U α ≈N TermBinaryAssignmentsN Z A U β.
Proof. rewrite H. reflexivity. Qed.
Example renaming_below_transpose_rewrite (H : α ≈N β)
  : @SubTmEq@{b e _} B (∅ ▻ Z) (∅ ▻ (ty_arr A U))
      (term_representable_transpose Z A U α) (term_representable_transpose Z A U β).
Proof. rewrite H. reflexivity. Qed.
Example renaming_below_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((curry Γ z)⟨ρ⟩) (curry Δ (z⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct W C) in
  pose proof (nat_naturality curry (fmap inclusion ρ) z) as H.
  change (TmEq@{b e _} (curry Δ (z[RenSub ρ])) ((curry Γ z)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.

(** The original application is the actual binary consumer. *)
Let app : PointwiseProductF (P (ty_arr A U)) (P A) ⇒ P U := TermApplicationN A U.
Let app_curry : P (ty_arr A U) ⇒ P (ty_arr A U) :=
  TermRepresentableCurryN (ty_arr A U) A U app.
Context (f : Tm Γ (ty_arr A U)).
Example renaming_below_application_native : app Γ (f,a) = tm_app f a := eq_refl.
Example renaming_below_application_lambda_native
  : app_curry Γ f = tm_lam (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_below_application_eta : IdN ≈N app_curry.
Proof.
  refine (term_representable_curry_unique (ty_arr A U) A U app IdN _).
  intros Ξ [g v]. reflexivity.
Qed.
Fail Definition renaming_below_no_native_eta : app_curry Γ f = f := eq_refl.

(** Consume the accepted product comparison with a captured parameter. *)
Let pair_binary : PointwiseProductF (P Z) (P A) ⇒ P (ty_prod Z A) := TermProductPairN Z A.
Let pair_curry : P Z ⇒ P (ty_arr A (ty_prod Z A)) :=
  TermRepresentableCurryN Z A (ty_prod Z A) pair_binary.
Example renaming_below_pair_lambda_native
  : pair_curry Γ z = tm_lam (tm_pair (z⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_below_pair_beta
  : @carrier_equiv (P (ty_prod Z A) Γ)
      (tm_app (pair_curry Γ z) a) (tm_pair z a).
Proof. exact (term_representable_curry_β Z A (ty_prod Z A) pair_binary z a). Qed.
Fail Definition renaming_below_no_native_pair_beta
  : tm_app (pair_curry Γ z) a = tm_pair z a := eq_refl.
End renaming_below.

(** ** renaming_above *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z A U : Ty B).
Let C := CtxCat@{b e l} B.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.
Local Instance renaming_above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let Q := PointwiseProductF (P Z) (P A).
Context (α β : Q ⇒ P U) (Γ Δ : Ctx B) (z : Tm Γ Z) (a : Tm Γ A).
Let curry : P Z ⇒ P (ty_arr A U) := TermRepresentableCurryN Z A U α.
Example renaming_above_original_lambda_native
  : term_representable_transpose Z A U α (ty_arr A U) var_zero =
      tm_lam (α ((∅ ▻ Z) ▻ A) (# (↑v 𝟘), # 𝟘)) := eq_refl.
Example renaming_above_curry_native
  : curry Γ z =
      (tm_lam (α ((∅ ▻ Z) ▻ A) (# (↑v 𝟘), # 𝟘)))[sub_empty ▻Sub z] := eq_refl.
Example renaming_above_binary_parameter_native
  : term_binary_sub Z A z a Z (↑v 𝟘) = z := eq_refl.
Example renaming_above_binary_argument_native
  : term_binary_sub Z A z a A 𝟘 = a := eq_refl.
Example renaming_above_beta
  : @carrier_equiv (P U Γ) (tm_app (curry Γ z) a) (α Γ (z,a)).
Proof. exact (term_representable_curry_β Z A U α z a). Qed.
Example renaming_above_nat_beta
  : (TermApplicationN A U ∘Nv PointwiseProductN curry IdN) ≈N α.
Proof. exact (term_representable_curry_nat_β Z A U α). Qed.
Example renaming_above_uniqueness (k : P Z ⇒ P (ty_arr A U))
    (H : (TermApplicationN A U ∘Nv PointwiseProductN k IdN) ≈N α)
  : k ≈N curry.
Proof. exact (term_representable_curry_unique Z A U α k H). Qed.
Example renaming_above_eta (k : P Z ⇒ P (ty_arr A U))
  : k ≈N TermRepresentableCurryN Z A U
      (TermApplicationN A U ∘Nv PointwiseProductN k IdN).
Proof. exact (term_representable_curry_η Z A U k). Qed.
Example renaming_above_actual_rewrite (H : α ≈N β)
  : (TermRepresentableCurryN Z A U α ∘Nv IdN) ≈N
      (TermRepresentableCurryN Z A U β ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_assignment_rewrite (H : α ≈N β)
  : TermBinaryAssignmentsN Z A U α ≈N TermBinaryAssignmentsN Z A U β.
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_transpose_rewrite (H : α ≈N β)
  : @SubTmEq@{b e _} B (∅ ▻ Z) (∅ ▻ (ty_arr A U))
      (term_representable_transpose Z A U α) (term_representable_transpose Z A U β).
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((curry Γ z)⟨ρ⟩) (curry Δ (z⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct W C) in
  pose proof (nat_naturality curry (fmap inclusion ρ) z) as H.
  change (TmEq@{b e _} (curry Δ (z[RenSub ρ])) ((curry Γ z)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.

(** The original application is the actual binary consumer. *)
Let app : PointwiseProductF (P (ty_arr A U)) (P A) ⇒ P U := TermApplicationN A U.
Let app_curry : P (ty_arr A U) ⇒ P (ty_arr A U) :=
  TermRepresentableCurryN (ty_arr A U) A U app.
Context (f : Tm Γ (ty_arr A U)).
Example renaming_above_application_native : app Γ (f,a) = tm_app f a := eq_refl.
Example renaming_above_application_lambda_native
  : app_curry Γ f = tm_lam (tm_app (f⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_above_application_eta : IdN ≈N app_curry.
Proof.
  refine (term_representable_curry_unique (ty_arr A U) A U app IdN _).
  intros Ξ [g v]. reflexivity.
Qed.
Fail Definition renaming_above_no_native_eta : app_curry Γ f = f := eq_refl.

(** Consume the accepted product comparison with a captured parameter. *)
Let pair_binary : PointwiseProductF (P Z) (P A) ⇒ P (ty_prod Z A) := TermProductPairN Z A.
Let pair_curry : P Z ⇒ P (ty_arr A (ty_prod Z A)) :=
  TermRepresentableCurryN Z A (ty_prod Z A) pair_binary.
Example renaming_above_pair_lambda_native
  : pair_curry Γ z = tm_lam (tm_pair (z⟨(@ren_weaken B Γ A)⟩) (# 𝟘)) := eq_refl.
Example renaming_above_pair_beta
  : @carrier_equiv (P (ty_prod Z A) Γ)
      (tm_app (pair_curry Γ z) a) (tm_pair z a).
Proof. exact (term_representable_curry_β Z A (ty_prod Z A) pair_binary z a). Qed.
Fail Definition renaming_above_no_native_pair_beta
  : tm_app (pair_curry Γ z) a = tm_pair z a := eq_refl.
End renaming_above.
