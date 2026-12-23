From Cats Require Import
  STLC.TermPresheaf
  STLC.Category
  STLC.RenamingCategory
  STLC.NormalPresheaf.
From Cats.Set.Category Require Import Core.
From Cats Require Import
  STLC.SubstitutionRepresentation
  STLC.Exponential
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core.
From Cats.Set.Category Require Import Hom.
From Cats Require Import Cat.Yoneda.

(** * Raw Term Presheaf Consumers *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** equality_above *)

Section equality_above.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A U : Ty B).
Let C := CtxCat@{b e l} B.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.
Let inclusion : Fct W C := RenamingToContextF B.
Let readU : @ℎ2F C (∅ ▻ U) ⇒ P U := SingletonTermN U.
Let writeU : P U ⇒ @ℎ2F C (∅ ▻ U) := TermSingletonN U.

Definition equality_above_restriction
  : (TmSubstitutionPsh U : Fct (C^op) SetCat@{b e _ e}) ∘F inclusion^opF ⇒
      (TmRenamingPsh U : Fct (W^op) SetCat@{b e _ e})
  := TermRenamingRestrictionN U.

Definition equality_above_singleton_iso
  : @ℎ2F C (∅ ▻ U) ≅N P U := singleton_term_nat_iso U.
Definition equality_above_restriction_iso
  : (TmSubstitutionPsh U : Fct (C^op) SetCat@{b e _ e}) ∘F inclusion^opF ≅N
      (TmRenamingPsh U : Fct (W^op) SetCat@{b e _ e})
  := term_renaming_restriction_iso U.

Example equality_above_stored_singleton_inverse (Ξ : Ctx B) (v : Tm Ξ U)
  : InvN (equality_above_singleton_iso).1 (equality_above_singleton_iso).2 Ξ v U 𝟘 = v := eq_refl.
Example equality_above_stored_restriction_inverse (Ξ : Ctx B) (v : Tm Ξ U)
  : InvN (equality_above_restriction_iso).1 (equality_above_restriction_iso).2 Ξ v = v := eq_refl.

Context (Γ Δ Θ : Ctx B) (t u : Tm Γ U) (σ τ : Sub Δ Γ).
Context (ξ ξ' : Sub Δ (∅ ▻ U)).
Example equality_above_substitution_native
  : fmap (P U) σ t = t[σ] := eq_refl.
Example equality_above_read_native
  : SingletonTermN U Γ (TermSingletonN U Γ t) = t := eq_refl.
Example equality_above_assignment_native
  : TermSingletonN U Δ (SingletonTermN U Δ ξ) U 𝟘 = ξ U 𝟘 := eq_refl.
Example equality_above_restrict_native
  : equality_above_restriction Γ t = t := eq_refl.
Example equality_above_read_rewrite (H : @HomEq C _ _ ξ ξ')
  : readU Δ ξ ≈S readU Δ ξ'.
Proof. rewrite H. reflexivity. Qed.
Example equality_above_write_rewrite (H : @carrier_equiv (P U Γ) t u)
  : @HomEq C _ _ (writeU Γ t) (writeU Γ u).
Proof. rewrite H. reflexivity. Qed.
Example equality_above_action_rewrite (H : @HomEq C _ _ σ τ)
  : fmap (P U) σ t ≈S fmap (P U) τ t.
Proof. rewrite H. reflexivity. Qed.
Example equality_above_beta_not_raw
  : TmEq@{b e _} ((ƛ (# 𝟘)) · t) t.
Proof. apply tm_eq_function_β. Qed.
Fail Definition equality_above_no_beta_conversion
  : ((ƛ (# 𝟘)) · t) = t := eq_refl.

(** Consume Yoneda on raw terms, then the accepted original transpose. *)
Context (α : @ℎ1F (C^op) (Γ ▻ A) ⇒ P U).
Definition equality_above_assignments
  : SubstitutionSyntaxN@{b e l _ _ _ _} (Γ ▻ A) U
  := TermSingletonN U ∘Nv α.
Example equality_above_yoneda_reconstruct (ζ : Sub Δ (Γ ▻ A))
  : TmEq@{b e _} ((α (Γ ▻ A) sub_id)[ζ]) (α Δ ζ).
Proof. exact (yoneda_func_inv_func α Δ ζ). Qed.
Example equality_above_recovery_native
  : substitution_syntax_term equality_above_assignments U 𝟘 = α (Γ ▻ A) sub_id := eq_refl.
Example equality_above_lambda_native
  : substitution_syntax_transpose equality_above_assignments (ty_arr A U) 𝟘 =
      ƛ (α (Γ ▻ A) sub_id) := eq_refl.
Check (substitution_syntax_transpose_β equality_above_assignments).
Check (substitution_syntax_transpose_component equality_above_assignments
  (@sub_id B (Γ ▻ A))).
Check (substitution_syntax_transpose_unique equality_above_assignments).

(** An actual application is unchanged by the two singleton views. *)
Definition equality_above_application
  : @ℎ1F (C^op) ((∅ ▻ (ty_arr A U)) ▻ A) ⇒ P U
  := SingletonTermN U ∘Nv SubstitutionSyntaxOfTerm (singleton_eval A U).
Definition equality_above_application_assignments
  : SubstitutionSyntaxN@{b e l _ _ _ _} ((∅ ▻ (ty_arr A U)) ▻ A) U
  := TermSingletonN U ∘Nv equality_above_application.
Example equality_above_application_native
  : substitution_syntax_transpose equality_above_application_assignments (ty_arr A U) 𝟘 =
      ƛ ((# (↑v 𝟘)) · (# 𝟘)) := eq_refl.
End equality_above.

(** ** renaming_above *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (A U : Ty B).
Let C := CtxCat@{b e l} B.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.
Let inclusion : Fct W C := RenamingToContextF B.
Let readU : @ℎ2F C (∅ ▻ U) ⇒ P U := SingletonTermN U.
Let writeU : P U ⇒ @ℎ2F C (∅ ▻ U) := TermSingletonN U.

Definition renaming_above_restriction
  : (TmSubstitutionPsh U : Fct (C^op) SetCat@{b e _ e}) ∘F inclusion^opF ⇒
      (TmRenamingPsh U : Fct (W^op) SetCat@{b e _ e})
  := TermRenamingRestrictionN U.

Definition renaming_above_singleton_iso
  : @ℎ2F C (∅ ▻ U) ≅N P U := singleton_term_nat_iso U.
Definition renaming_above_restriction_iso
  : (TmSubstitutionPsh U : Fct (C^op) SetCat@{b e _ e}) ∘F inclusion^opF ≅N
      (TmRenamingPsh U : Fct (W^op) SetCat@{b e _ e})
  := term_renaming_restriction_iso U.

Example renaming_above_stored_singleton_inverse (Ξ : Ctx B) (v : Tm Ξ U)
  : InvN (renaming_above_singleton_iso).1 (renaming_above_singleton_iso).2 Ξ v U 𝟘 = v := eq_refl.
Example renaming_above_stored_restriction_inverse (Ξ : Ctx B) (v : Tm Ξ U)
  : InvN (renaming_above_restriction_iso).1 (renaming_above_restriction_iso).2 Ξ v = v := eq_refl.

Context (Γ Δ Θ : Ctx B) (t u : Tm Γ U) (σ τ : Sub Δ Γ).
Context (ξ ξ' : Sub Δ (∅ ▻ U)).
Example renaming_above_substitution_native
  : fmap (P U) σ t = t[σ] := eq_refl.
Example renaming_above_read_native
  : SingletonTermN U Γ (TermSingletonN U Γ t) = t := eq_refl.
Example renaming_above_assignment_native
  : TermSingletonN U Δ (SingletonTermN U Δ ξ) U 𝟘 = ξ U 𝟘 := eq_refl.
Example renaming_above_restrict_native
  : renaming_above_restriction Γ t = t := eq_refl.
Example renaming_above_read_rewrite (H : @HomEq C _ _ ξ ξ')
  : readU Δ ξ ≈S readU Δ ξ'.
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_write_rewrite (H : @carrier_equiv (P U Γ) t u)
  : @HomEq C _ _ (writeU Γ t) (writeU Γ u).
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_action_rewrite (H : @HomEq C _ _ σ τ)
  : fmap (P U) σ t ≈S fmap (P U) τ t.
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_beta_not_raw
  : TmEq@{b e _} ((ƛ (# 𝟘)) · t) t.
Proof. apply tm_eq_function_β. Qed.
Fail Definition renaming_above_no_beta_conversion
  : ((ƛ (# 𝟘)) · t) = t := eq_refl.

(** Consume Yoneda on raw terms, then the accepted original transpose. *)
Context (α : @ℎ1F (C^op) (Γ ▻ A) ⇒ P U).
Definition renaming_above_assignments
  : SubstitutionSyntaxN@{b e l _ _ _ _} (Γ ▻ A) U
  := TermSingletonN U ∘Nv α.
Example renaming_above_yoneda_reconstruct (ζ : Sub Δ (Γ ▻ A))
  : TmEq@{b e _} ((α (Γ ▻ A) sub_id)[ζ]) (α Δ ζ).
Proof. exact (yoneda_func_inv_func α Δ ζ). Qed.
Example renaming_above_recovery_native
  : substitution_syntax_term renaming_above_assignments U 𝟘 = α (Γ ▻ A) sub_id := eq_refl.
Example renaming_above_lambda_native
  : substitution_syntax_transpose renaming_above_assignments (ty_arr A U) 𝟘 =
      ƛ (α (Γ ▻ A) sub_id) := eq_refl.
Check (substitution_syntax_transpose_β renaming_above_assignments).
Check (substitution_syntax_transpose_component renaming_above_assignments
  (@sub_id B (Γ ▻ A))).
Check (substitution_syntax_transpose_unique renaming_above_assignments).

(** An actual application is unchanged by the two singleton views. *)
Definition renaming_above_application
  : @ℎ1F (C^op) ((∅ ▻ (ty_arr A U)) ▻ A) ⇒ P U
  := SingletonTermN U ∘Nv SubstitutionSyntaxOfTerm (singleton_eval A U).
Definition renaming_above_application_assignments
  : SubstitutionSyntaxN@{b e l _ _ _ _} ((∅ ▻ (ty_arr A U)) ▻ A) U
  := TermSingletonN U ∘Nv renaming_above_application.
Example renaming_above_application_native
  : substitution_syntax_transpose renaming_above_application_assignments (ty_arr A U) 𝟘 =
      ƛ ((# (↑v 𝟘)) · (# 𝟘)) := eq_refl.
End renaming_above.


(** ** Independent respectful-map packaging bound *)

Section packaging_below.
Universes b e l k.
Constraint b < e, e < k, k < l.
Context {B : Type@{b}} (Γ Δ : Ctx B) (A : Ty B) (σ : Sub Δ Γ) (t : Tm Γ A).
Let P : Fct ((CtxCat@{b e l} B)^op) SetCat@{b e _ k} := TmSubstitutionPsh A.
Example packaging_below_native : fmap P σ t = t[σ] := eq_refl.
End packaging_below.

(** ** Independent respectful-map packaging bound *)

Section packaging_above.
Universes b e l k.
Constraint b < e, e < l, l < k.
Context {B : Type@{b}} (Γ Δ : Ctx B) (A : Ty B) (σ : Sub Δ Γ) (t : Tm Γ A).
Let P : Fct ((CtxCat@{b e l} B)^op) SetCat@{b e _ k} := TmSubstitutionPsh A.
Example packaging_above_native : fmap P σ t = t[σ] := eq_refl.
End packaging_above.
