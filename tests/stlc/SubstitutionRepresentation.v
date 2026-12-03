From Cats Require Import
  STLC.SubstitutionRepresentation
  STLC.SubstitutionProbe
  STLC.Set
  Cat.Core
  Cat.Product.Core
  Cat.Natural
  Instance.Set.Hom.

(** * Full-Substitution Syntax Consumers *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** Equality witnesses above the renaming witnesses *)

Section equality_above.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A U : Ty B).
Let Γ := ∅ ▻ (ty_arr A U).
Let C := CtxCat@{b e l} B.
Local Instance products : HasProduct C := CtxCat_HasProduct B.

Definition application_substitution_map
  : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} (Γ ▻ A) U
  := SubstitutionSyntaxOfTerm (singleton_eval A U).

Example application_term_native
  : substitution_syntax_term application_substitution_map U 𝟘 =
      ((# (↑v 𝟘)) · (# 𝟘)).
Proof. reflexivity. Qed.

Example application_transpose_native
  : substitution_syntax_transpose application_substitution_map (ty_arr A U) 𝟘 =
      (ƛ ((# (↑v 𝟘)) · (# 𝟘))).
Proof. reflexivity. Qed.

Example application_any_assignment {Δ : Ctx B} (σ : Sub Δ (Γ ▻ A))
  : TmEq@{b e _}
      (application_substitution_map Δ σ U 𝟘)
      ((σ (ty_arr A U) (↑v 𝟘)) · (σ A 𝟘)).
Proof. reflexivity. Qed.

Example application_restricts_actual_inclusion {Δ Θ : Ctx B}
    (σ : Sub Θ (Γ ▻ A)) (ρ : Ren Δ Θ)
  : SubTmEq@{b e _}
      (application_substitution_map Δ (σ ∘Sub RenSub ρ))
      ((application_substitution_map Θ σ) ∘Sub RenSub ρ).
Proof. exact (substitution_syntax_rename@{b e l r _ _ _ _ _ _ _ _ _ _ _}
  application_substitution_map σ ρ). Qed.

Example application_η
  : SubTmEq@{b e _} (@sub_id B Γ)
      (substitution_syntax_transpose application_substitution_map).
Proof.
  apply substitution_syntax_transpose_unique.
  change (@HomEq C (Γ ▻ A) (∅ ▻ U)
    ((singleton_eval A U : @Hom C _ _) ∘ (@id C Γ × @id C (∅ ▻ A)))
    (substitution_syntax_term application_substitution_map)).
  transitivity (singleton_eval A U).
  - rewrite cross_id. exact (@comp_id_r C _ _ (singleton_eval A U)).
  - symmetry. apply substitution_syntax_β.
Qed.

Example transpose_actual_rewrite
    (α β : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} (Γ ▻ A) U)
    (H : α ≈N β)
  : SubTmEq@{b e _} (substitution_syntax_transpose α)
      (substitution_syntax_transpose β).
Proof. rewrite H. reflexivity. Qed.

Example generation_actual_rewrite (t u : Sub (Γ ▻ A) (∅ ▻ U))
    (H : SubTmEq@{b e _} t u)
  : SubTmEq@{b e _}
      (substitution_syntax_term
        (SubstitutionSyntaxOfTerm t : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} (Γ ▻ A) U))
      (substitution_syntax_term
        (SubstitutionSyntaxOfTerm u : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} (Γ ▻ A) U)).
Proof.
  assert (K :
    (SubstitutionSyntaxOfTerm t : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} (Γ ▻ A) U) ≈N
    (SubstitutionSyntaxOfTerm u : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} (Γ ▻ A) U)).
  { apply substitution_syntax_of_term_proper. exact H. }
  rewrite K. reflexivity.
Qed.

Context (label : B).
Context (probe_map : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _}
  (ProbeCtx label) (ty_base label)).
Check (probe_assignment_no_substitution_map label probe_map).

Let T := ty_base label.
Let f : Tm (ProbeCtx label) (ty_arr T T) := # (↑v 𝟘).
Let x : Tm (ProbeCtx label) T := # 𝟘.

Example probe_identity_native
  : probe_assignment label sub_id = tm_app f x := eq_refl.
Example probe_blocked_native
  : probe_assignment label (ProbeSub label) = tm_app f x := eq_refl.
Example probe_substituted_native
  : (probe_assignment label sub_id)[ProbeSub label] =
      tm_app f (tm_app f x) := eq_refl.
Fail Definition probe_not_native_natural
  : (probe_assignment label sub_id)[ProbeSub label] =
      probe_assignment label (ProbeSub label) := eq_refl.


End equality_above.

(** ** Renaming witnesses above the syntax equality witnesses *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Γ Δ Θ : Ctx B) (A U : Ty B).
Context (α : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _} (Γ ▻ A) U).
Context (σ : Sub Θ (Γ ▻ A)) (ρ : Ren Δ Θ).

Check (substitution_syntax_transpose_β α).
Check (substitution_syntax_transpose_component α σ).
Check (substitution_syntax_transpose_unique α).
Check (substitution_syntax_rename@{b e l r _ _ _ _ _ _ _ _ _ _ _} α σ ρ).
Context (label : B).
Context (probe_map : SubstitutionSyntaxN@{b e l _ _ _ _ _ _ _}
  (ProbeCtx label) (ty_base label)).
Check (probe_assignment_no_substitution_map label probe_map).

Let T := ty_base label.
Let f : Tm (ProbeCtx label) (ty_arr T T) := # (↑v 𝟘).
Let x : Tm (ProbeCtx label) T := # 𝟘.

Example high_renaming_probe_identity_native
  : probe_assignment label sub_id = tm_app f x := eq_refl.
Example high_renaming_probe_blocked_native
  : probe_assignment label (ProbeSub label) = tm_app f x := eq_refl.
Example high_renaming_probe_substituted_native
  : (probe_assignment label sub_id)[ProbeSub label] =
      tm_app f (tm_app f x) := eq_refl.
Fail Definition high_renaming_probe_not_native_natural
  : (probe_assignment label sub_id)[ProbeSub label] =
      probe_assignment label (ProbeSub label) := eq_refl.

End renaming_above.
