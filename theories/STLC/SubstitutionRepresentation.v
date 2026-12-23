From Cats Require Export STLC.Exponential.
From Cats Require Import
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Core
  Cat.Natural
  Cat.Functor.Core.
From Cats.Set.Category Require Import Hom.
From Cats Require Import Cat.Yoneda.

(** * Syntax Natural under All Substitutions *)

(** * 对全部代换自然的语法 *)

(** ** Recovering an actual open term

    Work only in [CtxCat]. Its opposite covariant representable is the
    native substitution presheaf, compared with contravariant Hom by
    [hom_op_nat_iso]. Yoneda recovers an actual assignment at the universal
    context, not a quotient representative. No semantic or realization
    presheaf on this base is asserted here. *)

(** ** 恢复实际开放项

    仅在 [CtxCat] 中工作。反范畴的协变可表函子是原生代换预层，
    通过 [hom_op_nat_iso] 与反变 Hom 比较。Yoneda 在通用上下文处
    恢复实际赋值，而非商代表；这里不声称语义或实现关系在此基上构成预层。 *)

Section SubstitutionRepresentation.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Local Instance syntax_products : HasProduct C := CtxCat_HasProduct B.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** A syntax operation accepts every substitution into its parameter context.
    Naturality therefore includes non-variable assignments. *)

(** 语法运算接受所有到参数上下文的代换；自然性因而包括非变量赋值。 *)

Definition SubstitutionSyntaxN (Γ : Ctx B) (U : Ty B)
  := @ℎ1F (C^op) Γ ⇒ @ℎ2F C (∅ ▻ U).

(** Evaluate at the identity assignment, using the existing Yoneda map. *)

(** 使用已有 Yoneda 映射，在恒等赋值处求值。 *)

Definition substitution_syntax_term {Γ : Ctx B} {U : Ty B}
    (α : SubstitutionSyntaxN Γ U) : Sub Γ (∅ ▻ U)
  := yoneda_func α.

(** Identity evaluation respects the specified natural-transformation equality. *)

(** 恒等求值保持指定的自然变换相等。 *)

Global Instance substitution_syntax_term_proper {Γ : Ctx B} {U : Ty B}
  : Proper (NatEq ==> SubTmEq@{b e _}) (@substitution_syntax_term Γ U).
Proof. intros α β H. exact (H Γ sub_id). Qed.

(** Yoneda reconstructs every component by substitution into that assignment. *)

(** Yoneda 通过对该赋值作代换重构每个分量。 *)

Lemma substitution_syntax_reconstruct {Γ Δ : Ctx B} {U : Ty B}
    (α : SubstitutionSyntaxN Γ U) (σ : Sub Δ Γ)
  : SubTmEq@{b e _}
      (substitution_syntax_term α ∘Sub σ) (α Δ σ).
Proof. exact (yoneda_func_inv_func α Δ σ). Qed.

(** Reading the singleton component exposes the actual recovered open term. *)

(** 读取单变量分量，得到恢复出的实际开放项。 *)

Lemma substitution_syntax_component {Γ Δ : Ctx B} {U : Ty B}
    (α : SubstitutionSyntaxN Γ U) (σ : Sub Δ Γ)
  : TmEq@{b e _}
      ((substitution_syntax_term α U 𝟘)[σ]) (α Δ σ U 𝟘).
Proof. exact (substitution_syntax_reconstruct α σ U 𝟘). Qed.

(** Reconstruct the whole natural map from an actual assignment. *)

(** 从实际赋值重构整个自然映射。 *)

Definition SubstitutionSyntaxOfTerm {Γ : Ctx B} {U : Ty B}
    (t : Sub Γ (∅ ▻ U)) : SubstitutionSyntaxN Γ U
  := @yoneda_func_inv (C^op) (@ℎ2F C (∅ ▻ U)) Γ t.

(** Generation respects assignment equality by substitution congruence. *)

(** 生成过程由代换同余保持赋值相等。 *)

Global Instance substitution_syntax_of_term_proper {Γ : Ctx B} {U : Ty B}
  : Proper (SubTmEq@{b e _} ==> NatEq) (@SubstitutionSyntaxOfTerm Γ U).
Proof.
  intros t u H Δ σ.
  change (SubTmEq@{b e _} (t ∘Sub σ) (u ∘Sub σ)).
  apply sub_comp_tm_proper; [exact H | reflexivity].
Qed.

(** Both directions of the existing Yoneda correspondence retain specified
    equality, without comparing naturality records. *)

(** 已有 Yoneda 对应的双向保持指定相等，不比较自然性记录。 *)

Lemma substitution_syntax_η {Γ : Ctx B} {U : Ty B}
    (α : SubstitutionSyntaxN Γ U)
  : SubstitutionSyntaxOfTerm (substitution_syntax_term α) ≈N α.
Proof. apply yoneda_func_inv_func. Qed.

(** Identity evaluation of a term-generated map recovers its assignment. *)

(** 对项生成的映射作恒等求值，恢复其赋值。 *)

Lemma substitution_syntax_β {Γ : Ctx B} {U : Ty B}
    (t : Sub Γ (∅ ▻ U))
  : SubTmEq@{b e _} (substitution_syntax_term (SubstitutionSyntaxOfTerm t)) t.
Proof. exact (@yoneda_func_func_inv (C^op) (@ℎ2F C (∅ ▻ U)) Γ t). Qed.

(** Restriction uses the actual renaming inclusion; its Hom witness level
    remains independent of the syntax equality level. *)

(** 限制使用实际重命名包含，且其 Hom 见证层级独立于语法相等层级。 *)

Lemma substitution_syntax_rename@{r +} {Γ Δ Θ : Ctx B} {U : Ty B}
    (α : SubstitutionSyntaxN Γ U) (σ : Sub Θ Γ) (ρ : Ren Δ Θ)
  : SubTmEq@{b e _}
      (α Δ (σ ∘Sub fmap (RenamingToContextF@{b r e l _ _ _ _ _ _} B) ρ))
      ((α Θ σ) ∘Sub RenSub ρ).
Proof. exact (nat_naturality α (fmap (RenamingToContextF@{b r e l _ _ _ _ _ _} B) ρ) σ). Qed.

(** Abstract the recovered assignment with the original syntactic transpose.
    This operation is transparent and keeps its actual lambda term. *)

(** 用原语法转置抽象恢复的赋值；运算透明，并保留其实际 λ 项。 *)

Definition substitution_syntax_transpose {Γ : Ctx B} {A U : Ty B}
    (α : SubstitutionSyntaxN (Γ ▻ A) U) : Sub Γ (∅ ▻ (ty_arr A U))
  := singleton_curry (substitution_syntax_term α).

(** Transposition respects natural equality by the existing term congruence;
    this evidence is derived, not required of callers. *)

(** 转置由已有项同余保持自然相等；此证据为导出结论，而非调用者的新前提。 *)

Global Instance substitution_syntax_transpose_proper {Γ : Ctx B} {A U : Ty B}
  : Proper (NatEq ==> SubTmEq@{b e _}) (@substitution_syntax_transpose Γ A U).
Proof.
  intros α β H V [x | x]; [destruct x | destruct x]. cbn.
  apply tm_eq_lam. exact (H (Γ ▻ A) sub_id U var_zero).
Qed.

(** The existing singleton exponential supplies beta, with no new UP proof. *)

(** 已有单变量指数给出 β，无须重证泛性质。 *)

Lemma substitution_syntax_transpose_β {Γ : Ctx B} {A U : Ty B}
    (α : SubstitutionSyntaxN (Γ ▻ A) U)
  : @HomEq C _ _
      (singleton_eval A U ∘Sub
        @cross C syntax_products Γ (∅ ▻ A) (∅ ▻ (ty_arr A U)) (∅ ▻ A)
          (substitution_syntax_transpose α) sub_id)
      (substitution_syntax_term α).
Proof. exact (this (singleton_exp A U Γ (substitution_syntax_term α)).2). Qed.

(** Beta reconstructs every component, including assignments by arbitrary
    terms rather than just variables. *)

(** β 重构每个分量，包括任意项的赋值，而不只是变量赋值。 *)

Lemma substitution_syntax_transpose_component {Γ Δ : Ctx B} {A U : Ty B}
    (α : SubstitutionSyntaxN (Γ ▻ A) U) (σ : Sub Δ (Γ ▻ A))
  : SubTmEq@{b e _}
      ((singleton_eval A U ∘Sub
        @cross C syntax_products Γ (∅ ▻ A) (∅ ▻ (ty_arr A U)) (∅ ▻ A)
          (substitution_syntax_transpose α) sub_id) ∘Sub σ)
      (α Δ σ).
Proof.
  transitivity (substitution_syntax_term α ∘Sub σ).
  - apply sub_comp_tm_proper; [apply substitution_syntax_transpose_β | reflexivity].
  - apply substitution_syntax_reconstruct.
Qed.

(** Uniqueness is the original eta law, expressed in specified assignment
    equality rather than equality of functions or naturality witnesses. *)

(** 唯一性就是原 η 律，以指定赋值相等表述，不要求函数或自然性见证相等。 *)

Lemma substitution_syntax_transpose_unique {Γ : Ctx B} {A U : Ty B}
    (α : SubstitutionSyntaxN (Γ ▻ A) U) (k : Sub Γ (∅ ▻ (ty_arr A U)))
    (H : @HomEq C _ _ (singleton_eval A U ∘Sub
        @cross C syntax_products Γ (∅ ▻ A) (∅ ▻ (ty_arr A U)) (∅ ▻ A) k sub_id)
      (substitution_syntax_term α))
  : SubTmEq@{b e _} k (substitution_syntax_transpose α).
Proof. exact (that (singleton_exp A U Γ (substitution_syntax_term α)).2 k H). Qed.

End SubstitutionRepresentation.
