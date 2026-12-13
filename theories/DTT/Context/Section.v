From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Section.
From Cats Require Import
  DTT.CwF
  DTT.Context.Extension.
From Cats Require Import DTT.Context.Pullback.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat.

(** * Terms as Sections of Context Projections *)

(** * 项作为上下文投影的截面 *)

Section ContextSections.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** Pair a term with identity to obtain a section of the context projection. *)

(** 将项与恒等配对，得到上下文投影的截面。 *)

Program Definition term_to_section_resp {Γ : @Ob C} (A : Ty T Γ)
  : Tm T Γ A →r Sec(context_proj T A)
  := MakeFunS_resp
    {|resp_func t := (⟨id; symmetry (ty_sub_id T A) ▸[T] t⟩[T, A];
       context_pair_β1 T A id (symmetry (ty_sub_id T A) ▸[T] t))
    |}.
Next Obligation.
  intros t u H. apply context_pair_proper. apply func_proper. exact H.
Defined.

(** Evaluate the generic variable on a section to recover a term. *)

(** 沿截面求值泛变量，恢复项。 *)

Program Definition section_to_term_resp {Γ : @Ob C} (A : Ty T Γ)
  : Sec(context_proj T A) →r Tm T Γ A
  := MakeFunS_resp
    {|resp_func s := transitivity (ty_sub_comm T A (context_proj T A) s.1 s.2)
       (ty_sub_id T A) ▸[T] (context_var T A)[s.1]Tm[T]
    |}.
Next Obligation.
  intros s t H.
  transitivity (transitivity (ty_sub_comm T A (context_proj T A) t.1 t.2)
    (ty_sub_id T A) ▸[T]
      (ty_sub_equiv T H A[context_proj T A]Ty[T] ▸[T]
        (context_var T A)[s.1]Tm[T])).
  - apply tm_conv_comp.
  - apply func_proper. apply tm_sub_equiv.
Defined.

End ContextSections.

Notation "t '^Sec[' T ',' A ']'" := (term_to_section_resp T A t)
  (at level 1, format "t ^Sec[ T ,  A ]")
  : cat_scope.
Notation "s '^Tm[' T ',' A ']'" := (section_to_term_resp T A s)
  (at level 1, format "s ^Tm[ T ,  A ]")
  : cat_scope.

(** ** Terms as Sections of Context Extensions

    Fix [T] with chosen context extensions. Prove that terms correspond to
    sections of the display projection, and relate this correspondence to
    pairing and substitution. *)

(** ** 项作为上下文扩张的截面

    固定带选定上下文扩张的 [T]，证明项对应显示投影的截面，并给出这一对应与配对、替换的关系。 *)

Section ContextSectionLaws.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** Extracting a term from its induced section recovers the term. *)

(** 从诱导截面提取项，恢复原项。 *)

Theorem term_section_β {Γ : @Ob C} (A : Ty T Γ) (t : Tm T Γ A)
  : (t^Sec[T, A])^Tm[T, A] ≈S t.
Proof.
  cbn.
  transitivity (ty_sub_id T A ▸[T]
    (ty_sub_comm T A (context_proj T A)
      ⟨id; symmetry (ty_sub_id T A) ▸[T] t⟩[T, A]
      (context_pair_β1 T A id (symmetry (ty_sub_id T A) ▸[T] t))
      ▸[T] (context_var T A)[⟨id; symmetry (ty_sub_id T A) ▸[T] t⟩[T, A]]Tm[T])).
  - apply tm_conv_comp.
  - transitivity (ty_sub_id T A ▸[T] (symmetry (ty_sub_id T A) ▸[T] t)).
    + apply func_proper. apply context_pair_β2.
    + transitivity (reflexivity A ▸[T] t).
      * symmetry. apply tm_conv_comp.
      * apply tm_conv_id.
Defined.

(** The section induced by the extracted term equals the original section. *)

(** 由提取项诱导的截面等于原截面。 *)

Theorem term_section_η {Γ : @Ob C} (A : Ty T Γ) (s : Sec(context_proj T A))
  : (s^Tm[T, A])^Sec[T, A] ≈S s.
Proof.
  change (⟨id; symmetry (ty_sub_id T A) ▸[T]
      (transitivity (ty_sub_comm T A (context_proj T A) s.1 s.2)
        (ty_sub_id T A) ▸[T] (context_var T A)[s.1]Tm[T])⟩[T, A] ≈ s.1).
  transitivity ⟨id; ty_sub_comm T A (context_proj T A) s.1 s.2
    ▸[T] (context_var T A)[s.1]Tm[T]⟩[T, A].
  - apply context_pair_proper. symmetry. apply tm_conv_comp.
  - symmetry. apply context_pair_η_base.
Defined.

(** Terms are isomorphic as a setoid to sections of their context projection. *)

(** 项广集同构于对应上下文投影的截面广集。 *)

Definition context_term_section_iso {Γ : @Ob C} (A : Ty T Γ)
  : Tm T Γ A ≅[SetCat] Sec(context_proj T A).
Proof.
  exists (term_to_section_resp T A), (section_to_term_resp T A). split.
  - intros t. apply term_section_β.
  - intros s. apply term_section_η.
Defined.

(** Pairing is the substituted section. *)

(** 配对就是替换后的截面。 *)

Theorem term_section_pair {Γ Δ : @Ob C} (A : Ty T Γ) (t : Tm T Γ A)
    (σ : Hom Δ Γ)
  : (t^Sec[T, A]).1 ∘ σ ≈ ⟨σ; t[σ]Tm[T]⟩[T, A].
Proof.
  transitivity ⟨id ∘ σ; ty_sub_comp T id σ A
    ▸[T] (symmetry (ty_sub_id T A) ▸[T] t)[σ]Tm[T]⟩[T, A].
  - apply context_pair_comp.
  - apply (context_pair_equiv T A (comp_id_l σ)).
    transitivity (ty_sub_equiv T (comp_id_l σ) A ▸[T]
      (ty_sub_comp T id σ A ▸[T]
        ((symmetry (ty_sub_id T A))[σ]Eq[T] ▸[T] t[σ]Tm[T]))).
    + apply func_proper. apply func_proper. apply tm_sub_conv.
    + transitivity (transitivity (symmetry (ty_sub_id T A))[σ]Eq[T]
        (transitivity (ty_sub_comp T id σ A) (ty_sub_equiv T (comp_id_l σ) A))
        ▸[T] t[σ]Tm[T]).
      * transitivity (ty_sub_equiv T (comp_id_l σ) A ▸[T]
          (transitivity (symmetry (ty_sub_id T A))[σ]Eq[T]
            (ty_sub_comp T id σ A) ▸[T] t[σ]Tm[T])).
        -- apply func_proper. symmetry. apply tm_conv_comp.
        -- symmetry. apply tm_conv_comp.
      * apply tm_conv_id.
Qed.

(** Substitution of terms agrees with pullback of their sections. *)

(** 项的替换与对应截面的拉回一致。 *)

Theorem term_section_sub {Γ Δ : @Ob C} (A : Ty T Γ) (t : Tm T Γ A)
    (σ : Hom Δ Γ)
  : σ^+[T, A] ∘ (t[σ]Tm[T]^Sec[T, A[σ]Ty[T]]).1 ≈ (t^Sec[T, A]).1 ∘ σ.
Proof.
  transitivity ⟨σ ∘ id; ty_sub_comp T σ id A
    ▸[T] (symmetry (ty_sub_id T A[σ]Ty[T]) ▸[T] t[σ]Tm[T])⟩[T, A].
  - apply context_lift_pair.
  - transitivity ⟨σ; t[σ]Tm[T]⟩[T, A].
    + apply (context_pair_equiv T A (comp_id_r σ)).
      transitivity (ty_sub_equiv T (comp_id_r σ) A ▸[T]
        (transitivity (symmetry (ty_sub_id T A[σ]Ty[T])) (ty_sub_comp T σ id A)
          ▸[T] t[σ]Tm[T])).
      * apply func_proper. symmetry. apply tm_conv_comp.
      * transitivity (transitivity
          (transitivity (symmetry (ty_sub_id T A[σ]Ty[T])) (ty_sub_comp T σ id A))
          (ty_sub_equiv T (comp_id_r σ) A) ▸[T] t[σ]Tm[T]).
        -- symmetry. apply tm_conv_comp.
        -- apply tm_conv_id.
    + symmetry. apply term_section_pair.
Qed.

End ContextSectionLaws.

(** ** Pairing an Arbitrary Term over a Substitution

    Fix the supplied context extensions. A term of a substituted type need
    not itself be a substituted term. Express its universal pair through
    the existing substitution lift and its section; then use the section
    inverse law for arbitrary sections. No terminal choice is needed. *)

(** ** 对替换类型中的任意项配对

    固定给定上下文扩张。替换类型中的项不必本身是替换所得的项；
    通过既有替换提升及其截面表达泛配对，再用截面互逆律处理任意截面。
    无需终上下文选择。 *)

Section ContextSectionPairing.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}.

(** Lifting a substitution and then using the term's section gives its
    universal context pair. Type conversion uses the specified coherence. *)

(** 提升替换后复合项的截面，得到对应泛上下文配对；类型转换使用指定相干性。 *)

Theorem context_lift_term_section {Γ Δ : @Ob C} (σ : Hom Δ Γ)
    (A : Ty T Γ) (t : Tm T Δ A[σ]Ty[T])
  : σ^+[T, A] ∘ (t^Sec[T, A[σ]Ty[T]]).1 ≈ ⟨σ; t⟩[T, A].
Proof.
  transitivity ⟨σ ∘ id; ty_sub_comp T σ id A ▸[T]
    (symmetry (ty_sub_id T A[σ]Ty[T]) ▸[T] t)⟩[T, A].
  - apply context_lift_pair.
  - apply (context_pair_equiv T A (comp_id_r σ)).
    transitivity (ty_sub_equiv T (comp_id_r σ) A ▸[T]
      (transitivity (symmetry (ty_sub_id T A[σ]Ty[T]))
        (ty_sub_comp T σ id A) ▸[T] t)).
    + apply func_proper. symmetry. apply tm_conv_comp.
    + transitivity (transitivity
        (transitivity (symmetry (ty_sub_id T A[σ]Ty[T]))
          (ty_sub_comp T σ id A))
        (ty_sub_equiv T (comp_id_r σ) A) ▸[T] t).
      * symmetry. apply tm_conv_comp.
      * apply tm_conv_id.
Defined.

(** Any section gives the same pairing equation after extracting its term.
    The statement compares arrows, without equating right-inverse witnesses. *)

(** 任意截面提取项后满足同一配对方程；结论比较箭头，不识别右逆见证。 *)

Theorem context_lift_section_term {Γ Δ : @Ob C} (σ : Hom Δ Γ)
    (A : Ty T Γ) (s : Sec(context_proj T A[σ]Ty[T]))
  : σ^+[T, A] ∘ s.1 ≈ ⟨σ; s^Tm[T, A[σ]Ty[T]]⟩[T, A].
Proof.
  transitivity (σ^+[T, A] ∘ ((s^Tm[T, A[σ]Ty[T]])^Sec[T, A[σ]Ty[T]]).1).
  - apply comp_l. symmetry. apply term_section_η.
  - apply context_lift_term_section.
Defined.

End ContextSectionPairing.
