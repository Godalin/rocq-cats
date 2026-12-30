From Cats Require Export
  CHL.Relative.Correctness.
From Cats Require Import
  CHL.Simple.Lambek
  STLC.Free
  STLC.CCC
  STLC.TypeCategory
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.Presheaf.Core
  Cat.Presheaf.Exponential
  Cat.Presheaf.CartesianClosed.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_ctx_scope.

(** * The Sound Branch

    Interpret each atom by the representable of its singleton
    in the quotient category. Freeness gives a comparison at
    types. Packing contexts and using the counit extends it
    to every context. *)

(** * 可靠性分支

    将每个原子解释成商范畴内单变量上下文的可表预层。
    自由性给出类型处的比较。通过打包上下文和余单位，
    将其延伸到任意上下文。 *)

Section Sound.
Universes b.
Context (B : Type@{b}).
Let C := CtxCat_CCC B : CCC@{b b b b b}.
Let T := TyCat_CCC B : CCC@{b b b b b}.
Let P := Psh_CCC@{b b b b b _ _ _ _ _} C.
Let H : T ≅[CCCCat] C := HowardLambekIso B.
Let Y : CCCFct C P := EmbeddingCCCF C.
Let I (x : B) : P := Y (∅ ▻ ty_base x).

Definition free_yoneda_types
  : TypeInterpretF I ≅N Y ∘F H.1
  := (@type_interpretation_universal B P
    (CompCCCF Y H.1) (CCCFctToIsCCCF (CompCCCF Y H.1))
    I (λ _, iso_refl)).1.

Definition free_yoneda_contexts
  : TypeInterpretF I ∘F H.2.1 ≅N @Embedding C.
Proof.
  transitivity ((Y ∘F H.1) ∘F H.2.1).
  - apply CompF_proper; [apply free_yoneda_types | reflexivity].
  - etransitivity; [apply CompF_assoc |].
    transitivity (Y ∘F IdF).
    + apply CompF_proper; [reflexivity | exact (snd H.2.2)].
    + apply CompF_id_r.
Defined.

End Sound.

(** ** Agreement Before Quotation

    Naturality recovers the input up to conversion on
    quotient worlds. Transport the fundamental lemma to
    this output before extracting any long representative. *)

(** ** 引用前的相容性

    自然性在商世界上按可转换性恢复输入。先将基本引理
    搬运到该输出，再提取长正规代表。 *)

Section Compatibility.
Universes b.
Context {B : Type@{b}}.

Definition free_readback {Γ Δ : Ctx B} (σ : Sub Γ Δ)
  : Sub Γ Δ
  := yoneda_readback (free_yoneda_contexts B)
      (X := Γ) (U := Δ) σ.

Lemma free_readback_sound {Γ Δ : Ctx B} (σ : Sub Γ Δ)
  : SubTmEq@{b b _} (free_readback σ) σ.
Proof.
  exact (yoneda_readback_sound (free_yoneda_contexts B)
    (X := Γ) (U := Δ) σ).
Qed.

Lemma free_relative_glued {Γ Δ : Ctx B} (σ : Sub Γ Δ) A x
  : Glued A Γ (free_readback σ A x) (raw_eval (σ A x)).
Proof.
  exact (glued_eq A Γ _ _ _
    (tm_eq_sym (free_readback_sound σ A x))
    (glued_term (σ A x))).
Qed.

Theorem free_relative_agreement {Γ Δ : Ctx B} (σ : Sub Γ Δ)
  : SubTmEq@{b b _} (free_readback σ) (relative_nf_sub σ).
Proof.
  intros A x. rewrite relative_nf_component.
  destruct (fst (glued_comparison A) Γ _ _
    (free_relative_glued σ A x)) as [n [p h]].
  unfold relative_nf. rewrite p. exact h.
Qed.

End Compatibility.
