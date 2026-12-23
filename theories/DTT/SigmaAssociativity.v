From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback
  DTT.Context.Conversion
  DTT.Sigma
  DTT.SigmaSubstitution
  DTT.SigmaComposition
  DTT.SigmaPresentation.

(** * Three Substitutions through Single Presentations

    Fix a sum candidate and three substitutions. Compare the two canonical
    paths through the supplied single presentations; the right path includes
    conversion along base associativity. All type witnesses remain explicit.
    No independent normalization of the three double-type boundaries is asserted. *)

(** * 通过单次呈现比较三次替换

    固定和候选及三次替换，比较通过给定单次呈现的两条规范路径；右路径包含沿基底
    结合律的转换。全部类型见证保持显式，不声称三个双重类型边界的独立正规化。 *)

Section SigmaAssociativity.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ Θ Ξ : C} (σ : Hom Δ Γ) (τ : Hom Θ Δ) (υ : Hom Ξ Θ)
  {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)} (HS : is_sigma_type T A S B).
Let source := sigma_type_sub T υ (sigma_type_sub T τ (sigma_type_sub T σ HS)).
Let middle_l := sigma_type_sub T υ (sigma_type_sub T (σ ∘ τ) HS).
Let target := sigma_type_sub T ((σ ∘ τ) ∘ υ) HS.
Let middle_r := sigma_type_sub T (τ ∘ υ) (sigma_type_sub T σ HS).
Let right := sigma_type_sub T (σ ∘ (τ ∘ υ)) HS.
Let e_l := (ty_sub_comp T σ τ S)[υ]Eq[T].
Let d_l := ty_sub_comp T (σ ∘ τ) υ S.
Let e_r := ty_sub_comp T τ υ S[σ]Ty[T].
Let d_r := ty_sub_comp T σ (τ ∘ υ) S.
Let a := ty_sub_equiv T (symmetry (comp_assoc σ τ υ)) S.

(** The left-associated result-type witness includes substitution of the
    first composition witness, not a native identification of that witness. *)

(** 左结合的结果类型见证包含对首个复合见证的替换，不原生识别该见证。 *)

Definition sigma_associativity_boundary := transitivity e_l d_l.

(** First compare the initial two substitutions under the third, then use
    the accepted comparison for their composite and the third substitution. *)

(** 先在第三次替换下比较最初两次替换，再使用其复合与第三次替换的已接收比较。 *)

Definition sigma_associativity_left
  := iso_trans (sigma_presentation_iso T source middle_l e_l)
      (sigma_composition_iso T (σ ∘ τ) υ HS).

(** Compare the last two substitutions, then the first with their composite,
    and finally retain the base-associativity conversion in the target. *)

(** 先比较最后两次替换，再比较首次替换与其复合，最后保留目标中的基底结合转换。 *)

Definition sigma_associativity_right
  := iso_trans
      (iso_trans (sigma_composition_iso T τ υ (sigma_type_sub T σ HS))
        (sigma_composition_iso T σ (τ ∘ υ) HS))
      (sigma_presentation_iso T right target a).

(** The left path is the direct transport along the full specified witness. *)

(** 左路径为沿完整指定见证的直接运输。 *)

Theorem sigma_associativity_left_normalize
  : sigma_associativity_left.1 ≈
      (sigma_presentation_iso T source target sigma_associativity_boundary).1.
Proof. exact (sigma_presentation_comp T source middle_l target e_l d_l sigma_associativity_boundary). Qed.

(** The two canonical paths agree in Hom equality. Their intermediate
    contexts, equality witnesses and inverse-law records are not equated. *)

(** 两条规范路径在 Hom 相等下相同，不识别其中间上下文、相等见证或互逆定律记录。 *)

Theorem sigma_associativity_forward
  : sigma_associativity_left.1 ≈ sigma_associativity_right.1.
Proof.
  transitivity (sigma_presentation_iso T source target sigma_associativity_boundary).1.
  - exact sigma_associativity_left_normalize.
  - symmetry.
    transitivity ((sigma_presentation_iso T right target a).1 ∘
      (sigma_presentation_iso T source right (transitivity e_r d_r)).1).
    + apply comp_l. exact (sigma_presentation_comp T source middle_r right e_r d_r (transitivity e_r d_r)).
    + exact (sigma_presentation_comp T source right target
        (transitivity e_r d_r) a sigma_associativity_boundary).
Qed.

(** The two stored reverse paths agree too, without selecting another inverse. *)

(** 两条所存反向路径同样相等，不另选逆。 *)

Theorem sigma_associativity_inverse
  : sigma_associativity_left.2.1 ≈ sigma_associativity_right.2.1.
Proof.
  apply (inverse_unique sigma_associativity_left.1).
  - exact (fst sigma_associativity_left.2.2).
  - unfold is_rinv_of. transitivity (sigma_associativity_right.1 ∘ sigma_associativity_right.2.1).
    + apply comp_r. exact sigma_associativity_forward.
    + exact (snd sigma_associativity_right.2.2).
Qed.

(** Reading the final single presentation retains the whole left witness;
    this is the inverse-presentation square needed by term consumers. *)

(** 读取最终单次呈现时保留完整左见证；这是项消费者所需的逆呈现方形。 *)

Theorem sigma_associativity_inverse_square
  : target.1.2.1 ∘ sigma_associativity_left.1
      ≈ sigma_associativity_boundary^Ext[T] ∘ source.1.2.1.
Proof.
  transitivity (target.1.2.1 ∘
    (sigma_presentation_iso T source target sigma_associativity_boundary).1).
  - apply comp_l. exact sigma_associativity_left_normalize.
  - apply sigma_presentation_inverse_square.
Qed.

(** The left comparison preserves the original base projection. *)

(** 左比较保持原基底投影。 *)

Theorem sigma_associativity_base
  : (context_proj T A[(σ ∘ τ) ∘ υ]Ty[T] ∘
      context_proj T B[((σ ∘ τ) ∘ υ)^+[T, A]]Ty[T]) ∘ sigma_associativity_left.1
      ≈ context_proj T A[σ]Ty[T][τ]Ty[T][υ]Ty[T] ∘
      context_proj T B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T][υ^+[T, A[σ]Ty[T][τ]Ty[T]]]Ty[T].
Proof.
  transitivity ((context_proj T A[(σ ∘ τ) ∘ υ]Ty[T] ∘
    context_proj T B[((σ ∘ τ) ∘ υ)^+[T, A]]Ty[T]) ∘
    (sigma_presentation_iso T source target sigma_associativity_boundary).1).
  - apply comp_l. exact sigma_associativity_left_normalize.
  - apply sigma_presentation_base.
Qed.

(** Reading a universal pair after the left path retains the full result
    conversion, including the substituted first-composition witness. *)

(** 沿左路径读取泛配对保留完整结果转换，包括替换后的首个复合见证。 *)

Theorem sigma_associativity_pair {Ω : C}
    (h : Hom Ω (Ξ ▹[T] A[σ]Ty[T][τ]Ty[T][υ]Ty[T]))
    (b : Tm T Ω B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T]
      [υ^+[T, A[σ]Ty[T][τ]Ty[T]]]Ty[T][h]Ty[T])
  : target.1.2.1 ∘ (sigma_associativity_left.1 ∘
      ⟨h; b⟩[T, B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T][υ^+[T, A[σ]Ty[T][τ]Ty[T]]]Ty[T]])
      ≈ sigma_associativity_boundary^Ext[T] ∘ sigma_pair_arrow T source h b.
Proof.
  transitivity ((target.1.2.1 ∘ sigma_associativity_left.1) ∘
    ⟨h; b⟩[T, B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T][υ^+[T, A[σ]Ty[T][τ]Ty[T]]]Ty[T]]).
  - symmetry. apply comp_assoc.
  - transitivity ((sigma_associativity_boundary^Ext[T] ∘ source.1.2.1) ∘
      ⟨h; b⟩[T, B[σ^+[T, A]]Ty[T][τ^+[T, A[σ]Ty[T]]]Ty[T][υ^+[T, A[σ]Ty[T][τ]Ty[T]]]Ty[T]]).
    + apply comp_r. exact sigma_associativity_inverse_square.
    + apply comp_assoc.
Qed.

End SigmaAssociativity.
