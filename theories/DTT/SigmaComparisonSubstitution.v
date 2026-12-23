From Cats Require Import
  Cat.Core
  Cat.Isomorphism
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Extension
  DTT.Context.Pullback
  DTT.Context.Section
  DTT.Sigma
  DTT.SigmaComparison
  DTT.SigmaSubstitution.

(** * Changing Candidates under Substitution

    Fix two candidates for the same dependent pair and a base substitution.
    Their given comparison squares imply naturality of context and term
    comparisons. No stable choice of sum types is required. *)

(** * 替换下的候选变化

    固定同一依赖对的两个候选及基底替换。给定比较方形推出上下文及项比较的自然性，
    无需稳定的和类型选择。 *)

Section SigmaComparisonSubstitution.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ : C} (σ : Hom Δ Γ) {A S R : Ty T Γ}
  {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B) (HR : is_sigma_type T A R B).

(** The candidate-change map commutes with the actual display lifts.
    Both sides retain the inverses selected by the original candidates. *)

(** 候选变化映射与实际展示提升交换；两侧保留原候选选定的逆。 *)

Theorem sigma_context_sub_square
  : σ^+[T, R] ∘ (sigma_context_iso T (sigma_type_sub T σ HS) (sigma_type_sub T σ HR)).1
      ≈ (sigma_context_iso T HS HR).1 ∘ σ^+[T, S].
Proof.
  change (σ^+[T, R] ∘ ((sigma_reindex_iso T σ HR).2.1 ∘
    (sigma_reindex_iso T σ HS).1) ≈ (HR.1.2.1 ∘ HS.1.1) ∘ σ^+[T, S]).
  rewrite <- comp_assoc, sigma_reindex_inverse_square, comp_assoc,
    (snd (sigma_reindex_square T σ HS)), <- comp_assoc. reflexivity.
Qed.

(** The same comparison square holds in the reverse direction with the
    stored inverse maps, not freshly chosen inverse evidence. *)

(** 同一比较方形对所存逆映射反向成立，不重新选择逆见证。 *)

Theorem sigma_context_sub_inverse_square
  : σ^+[T, S] ∘ (sigma_context_iso T (sigma_type_sub T σ HS) (sigma_type_sub T σ HR)).2.1
      ≈ (sigma_context_iso T HS HR).2.1 ∘ σ^+[T, R].
Proof.
  symmetry. exact (iso_square_inv
    (sigma_context_iso T (sigma_type_sub T σ HS) (sigma_type_sub T σ HR))
    (sigma_context_iso T HS HR) σ^+[T, S] σ^+[T, R]
    (symmetry sigma_context_sub_square)).
Qed.

(** Comparing substituted terms agrees with substituting the comparison.
    The existing section equations and pairing injectivity avoid native
    equalities of sections or their right-inverse witnesses. *)

(** 比较替换后的项等于替换比较所得项。已有截面方程及配对单射性避免要求截面或其
    右逆见证原生相等。 *)

Theorem sigma_compare_sub (t : Tm T Γ S)
  : sigma_compare_resp T (sigma_type_sub T σ HS) (sigma_type_sub T σ HR) t[σ]Tm[T]
      ≈S (sigma_compare_resp T HS HR t)[σ]Tm[T].
Proof.
  apply (context_pair_inj T R σ).
  transitivity (σ^+[T, R] ∘ ((sigma_compare_resp T (sigma_type_sub T σ HS)
    (sigma_type_sub T σ HR) t[σ]Tm[T])^Sec[T, R[σ]Ty[T]]).1).
  - symmetry. apply context_lift_term_section.
  - rewrite sigma_context_term, <- comp_assoc, sigma_context_sub_square,
      comp_assoc, term_section_sub, <- comp_assoc, <- sigma_context_term.
    apply term_section_pair.
Qed.

End SigmaComparisonSubstitution.
