From Cats Require Export
  Cat.Profunctor.Promonad.Conjugation
  Cat.Profunctor.Promonad.Morphism.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Context-Compatible Operational Conjugation

    Keep the original strengths and target compatibility. A supplied pure
    boundary needs only its forward context equation: ContextF preserves its
    selected inverse and inverse uniqueness derives the backwards equation. *)

(** * 上下文相容的运算共轭

    保留原强度及目标相容性。给定纯边界仅需正向上下文方程：ContextF 保持其选定逆，
    逆唯一性导出反向方程。 *)

Section StrongConjugation.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (SP : HasProfStrength (MC := MC) P) (SQ : HasProfStrength (MC := MC) Q).
Context (Ha : is_prof_strength_hom (SP := SP) (SQ := SQ) a).
Context (HS : IsPromonadStrength MC HQ SQ).
Let CQ := PromonadCompCat Q HQ.
Let AQ := ArrowOfPromonadOps MC Q HQ SQ HS.
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Context (HE : ∀ (Z X : C), @HomEq CQ (Z ⊗ X) (Z ⊗ X)
  (E.1 (Z ⊗ X)) ((prof_strength (S := SQ) Z) (E.1 X))).

(** Derive inverse compatibility without another field or inverse choice. *)

(** 导出逆相容性，不另添字段或逆选择。 *)

Lemma promonad_conjugate_inverse_context (Z X : C)
  : @HomEq CQ (Z ⊗ X) (Z ⊗ X)
      (E.2 (Z ⊗ X)).1 ((prof_strength (S := SQ) Z) (E.2 X).1).
Proof.
  pose (T := @ContextF C CQ MC AQ Z).
  pose (mapped := fct_is_iso T (E.1 X) (E.2 X)).
  pose (boundary := is_iso_equiv (HE Z X) (E.2 (Z ⊗ X))).
  exact (@inverse_unique CQ (Z ⊗ X) (Z ⊗ X) ((prof_strength (S := SQ) Z) (E.1 X))
    (E.2 (Z ⊗ X)).1 ((prof_strength (S := SQ) Z) (E.2 X).1)
    (fst boundary.2) (snd mapped.2)).
Qed.

(** Conjugation retains the same supplied strengths; only their specified
    preservation square changes. No source compatibility is assumed here. *)

(** 共轭保留相同给定强度，仅改变其指定保持方块；此处不预设源相容性。 *)

Lemma promonad_conjugate_strength
  : is_prof_strength_hom (SP := SP) (SQ := SQ) (PromonadConjugateN P Q HP HQ a Hu Hm E).
Proof.
  intros Z X Y x.
  change ((E.1 (Z ⊗ X) ⋙ᵖ[HQ]
    (a (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) x) ⋙ᵖ[HQ] (E.2 (Z ⊗ Y)).1)) ≈S
    (prof_strength (S := SQ) Z) (E.1 X ⋙ᵖ[HQ] (a (X,Y) x ⋙ᵖ[HQ] (E.2 Y).1))).
  rewrite ! (promonad_strength_seq HS Z).
  apply promonad_seq_proper.
  - exact (HE Z X).
  - apply promonad_seq_proper.
    + exact (Ha Z X Y x).
    + exact (promonad_conjugate_inverse_context Z Y).
Qed.

(** Package the recovered map on exactly the original strength choices. *)

(** 将恢复映射打包于完全相同的原强度选择上。 *)

Definition StrongPromonadConjugateMap
  : StrongProfHomS (MC := MC) (MakeStrongProf P SP) (MakeStrongProf Q SQ)
  := (PromonadConjugateN P Q HP HQ a Hu Hm E; promonad_conjugate_strength).

(** ** Conditional Monoid Diagrams

    Only this final layer needs source compatibility and the selected coends.
    The ordinary and strong map share the same transported arrow operation. *)

(** ** 条件单体交换图

    仅此最终层需要源相容性及选定 coend。通常映射与强映射共享相同运输态射运算。 *)

Lemma strong_promonad_conjugate_hom
    (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
      HasProfComp C C C Q P)
    (HPs : IsPromonadStrength MC HP SP)
  : @is_monoid_hom (StrongProfCat C (MC := MC)) (StrongProfMonoidal MC HC)
      (StrongPromonadMonoidObj MC HC (MakeStrongProf P SP) HP HPs)
      (StrongPromonadMonoidObj MC HC (MakeStrongProf Q SQ) HQ HS) StrongPromonadConjugateMap.
Proof.
  apply (snd (strong_promonad_hom_iff MC HC (MakeStrongProf P SP) (MakeStrongProf Q SQ)
    HP HQ HPs HS StrongPromonadConjugateMap)).
  split.
  - exact (promonad_conjugate_pure P Q HP HQ a Hu Hm E).
  - exact (promonad_conjugate_seq P Q HP HQ a Hu Hm E).
Qed.

End StrongConjugation.
