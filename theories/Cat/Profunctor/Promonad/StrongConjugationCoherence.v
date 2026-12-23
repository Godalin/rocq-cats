From Cats Require Export
  Cat.Profunctor.Promonad.ConjugationCoherence
  Cat.Profunctor.Promonad.StrongConjugation.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Strong Coherence of Compatible Boundaries

    Context compatibility is closed under the original ordered composition
    and selected inverse. Reuse ordinary conjugation coherence to compare
    strong maps, retaining their separate strength-preservation witnesses. *)

(** * 相容边界的强相干性

    上下文相容性在原有序复合及选定逆下封闭。复用通常共轭相干律比较强映射，
    保留各自强度保持性见证。 *)

Section Coherence.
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
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Context (HE : ∀ (Z X : C), @HomEq CQ (Z ⊗ X) (Z ⊗ X)
  (E.1 (Z ⊗ X)) ((prof_strength (S := SQ) Z) (E.1 X))).
Let aE := PromonadConjugateN P Q HP HQ a Hu Hm E.
Let HuE := promonad_conjugate_pure P Q HP HQ a Hu Hm E.
Let HmE := promonad_conjugate_seq P Q HP HQ a Hu Hm E.
Let HaE := promonad_conjugate_strength MC P Q HP HQ a Hu Hm SP SQ Ha HS E HE.
Let K := StrongProfCat C (MC := MC).
Let PP := MakeStrongProf P SP.
Let QQ := MakeStrongProf Q SQ.

(** The inverse boundary is compatible by the derived inverse-context law. *)

(** 逆边界由导出的逆上下文律保持相容。 *)

Lemma promonad_boundary_inv_context (Z X : C)
  : @HomEq CQ (Z ⊗ X) (Z ⊗ X)
      ((PromonadBoundaryInv Q HQ E).1 (Z ⊗ X))
      ((prof_strength (S := SQ) Z) ((PromonadBoundaryInv Q HQ E).1 X)).
Proof. exact (promonad_conjugate_inverse_context MC Q HQ SQ HS E HE Z X). Qed.

(** Undo the same boundary while retaining the original strengths. *)

(** 保留原强度，撤销同一边界。 *)

Definition StrongPromonadConjugateUndoMap : StrongProfHomS (MC := MC) PP QQ
  := StrongPromonadConjugateMap MC P Q HP HQ aE HuE HmE SP SQ HaE HS
    (PromonadBoundaryInv Q HQ E) promonad_boundary_inv_context.

(** Only natural equality is inherited; no strength-law records are compared. *)

(** 仅继承自然相等，不比较强度律记录。 *)

Lemma strong_promonad_conjugate_undo
  : @HomEq K PP QQ StrongPromonadConjugateUndoMap (a; Ha).
Proof. exact (promonad_conjugate_undo P Q HP HQ a Hu Hm E). Qed.

(** ** Ordered Composite Boundaries

    Add a second compatible boundary; no extra condition on the composite
    or its selected inverse is supplied. *)

(** ** 有序复合边界

    加入第二个相容边界；不另给复合或其选定逆的条件。 *)

Context (D : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Context (HD : ∀ (Z X : C), @HomEq CQ (Z ⊗ X) (Z ⊗ X)
  (D.1 (Z ⊗ X)) ((prof_strength (S := SQ) Z) (D.1 X))).

(** The target sequencing law derives compatibility in the given order. *)

(** 目标顺序律按给定次序导出相容性。 *)

Lemma promonad_boundary_comp_context (Z X : C)
  : @HomEq CQ (Z ⊗ X) (Z ⊗ X)
      ((PromonadBoundaryComp Q HQ E D).1 (Z ⊗ X))
      ((prof_strength (S := SQ) Z) ((PromonadBoundaryComp Q HQ E D).1 X)).
Proof.
  change (D.1 (Z ⊗ X) ⋙ᵖ[HQ] E.1 (Z ⊗ X) ≈S
    (prof_strength (S := SQ) Z) (D.1 X ⋙ᵖ[HQ] E.1 X)).
  rewrite (promonad_strength_seq HS Z).
  apply promonad_seq_proper; [exact (HD Z X)|exact (HE Z X)].
Qed.

(** Retain the successive strong map and the direct ordered strong map. *)

(** 保留连续强映射及直接有序强映射。 *)

Definition StrongPromonadConjugateTwiceMap : StrongProfHomS (MC := MC) PP QQ
  := StrongPromonadConjugateMap MC P Q HP HQ aE HuE HmE SP SQ HaE HS D HD.

(** Direct conjugation uses the derived, rather than an extra chosen, square. *)

(** 直接共轭使用导出的方块，而非另选方块。 *)

Definition StrongPromonadConjugateCombinedMap : StrongProfHomS (MC := MC) PP QQ
  := StrongPromonadConjugateMap MC P Q HP HQ a Hu Hm SP SQ Ha HS
    (PromonadBoundaryComp Q HQ E D) promonad_boundary_comp_context.

(** Ordered ordinary coherence lifts through the same subset hom equality. *)

(** 有序通常相干律经相同子集 Hom 相等提升。 *)

Lemma strong_promonad_conjugate_comp
  : @HomEq K PP QQ StrongPromonadConjugateTwiceMap StrongPromonadConjugateCombinedMap.
Proof. exact (promonad_conjugate_comp P Q HP HQ a Hu Hm E D). Qed.

End Coherence.
