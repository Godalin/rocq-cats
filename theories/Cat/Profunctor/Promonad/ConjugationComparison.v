From Cats Require Export
  Cat.Profunctor.Promonad.ConjugationCoherence
  Cat.Profunctor.Promonad.ConjugationRespect
  Cat.Profunctor.Promonad.ConjugationFixed.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Comparing Two Operational Conjugations

    Cancel a given boundary using its selected inverse, then reduce equality
    of two boundary conjugations to fixedness under their ordered relative
    boundary. No structure of a global action is assumed. *)

(** * 比较两个运算共轭

    使用给定边界的选定逆消去边界，再将两个边界共轭相等化为有序相对边界下的
    不动性。不假设全局作用结构。 *)

Section Cancellation.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a b : P ⇒ Q).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hbm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HP] y) ≈S b (X,Y) x ⋙ᵖ[HQ] b (Y,Z) y).
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let aE := PromonadConjugateN P Q HP HQ a Hau Ham E.
Let bE := PromonadConjugateN P Q HP HQ b Hbu Hbm E.
Let HuE := promonad_conjugate_pure P Q HP HQ a Hau Ham E.
Let HmE := promonad_conjugate_seq P Q HP HQ a Hau Ham E.
Let HuB := promonad_conjugate_pure P Q HP HQ b Hbu Hbm E.
Let HmB := promonad_conjugate_seq P Q HP HQ b Hbu Hbm E.
Let I := PromonadBoundaryInv Q HQ E.

(** Conjugation reflects as well as preserves specified operational equality. *)

(** 共轭既反射也保持指定运算相等。 *)

Lemma promonad_conjugate_cancel_iff : (aE ≈N bE) ↔ (a ≈N b).
Proof.
  split.
  - intro H. intros XY x.
    transitivity (PromonadConjugateN P Q HP HQ aE HuE HmE I XY x).
    + symmetry. exact (promonad_conjugate_undo P Q HP HQ a Hau Ham E XY x).
    + transitivity (PromonadConjugateN P Q HP HQ bE HuB HmB I XY x).
      * exact (promonad_conjugate_respect P Q HP HQ aE bE HuE HmE HuB HmB
          I I H (reflexivity I.1) XY x).
      * exact (promonad_conjugate_undo P Q HP HQ b Hbu Hbm E XY x).
  - intro H. exact (promonad_conjugate_respect P Q HP HQ a b Hau Ham Hbu Hbm
      E E H (reflexivity E.1)).
Qed.
End Cancellation.

(** ** Ordered Relative Boundary

    Compare two boundaries for the same operational map. The relative
    boundary is E after the selected inverse of D, not the reversed product. *)

(** ** 有序相对边界

    对同一运算映射比较两个边界。相对边界为 E 在 D 的选定逆之后，而非反向乘积。 *)

Section Relative.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (E D : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let CQ := PromonadCompCat Q HQ.
Let aE := PromonadConjugateN P Q HP HQ a Hu Hm E.
Let aD := PromonadConjugateN P Q HP HQ a Hu Hm D.
Let HuE := promonad_conjugate_pure P Q HP HQ a Hu Hm E.
Let HmE := promonad_conjugate_seq P Q HP HQ a Hu Hm E.
Let HuD := promonad_conjugate_pure P Q HP HQ a Hu Hm D.
Let HmD := promonad_conjugate_seq P Q HP HQ a Hu Hm D.
Let I := PromonadBoundaryInv Q HQ D.
Let relative := PromonadBoundaryComp Q HQ E I.
Let aR := PromonadConjugateN P Q HP HQ a Hu Hm relative.

(** Equality of conjugations is exactly fixedness for the relative boundary. *)

(** 共轭相等恰为相对边界下的不动性。 *)

Lemma promonad_relative_conjugate_fixed_iff : (aE ≈N aD) ↔ (aR ≈N a).
Proof.
  split.
  - intro H. intros XY x.
    transitivity (PromonadConjugateN P Q HP HQ aE HuE HmE I XY x).
    + symmetry. exact (promonad_conjugate_comp P Q HP HQ a Hu Hm E I XY x).
    + transitivity (PromonadConjugateN P Q HP HQ aD HuD HmD I XY x).
      * exact (promonad_conjugate_respect P Q HP HQ aE aD HuE HmE HuD HmD
          I I H (reflexivity I.1) XY x).
      * exact (promonad_conjugate_undo P Q HP HQ a Hu Hm D XY x).
  - intro H. apply (fst (promonad_conjugate_cancel_iff P Q HP HQ aE aD HuE HmE HuD HmD I)).
    intros XY x. transitivity (aR XY x).
    + exact (promonad_conjugate_comp P Q HP HQ a Hu Hm E I XY x).
    + transitivity (a XY x).
      * exact (H XY x).
      * symmetry. exact (promonad_conjugate_undo P Q HP HQ a Hu Hm D XY x).
Qed.

(** The relative boundary must commute with every effect in the image. *)

(** 相对边界须与像中的每个效应交换。 *)

Lemma promonad_relative_conjugate_commute_iff
  : (aE ≈N aD) ↔ (∀ (X Y : C) (x : P (X,Y)), @HomEq CQ X Y
      (@comp CQ X Y Y (relative.1 Y) (a (X,Y) x))
      (@comp CQ X X Y (a (X,Y) x) (relative.1 X))).
Proof.
  split.
  - intro H. exact (fst (promonad_conjugate_fixed_iff P Q HP HQ a Hu Hm relative)
      (fst promonad_relative_conjugate_fixed_iff H)).
  - intro H. apply (snd promonad_relative_conjugate_fixed_iff).
    exact (snd (promonad_conjugate_fixed_iff P Q HP HQ a Hu Hm relative) H).
Qed.
End Relative.
