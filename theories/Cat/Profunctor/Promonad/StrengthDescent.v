From Cats Require Export Cat.Profunctor.Promonad.Map.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Descending Strength Compatibility along Full Computation Maps

    Keep the given strengths and operations. A full, strength-preserving
    operational map transports source compatibility to the target using its
    Type-valued preimages. Neither faithfulness nor an inverse is needed. *)

(** * 沿满计算映射下降强度相容性

    保留给定强度及运算。保持强度的满运算映射使用其 Type 值原像，将源相容性
    传至目标。无需忠实性或逆。 *)

Section Descent.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (SP : HasProfStrength (MC := MC) P) (SQ : HasProfStrength (MC := MC) Q).
Context (Ha : is_prof_strength_hom (SP := SP) (SQ := SQ) a).
Context (HS : IsPromonadStrength MC HP SP).

(** Pure compatibility descends without any fullness assumption. *)

(** 纯相容性下降不要求任何满性假设。 *)

Lemma promonad_strength_descend_pure (X Y Z : C) (f : Hom X Y)
  : (prof_strength (S := SQ) Z) pureᵖ[HQ; f] ≈S pureᵖ[HQ; Z ⊲ f].
Proof.
  transitivity ((prof_strength (S := SQ) Z) (a (X,Y) pureᵖ[HP; f])).
  - apply func_proper. symmetry. exact (Hu X Y f).
  - transitivity (a (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) pureᵖ[HP; f])).
    + symmetry. exact (Ha Z X Y pureᵖ[HP; f]).
    + transitivity (a (Z ⊗ X,Z ⊗ Y) pureᵖ[HP; Z ⊲ f]).
      * apply func_proper. exact (promonad_strength_pure HS Z f).
      * apply Hu.
Qed.

Context (HF : is_full (PromonadMapF P Q HP HQ a Hu Hm)).

(** Sequencing compatibility descends through two selected preimages.
    Different choices are not identified; only their given image laws are used. *)

(** 顺序相容性通过两个选定原像下降。不等同不同选择，仅使用给定像方程。 *)

Lemma promonad_strength_descend_seq (X Y W Z : C) (x : Q (X,Y)) (y : Q (Y,W))
  : (prof_strength (S := SQ) Z) (x ⋙ᵖ[HQ] y) ≈S (prof_strength (S := SQ) Z) x ⋙ᵖ[HQ] (prof_strength (S := SQ) Z) y.
Proof.
  destruct (HF X Y x) as [x0 Ex], (HF Y W y) as [y0 Ey].
  change (a (X,Y) x0 ≈S x) in Ex. change (a (Y,W) y0 ≈S y) in Ey.
  rewrite <- Ex, <- Ey.
  transitivity ((prof_strength (S := SQ) Z) (a (X,W) (x0 ⋙ᵖ[HP] y0))).
  - apply func_proper. symmetry. exact (Hm X Y W x0 y0).
  - transitivity (a (Z ⊗ X,Z ⊗ W) ((prof_strength (S := SP) Z) (x0 ⋙ᵖ[HP] y0))).
    + symmetry. exact (Ha Z X W (x0 ⋙ᵖ[HP] y0)).
    + transitivity (a (Z ⊗ X,Z ⊗ W) ((prof_strength (S := SP) Z) x0 ⋙ᵖ[HP] (prof_strength (S := SP) Z) y0)).
      * apply func_proper. exact (promonad_strength_seq HS Z x0 y0).
      * transitivity (a (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) x0) ⋙ᵖ[HQ]
          a (Z ⊗ Y,Z ⊗ W) ((prof_strength (S := SP) Z) y0)).
        -- apply Hm.
        -- apply promonad_seq_proper; apply Ha.
Qed.

(** Assemble the existing compatibility mixin on the original target data. *)

(** 在原目标数据上装配已有相容性组件。 *)

Definition FullPromonadStrength : IsPromonadStrength MC HQ SQ
  := {|promonad_strength_pure X Y Z f := promonad_strength_descend_pure X Y Z f
      ; promonad_strength_seq X Y W Z x y := promonad_strength_descend_seq X Y W Z x y|}.

End Descent.
