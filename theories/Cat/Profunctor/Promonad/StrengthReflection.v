From Cats Require Export Cat.Profunctor.Promonad.Map.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Reflecting Compatibility through Faithful Computation Maps

    Keep both original strengths and operations. A faithful operational map
    preserving strength reflects the target's pure and sequencing compatibility.
    No fullness, inverse, coends or source compatibility witness is required. *)

(** * 沿忠实计算映射反射相容性

    保留两侧原强度与运算。保持强度的忠实运算映射反射目标的纯及顺序相容性。
    不要求满性、逆、coend 或源相容性见证。 *)

Section Reflection.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (HF : is_faithful (PromonadMapF P Q HP HQ a Hu Hm)).
Context (SP : HasProfStrength (MC := MC) P) (SQ : HasProfStrength (MC := MC) Q).
Context (Ha : is_prof_strength_hom (SP := SP) (SQ := SQ) a).
Context (HS : IsPromonadStrength MC HQ SQ).

(** Faithfulness reflects the pure strength law after transporting through
    the given strength square and pure preservation. *)

(** 经过给定强度方块与纯保持性运输后，忠实性反射纯强度律。 *)

Lemma promonad_strength_reflect_pure (X Y Z : C) (f : Hom X Y)
  : (prof_strength (S := SP) Z) pureᵖ[HP; f] ≈S pureᵖ[HP; Z ⊲ f].
Proof.
  apply (HF (Z ⊗ X) (Z ⊗ Y)).
  change (a (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) pureᵖ[HP; f]) ≈S
    a (Z ⊗ X,Z ⊗ Y) pureᵖ[HP; Z ⊲ f]).
  transitivity ((prof_strength (S := SQ) Z) (a (X,Y) pureᵖ[HP; f])).
  - exact (Ha Z X Y pureᵖ[HP; f]).
  - transitivity ((prof_strength (S := SQ) Z) pureᵖ[HQ; f]).
    + apply func_proper. exact (Hu X Y f).
    + transitivity pureᵖ[HQ; Z ⊲ f].
      * exact (promonad_strength_pure HS Z f).
      * symmetry. apply Hu.
Qed.

(** Faithfulness reflects sequencing compatibility without exchanging effects. *)

(** 忠实性反射顺序相容性，不交换效应。 *)

Lemma promonad_strength_reflect_seq (X Y W Z : C) (x : P (X,Y)) (y : P (Y,W))
  : (prof_strength (S := SP) Z) (x ⋙ᵖ[HP] y) ≈S (prof_strength (S := SP) Z) x ⋙ᵖ[HP] (prof_strength (S := SP) Z) y.
Proof.
  apply (HF (Z ⊗ X) (Z ⊗ W)).
  change (a (Z ⊗ X,Z ⊗ W) ((prof_strength (S := SP) Z) (x ⋙ᵖ[HP] y)) ≈S
    a (Z ⊗ X,Z ⊗ W) ((prof_strength (S := SP) Z) x ⋙ᵖ[HP] (prof_strength (S := SP) Z) y)).
  transitivity ((prof_strength (S := SQ) Z) (a (X,W) (x ⋙ᵖ[HP] y))).
  - exact (Ha Z X W (x ⋙ᵖ[HP] y)).
  - transitivity ((prof_strength (S := SQ) Z) (a (X,Y) x ⋙ᵖ[HQ] a (Y,W) y)).
    + apply func_proper. exact (Hm X Y W x y).
    + transitivity ((prof_strength (S := SQ) Z) (a (X,Y) x) ⋙ᵖ[HQ] (prof_strength (S := SQ) Z) (a (Y,W) y)).
      * exact (promonad_strength_seq HS Z (a (X,Y) x) (a (Y,W) y)).
      * transitivity (a (Z ⊗ X,Z ⊗ Y) ((prof_strength (S := SP) Z) x) ⋙ᵖ[HQ]
          a (Z ⊗ Y,Z ⊗ W) ((prof_strength (S := SP) Z) y)).
        -- apply promonad_seq_proper; symmetry; apply Ha.
        -- symmetry. apply Hm.
Qed.

(** Assemble only the existing compatibility mixin on the original data. *)

(** 仅在原数据上装配已有相容性组件。 *)

Definition FaithfulPromonadStrength : IsPromonadStrength MC HP SP
  := {|promonad_strength_pure X Y Z f := promonad_strength_reflect_pure X Y Z f
      ; promonad_strength_seq X Y W Z x y := promonad_strength_reflect_seq X Y W Z x y|}.

End Reflection.
