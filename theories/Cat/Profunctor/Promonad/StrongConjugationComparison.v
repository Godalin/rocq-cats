From Cats Require Export
  Cat.Profunctor.Promonad.ConjugationComparison
  Cat.Profunctor.Promonad.StrongConjugationCoherence.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Strong Relative Boundaries and Actual Monoid Arrows

    Derive relative context compatibility from the two given forward squares.
    Equality of strong conjugates is the ordinary relative commutation
    criterion; when it holds, retain the relative boundary as an actual
    context-compatible automorphism of the original computation lifting. *)

(** * 强相对边界及实际单体态射

    从两个给定正向方块导出相对上下文相容性。强共轭相等即通常相对交换判据；
    成立时将相对边界保留为原计算提升上的实际上下文相容自同构。 *)

Section StrongRelative.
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
Context (D : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Context (HD : ∀ (Z X : C), @HomEq CQ (Z ⊗ X) (Z ⊗ X)
  (D.1 (Z ⊗ X)) ((prof_strength (S := SQ) Z) (D.1 X))).
Let relative := PromonadBoundaryComp Q HQ E (PromonadBoundaryInv Q HQ D).
Let K := StrongProfCat C (MC := MC).
Let PP := MakeStrongProf P SP.
Let QQ := MakeStrongProf Q SQ.
Let left := StrongPromonadConjugateMap MC P Q HP HQ a Hu Hm SP SQ Ha HS E HE.
Let right := StrongPromonadConjugateMap MC P Q HP HQ a Hu Hm SP SQ Ha HS D HD.

(** No separate inverse or composite context witness is required. *)

(** 不要求独立的逆或复合上下文见证。 *)

Lemma promonad_relative_boundary_context (Z X : C)
  : @HomEq CQ (Z ⊗ X) (Z ⊗ X)
      (relative.1 (Z ⊗ X)) ((prof_strength (S := SQ) Z) (relative.1 X)).
Proof.
  change ((D.2 (Z ⊗ X)).1 ⋙ᵖ[HQ] E.1 (Z ⊗ X) ≈S
    (prof_strength (S := SQ) Z) ((D.2 X).1 ⋙ᵖ[HQ] E.1 X)).
  rewrite (promonad_strength_seq HS Z).
  apply promonad_seq_proper.
  - exact (promonad_conjugate_inverse_context MC Q HQ SQ HS D HD Z X).
  - exact (HE Z X).
Qed.

(** Strong-map equality uses inherited NatEq, not strength-law equality. *)

(** 强映射相等使用继承的 NatEq，而非强度律相等。 *)

Lemma strong_promonad_relative_commute_iff
  : (@HomEq K PP QQ left right) ↔ (∀ (X Y : C) (x : P (X,Y)), @HomEq CQ X Y
      (@comp CQ X Y Y (relative.1 Y) (a (X,Y) x))
      (@comp CQ X X Y (a (X,Y) x) (relative.1 X))).
Proof. exact (promonad_relative_conjugate_commute_iff P Q HP HQ a Hu Hm E D). Qed.

(** ** The Selected Relative Computational Automorphism

    Assume equality of the actual strong conjugates. The earlier extension
    construction retains the original relative forward and inverse values. *)

(** ** 选定相对计算自同构

    假设实际强共轭相等。已有扩张构造保留原相对正向及逆值。 *)

Section Automorphism.
Context (H : @HomEq K PP QQ left right).
Let fixed := fst (promonad_relative_conjugate_fixed_iff P Q HP HQ a Hu Hm E D) H.

(** Reuse the general fixed-boundary extension on the actual lifting. *)

(** 在实际提升上复用一般不动边界扩张。 *)

Definition StrongPromonadRelativeAuto
  : PromonadMapF P Q HP HQ a Hu Hm ≅N PromonadMapF P Q HP HQ a Hu Hm
  := PromonadFixedBoundaryIso P Q HP HQ a Hu Hm relative fixed.

(** Forward compatibility follows from the two original forward squares. *)

(** 正向相容性由两个原正向方块推出。 *)

Lemma strong_promonad_relative_auto_context (Z X : C)
  : @HomEq CQ (Z ⊗ X) (Z ⊗ X)
      (StrongPromonadRelativeAuto.1 (Z ⊗ X))
      ((prof_strength (S := SQ) Z) (StrongPromonadRelativeAuto.1 X)).
Proof. exact (promonad_relative_boundary_context Z X). Qed.

(** Inverse compatibility is derived, retaining the same selected inverse. *)

(** 逆相容性为导出结论，保留同一选定逆。 *)

Lemma strong_promonad_relative_auto_inverse_context (Z X : C)
  : @HomEq CQ (Z ⊗ X) (Z ⊗ X)
      (StrongPromonadRelativeAuto.2 (Z ⊗ X)).1
      ((prof_strength (S := SQ) Z) (StrongPromonadRelativeAuto.2 X).1).
Proof.
  exact (promonad_conjugate_inverse_context MC Q HQ SQ HS relative
    promonad_relative_boundary_context Z X).
Qed.
End Automorphism.

(** ** Conditional Actual Monoid Arrows

    Only this final layer needs coends and source strength compatibility. Both
    arrows keep the original maps and separately derived preservation laws. *)

(** ** 条件实际单体态射

    仅最终层需要 coend 及源强度相容性。两个态射保留原映射及各自导出的保持律。 *)

Context (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
  HasProfComp C C C Q P).
Context (HPs : IsPromonadStrength MC HP SP).
Let SM := StrongProfMonoidal MC HC.
Let OP := StrongPromonadMonoidObj MC HC PP HP HPs.
Let OQ := StrongPromonadMonoidObj MC HC QQ HQ HS.

(** Package the first actual monoid arrow, without reselecting its strength. *)

(** 打包第一个实际单体态射，不重新选择其强度。 *)

Definition StrongPromonadRelativeLeftHom : @MonoidHomS K SM OP OQ
  := (left; strong_promonad_conjugate_hom MC P Q HP HQ a Hu Hm SP SQ Ha HS E HE HC HPs).

(** Package the second actual arrow on the same selected objects and coends. *)

(** 在相同选定对象及 coend 上打包第二个实际态射。 *)

Definition StrongPromonadRelativeRightHom : @MonoidHomS K SM OP OQ
  := (right; strong_promonad_conjugate_hom MC P Q HP HQ a Hu Hm SP SQ Ha HS D HD HC HPs).

(** Equality of the actual monoid arrows has the same relative criterion. *)

(** 实际单体态射相等具有相同相对判据。 *)

Lemma strong_promonad_relative_hom_iff
  : (@carrier_equiv (@MonoidHomS K SM OP OQ) StrongPromonadRelativeLeftHom StrongPromonadRelativeRightHom) ↔
    (∀ (X Y : C) (x : P (X,Y)), @HomEq CQ X Y
      (@comp CQ X Y Y (relative.1 Y) (a (X,Y) x))
      (@comp CQ X X Y (a (X,Y) x) (relative.1 X))).
Proof. exact strong_promonad_relative_commute_iff. Qed.
End StrongRelative.
