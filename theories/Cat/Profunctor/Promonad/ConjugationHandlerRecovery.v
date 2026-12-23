From Cats Require Export
  Cat.Profunctor.Promonad.ConjugationHandlerCoherence
  Cat.Profunctor.Promonad.ConjugationRespect.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Recovering Boundaries along a Given Handler Retraction

    A specified left inverse on operational values recovers original boundary
    components and selected inverse values in their specified equality. Only
    one inverse law is needed; no global equivalence or coends are assumed. *)

(** * 沿给定 Handler 收缩恢复边界

    运算值上的指定左逆按指定相等恢复原边界分量及选定逆值。仅需一侧逆律，
    不假设全局等价或 coend。 *)

Section Recovery.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q) (b : Q ⇒ P).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HP; f]).
Context (Hbm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HP] b (Y,Z) y).
Context (Hba : (b ∘Nv a) ≈N IdN).
Context (E : PromonadPureF P HP ≅N PromonadPureF P HP).
Let EA := PromonadHandlerBoundaryIso P Q HP HQ a Hau Ham E.
Let recovered := PromonadHandlerBoundaryIso Q P HQ HP b Hbu Hbm EA.

(** The original boundary is recovered without replacing its native data. *)

(** 恢复原边界，但不替换其原生数据。 *)

Lemma promonad_handler_boundary_recover : recovered.1 ≈N E.1.
Proof. intro X. exact (Hba (X,X) (E.1 X)). Qed.

(** Recovery keeps the original selected inverse, using the same one-sided law. *)

(** 恢复保留原选定逆，使用同一侧逆律。 *)

Lemma promonad_handler_inverse_recover (X : C)
  : @HomEq (PromonadCompCat P HP) X X (recovered.2 X).1 (E.2 X).1.
Proof. exact (Hba (X,X) (E.2 X).1). Qed.

Context (D : PromonadPureF P HP ≅N PromonadPureF P HP).
Let DA := PromonadHandlerBoundaryIso P Q HP HQ a Hau Ham D.

(** A given retraction reflects boundary equality; respectfulness gives its converse. *)

(** 给定收缩反射边界相等；尊重性给出逆命题。 *)

Lemma promonad_handler_boundary_retract_iff : (EA.1 ≈N DA.1) ↔ (E.1 ≈N D.1).
Proof.
  split.
  - intros H X.
    transitivity (b (X,X) (a (X,X) (E.1 X))).
    + symmetry. exact (Hba (X,X) (E.1 X)).
    + transitivity (b (X,X) (a (X,X) (D.1 X))).
      * apply func_proper. exact (H X).
      * exact (Hba (X,X) (D.1 X)).
  - intros H X. apply func_proper. exact (H X).
Qed.

(** ** Conjugation after Recovery

    Fix an incoming operational map. Its original and recovered boundary
    conjugations agree by general conjugation respectfulness. *)

(** ** 恢复后的共轭

    固定一个入射运算映射。原边界和恢复边界的共轭由一般共轭尊重性相等。 *)

Section Conjugation.
Context (S : Fct ((C^op) ×C C) (SetCat@{u p _ _})) (HS : HasPromonadOps S).
Context (c : S ⇒ P).
Context (Hcu : ∀ (X Y : C) (f : Hom X Y), c (X,Y) pureᵖ[HS; f] ≈S pureᵖ[HP; f]).
Context (Hcm : ∀ (X Y Z : C) (x : S (X,Y)) (y : S (Y,Z)),
  c (X,Z) (x ⋙ᵖ[HS] y) ≈S c (X,Y) x ⋙ᵖ[HP] c (Y,Z) y).

(** Compare the actual transported operations, not their proof records. *)

(** 比较实际运输运算，而非其证明记录。 *)

Lemma promonad_handler_conjugate_recover
  : PromonadConjugateN S P HS HP c Hcu Hcm recovered ≈N
      PromonadConjugateN S P HS HP c Hcu Hcm E.
Proof.
  exact (promonad_conjugate_respect S P HS HP c c Hcu Hcm Hcu Hcm
    recovered E (reflexivity c) promonad_handler_boundary_recover).
Qed.

(** The actual computation liftings retain their separately supplied laws. *)

(** 实际计算提升保留各自给定的定律。 *)

Definition PromonadHandlerConjugateRecoveryIso
  : PromonadConjugateF S P HS HP c Hcu Hcm recovered ≅N
      PromonadConjugateF S P HS HP c Hcu Hcm E.
Proof. apply PromonadMapEqIso. exact promonad_handler_conjugate_recover. Defined.
End Conjugation.
End Recovery.
