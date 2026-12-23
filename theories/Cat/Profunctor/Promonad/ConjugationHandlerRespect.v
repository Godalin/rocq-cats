From Cats Require Export
  Cat.Profunctor.Promonad.ConjugationHandler
  Cat.Profunctor.Promonad.ConjugationRespect.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Stability of Handler-Image Boundaries

    Fix two operational handlers and two pure boundaries. Specified equality
    of forward data suffices: inverse uniqueness compares the original selected
    inverse images. Conjugation then reuses its general respectfulness law. *)

(** * Handler 像边界的稳定性

    固定两个运算 handler 及两个纯边界。正向数据的指定相等已足够：逆唯一性
    比较原选定逆的像；随后共轭复用一般尊重律。 *)

Section Respect.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a b : P ⇒ Q).
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hbm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HP] y) ≈S b (X,Y) x ⋙ᵖ[HQ] b (Y,Z) y).
Context (E D : PromonadPureF P HP ≅N PromonadPureF P HP).
Context (A : a ≈N b) (B : E.1 ≈N D.1).
Let EA := PromonadHandlerBoundaryIso P Q HP HQ a Hau Ham E.
Let DB := PromonadHandlerBoundaryIso P Q HP HQ b Hbu Hbm D.

(** Respectfulness uses the original handler maps and forward boundary data. *)

(** 尊重性使用原 handler 映射及正向边界数据。 *)

Lemma promonad_handler_boundary_respect : EA.1 ≈N DB.1.
Proof.
  intro X. change (a (X,X) (E.1 X) ≈S b (X,X) (D.1 X)).
  transitivity (a (X,X) (D.1 X)).
  - apply func_proper. exact (B X).
  - exact (A (X,X) (D.1 X)).
Qed.

(** Selected inverse images agree without equality of native choices. *)

(** 选定逆的像相等，无需要求原生选择相等。 *)

Lemma promonad_handler_boundary_inverse_respect (X : C)
  : @HomEq (PromonadCompCat Q HQ) X X (EA.2 X).1 (DB.2 X).1.
Proof.
  exact (promonad_conjugate_boundary_inverse_eq Q HQ
    EA DB promonad_handler_boundary_respect X).
Qed.

(** The original handlers conjugated by their own boundary images agree. *)

(** 原 handler 经各自边界像共轭后相等。 *)

Lemma promonad_handler_conjugate_respect
  : PromonadConjugateN P Q HP HQ a Hau Ham EA ≈N
      PromonadConjugateN P Q HP HQ b Hbu Hbm DB.
Proof.
  exact (promonad_conjugate_respect P Q HP HQ a b Hau Ham Hbu Hbm
    EA DB A promonad_handler_boundary_respect).
Qed.

(** Compare the actual separately witnessed computation liftings. *)

(** 比较各自带见证的实际计算提升。 *)

Definition PromonadHandlerConjugateRespectIso
  : PromonadConjugateF P Q HP HQ a Hau Ham EA ≅N
      PromonadConjugateF P Q HP HQ b Hbu Hbm DB.
Proof. apply PromonadMapEqIso. exact promonad_handler_conjugate_respect. Defined.
End Respect.
