From Cats Require Export
  Cat.Profunctor.Promonad.Conjugation
  Cat.Profunctor.Promonad.MapEquality.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Stability of Conjugation under Specified Equality

    Keep two original operational maps, two pure boundaries and all their
    selected witnesses. Given NatEq for the forward data, inverse uniqueness
    compares the selected inverse boundaries without equating native values. *)

(** * 共轭在指定相等下的稳定性

    保留两个原运算映射、两个纯边界及全部选定见证。给定正向数据的 NatEq 后，
    逆唯一性比较所选逆边界，而非等同原生值。 *)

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
Let CQ := PromonadCompCat Q HQ.
Context (E D : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Context (A : a ≈N b) (B : E.1 ≈N D.1).

(** Only the specified forward boundary equality is required. *)

(** 仅要求指定正向边界相等。 *)

Lemma promonad_conjugate_boundary_inverse_eq (X : C)
  : @HomEq CQ X X (E.2 X).1 (D.2 X).1.
Proof.
  pose (J := is_iso_equiv (B X) (E.2 X)).
  exact (@inverse_unique CQ X X (D.1 X) (E.2 X).1 (D.2 X).1
    (fst J.2) (snd (D.2 X).2)).
Qed.

(** Respectfulness of composition compares the two transported operations. *)

(** 复合的尊重性比较两个运算运输。 *)

Lemma promonad_conjugate_respect
  : PromonadConjugateN P Q HP HQ a Hau Ham E ≈N PromonadConjugateN P Q HP HQ b Hbu Hbm D.
Proof.
  intros [X Y] x.
  change (@HomEq CQ X Y
    (@comp CQ X X Y (@comp CQ X Y Y (E.2 Y).1 (a (X,Y) x)) (E.1 X))
    (@comp CQ X X Y (@comp CQ X Y Y (D.2 Y).1 (b (X,Y) x)) (D.1 X))).
  apply (@comp_proper CQ).
  - apply (@comp_proper CQ).
    + exact (promonad_conjugate_boundary_inverse_eq Y).
    + exact (A (X,Y) x).
  - exact (B X).
Qed.

(** Compare the actual computation liftings, retaining their separate laws. *)

(** 比较实际计算提升，保留各自定律。 *)

Definition PromonadConjugateRespectIso
  : PromonadConjugateF P Q HP HQ a Hau Ham E ≅N PromonadConjugateF P Q HP HQ b Hbu Hbm D.
Proof. apply PromonadMapEqIso. exact promonad_conjugate_respect. Defined.

(** Changing data commutes with the nonidentity boundary comparisons in NatEq.
    The comparison square has the actual, separately witnessed functors as ends. *)

(** 改变数据按 NatEq 与非恒等边界比较交换。比较方块的端点是各自带见证的实际函子。 *)

Lemma promonad_conjugate_respect_square
  : (PromonadMapEqN P Q HP HQ a b Hau Ham Hbu Hbm A ∘Nv
      (PromonadConjugateIso P Q HP HQ a Hau Ham E).1) ≈N
    ((PromonadConjugateIso P Q HP HQ b Hbu Hbm D).1 ∘Nv PromonadConjugateRespectIso.1).
Proof.
  intro X.
  change (@HomEq CQ X X
    (@comp CQ X X X (@id CQ X) ((PromonadConjugateIso P Q HP HQ a Hau Ham E).1 X))
    (@comp CQ X X X ((PromonadConjugateIso P Q HP HQ b Hbu Hbm D).1 X) (@id CQ X))).
  rewrite (@comp_id_l CQ), (@comp_id_r CQ).
  transitivity (E.1 X).
  - apply promonad_conjugate_comparison.
  - transitivity (D.1 X).
    + exact (B X).
    + symmetry. apply promonad_conjugate_comparison.
Qed.

End Respect.
