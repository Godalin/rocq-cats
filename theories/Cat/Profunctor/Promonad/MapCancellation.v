From Cats Require Export Cat.Profunctor.Promonad.MapComposition.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Cancelling Operational Preservation

    Keep the original two natural maps and preservation of their composite.
    Faithful outer maps reflect preservation; full inner maps descend it.
    Neither case requires inverses, coends or equality of law records. *)

(** * 消去运算保持性

    保留原两个自然映射及其复合的保持性。忠实外映射反射保持性，满内映射使其下降。
    两种情形均不要求逆、coend 或定律记录相等。 *)

Section Cancellation.
Universes u p.
Context {C : Cat} (P Q R : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (HR : HasPromonadOps R).
Context (a : P ⇒ Q) (b : Q ⇒ R).
Context (Hcu : ∀ (X Y : C) (f : Hom X Y),
  b (X,Y) (a (X,Y) pureᵖ[HP; f]) ≈S pureᵖ[HR; f]).
Context (Hcm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  b (X,Z) (a (X,Z) (x ⋙ᵖ[HP] y)) ≈S
    b (X,Y) (a (X,Y) x) ⋙ᵖ[HR] b (Y,Z) (a (Y,Z) y)).

(** ** Faithful Outer Cancellation

    Only the outer map is initially known to preserve operations. *)

(** ** 忠实外层消去

    起初仅已知外映射保持运算。 *)

Section Outer.
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f]).
Context (Hbm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HR] b (Y,Z) y).
Context (HF : is_faithful (PromonadMapF Q R HQ HR b Hbu Hbm)).

(** Reflect the pure comparison through the same faithful component. *)

(** 通过同一忠实分量反射纯比较。 *)

Lemma promonad_cancel_outer_pure (X Y : C) (f : Hom X Y)
  : a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f].
Proof.
  apply (HF X Y). change (b (X,Y) (a (X,Y) pureᵖ[HP; f]) ≈S b (X,Y) pureᵖ[HQ; f]).
  transitivity pureᵖ[HR; f]; [apply Hcu|symmetry; apply Hbu].
Qed.

(** Reflect sequencing without identifying the original effects. *)

(** 反射顺序保持性，不等同原效应。 *)

Lemma promonad_cancel_outer_seq (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z))
  : a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y.
Proof.
  apply (HF X Z).
  change (b (X,Z) (a (X,Z) (x ⋙ᵖ[HP] y)) ≈S
    b (X,Z) (a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y)).
  transitivity (b (X,Y) (a (X,Y) x) ⋙ᵖ[HR] b (Y,Z) (a (Y,Z) y)).
  - apply Hcm.
  - symmetry. apply Hbm.
Qed.

(** Lift the unchanged inner map with the reflected preservation laws. *)

(** 用反射的保持律提升未改变的内映射。 *)

Definition PromonadCancelledInnerF
  := PromonadMapF P Q HP HQ a promonad_cancel_outer_pure promonad_cancel_outer_seq.
End Outer.

(** ** Full Inner Cancellation

    Pure preservation needs only the inner pure law. Sequencing additionally
    uses two of the supplied Type-valued fullness preimages. *)

(** ** 满内层消去

    纯保持性仅需内层纯律。顺序保持性还使用两个给定的 Type 值满性原像。 *)

Section Inner.
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).

(** Pure cancellation does not require fullness or an inner sequencing law. *)

(** 纯消去不要求满性或内层顺序律。 *)

Lemma promonad_cancel_inner_pure (X Y : C) (f : Hom X Y)
  : b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f].
Proof.
  transitivity (b (X,Y) (a (X,Y) pureᵖ[HP; f])).
  - apply func_proper. symmetry. apply Hau.
  - apply Hcu.
Qed.

Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (HF : is_full (PromonadMapF P Q HP HQ a Hau Ham)).

(** Descend sequencing through the given preimages and their image equations. *)

(** 通过给定原像及其像方程下降顺序保持性。 *)

Lemma promonad_cancel_inner_seq (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z))
  : b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HR] b (Y,Z) y.
Proof.
  destruct (HF X Y x) as [x0 Ex], (HF Y Z y) as [y0 Ey].
  change (a (X,Y) x0 ≈S x) in Ex. change (a (Y,Z) y0 ≈S y) in Ey.
  rewrite <- Ex, <- Ey.
  transitivity (b (X,Z) (a (X,Z) (x0 ⋙ᵖ[HP] y0))).
  - apply func_proper. symmetry. apply Ham.
  - apply Hcm.
Qed.

(** Lift the unchanged outer map with the descended preservation laws. *)

(** 用下降的保持律提升未改变的外映射。 *)

Definition PromonadCancelledOuterF
  := PromonadMapF Q R HQ HR b promonad_cancel_inner_pure promonad_cancel_inner_seq.
End Inner.
End Cancellation.
