From Cats Require Export Cat.Profunctor.Promonad.PureRecovery.
From Cats Require Import
  Cat.Core
  Cat.Functor.Transport.
From Cats.Set.Category Require Import
  Core
  Hom.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Conjugating Operational Maps by Pure Boundaries

    A supplied automorphism of the target pure functor commutes with pure
    arrows but need not commute with effects. Transport the computation functor
    through those same objectwise inverses, then recover an operational map.
    All functor transport laws are reused from the general theory. *)

(** * 沿纯边界共轭运算映射

    给定目标纯函子的自同构与纯态射交换，但不必与效应交换。沿相同逐对象逆运输
    计算函子，再恢复运算映射。全部函子运输律复用一般理论。 *)

Section Conjugation.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Let F := PromonadMapF P Q HP HQ a Hu Hm.
Context (E : PromonadPureF Q HQ ≅N PromonadPureF Q HQ).
Let e (X : C) : X ≅[CQ] X := (E.1 X; E.2 X).
Let G := TransportF F (λ X : CP, X) e.

(** Read the original transported hom map, including its derived Proper data. *)

(** 读取原运输 Hom 映射，包括其导出的保相等数据。 *)

Definition PromonadConjugateMap (X Y : C) : P (X,Y) →r Q (X,Y)
  := @fmap_resp CP CQ G X Y.

(** Cancel the supplied pure boundary after the original pure comparison. *)

(** 在原纯比较后消去给定纯边界。 *)

Definition PromonadConjugatePureN
  : (G ∘F PromonadPureF P HP) ⇒ PromonadPureF Q HQ
  := (E.1 ^-1N E.2) ∘Nv
      (PromonadMapPureN P Q HP HQ a Hu Hm ∘Nv
        (TransportN F (λ X : CP, X) e ∘Nr PromonadPureF P HP)).

(** The composite pure comparison is identity only by specified equality. *)

(** 复合纯比较仅按指定相等为恒等。 *)

Lemma promonad_conjugate_pure_identity (X : C)
  : @HomEq CQ X X (PromonadConjugatePureN X) (@id CQ X).
Proof.
  change (@HomEq CQ X X
    (@comp CQ X X X (E.2 X).1 (@comp CQ X X X (@id CQ X) (E.1 X))) (@id CQ X)).
  rewrite (@comp_id_l CQ). exact (fst (E.2 X).2).
Qed.

(** Recovery supplies naturality and sequencing without another field. *)

(** 恢复给出自然性及顺序保持性，不另添字段。 *)

Definition PromonadConjugateN : P ⇒ Q
  := PromonadComparisonRecoveredN P Q HP HQ PromonadConjugateMap (isFct G)
    PromonadConjugatePureN promonad_conjugate_pure_identity.

(** The new lifting keeps the exact transported arrow operation. *)

(** 新提升保留完全相同的运输态射运算。 *)

Definition PromonadConjugateF : Fct CP CQ
  := PromonadMapF P Q HP HQ PromonadConjugateN
    (promonad_pure_of_comparison P Q HP HQ PromonadConjugateMap (isFct G)
      PromonadConjugatePureN promonad_conjugate_pure_identity)
    (promonad_recovery_seq P Q HP HQ PromonadConjugateMap (isFct G)).

Let recovery := PromonadRecoveredCompareIso P Q HP HQ PromonadConjugateMap (isFct G)
  (promonad_pure_of_comparison P Q HP HQ PromonadConjugateMap (isFct G)
    PromonadConjugatePureN promonad_conjugate_pure_identity).
Let transport := TransportIso F (λ X : CP, X) e.

(** The given boundaries give a generally nonidentity comparison of liftings.
    Selected inverses are the explicit composite inverse components. *)

(** 给定边界给出一般非恒等的提升比较。选定逆是显式复合逆分量。 *)

Definition PromonadConjugateIso : PromonadConjugateF ≅N F.
Proof.
  exists (transport.1 ∘Nv recovery.1).
  exact (nat_comp_iso transport.1 recovery.1 transport.2 recovery.2).
Defined.

(** The comparison component is the supplied forward boundary up to the
    target unit law, without identifying computational witnesses. *)

(** 比较分量按目标单位律与给定正向边界一致，不等同计算见证。 *)

Lemma promonad_conjugate_comparison (X : C)
  : @HomEq CQ X X (PromonadConjugateIso.1 X) (E.1 X).
Proof.
  change (@HomEq CQ X X (@comp CQ X X X (E.1 X) (@id CQ X)) (E.1 X)).
  apply (@comp_id_r CQ).
Qed.

(** The composite selected inverse likewise agrees with the given inverse
    boundary only in specified equality. *)

(** 复合选定逆同样仅在指定相等中与给定逆边界一致。 *)

Lemma promonad_conjugate_inverse (X : C)
  : @HomEq CQ X X (PromonadConjugateIso.2 X).1 (E.2 X).1.
Proof.
  change (@HomEq CQ X X (@comp CQ X X X (@id CQ X) (E.2 X).1) (E.2 X).1).
  apply (@comp_id_l CQ).
Qed.

(** The recovered map preserves the selected pure lifting. *)

(** 恢复映射保持选定纯提升。 *)

Lemma promonad_conjugate_pure (X Y : C) (f : Hom X Y)
  : PromonadConjugateN (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f].
Proof.
  exact (promonad_pure_of_comparison P Q HP HQ PromonadConjugateMap (isFct G)
    PromonadConjugatePureN promonad_conjugate_pure_identity X Y f).
Qed.

(** The recovered map preserves sequencing in its original execution order. *)

(** 恢复映射按原执行次序保持顺序运算。 *)

Lemma promonad_conjugate_seq (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z))
  : PromonadConjugateN (X,Z) (x ⋙ᵖ[HP] y) ≈S
    PromonadConjugateN (X,Y) x ⋙ᵖ[HQ] PromonadConjugateN (Y,Z) y.
Proof. exact (promonad_recovery_seq P Q HP HQ PromonadConjugateMap (isFct G) X Y Z x y). Qed.

End Conjugation.
