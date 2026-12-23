From Cats Require Export Cat.Profunctor.Promonad.Inverse.
From Cats Require Import
  Cat.Core
  Cat.Functor.FullyFaithful.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Selected Inverses from Fully Faithful Computation Maps

    Fullness is Type-valued and supplies actual preimages, not a choice axiom.
    Reuse the general fully faithful preimage construction and its derived
    respectfulness. No preexisting natural inverse is assumed. *)

(** * 从完全忠实计算映射得到选定逆

    满性取 Type 值并给出实际原像，而非选择公理。复用一般完全忠实原像构造及其
    导出尊重性。不预设自然逆。 *)

Section FullInverse.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Let F := PromonadMapF P Q HP HQ a Hu Hm.
Context (H : is_fully_faithful F).

(** Keep exactly the Type-valued fullness preimage; respectfulness is derived. *)

(** 保留完全相同的 Type 值满性原像；尊重性由此导出。 *)

Program Definition PromonadFullPreimage (X Y : C) : Q (X,Y) →r P (X,Y)
  := MakeFunS_resp {|resp_func y := @fully_faithful_preimage CP CQ F H X Y y|}.
Next Obligation.
  exact (@fully_faithful_preimage_proper CP CQ F H X Y).
Qed.

(** The given forward transformation and the selected full preimages form
    a natural isomorphism. Both inverse equations reuse general preimage laws. *)

(** 给定正向变换与选定满性原像组成自然同构。两个互逆方程复用一般原像律。 *)

Definition PromonadFullIso : P ≅N Q.
Proof.
  exists a. intros [X Y]. exists (PromonadFullPreimage X Y). split.
  - exact (@fully_faithful_preimage_image CP CQ F H X Y).
  - exact (@fully_faithful_image_preimage CP CQ F H X Y).
Defined.

(** Lift the selected inverse with its derived pure and sequencing laws. *)

(** 用导出的纯律及顺序律提升选定逆。 *)

Definition PromonadFullInverseF : Fct CQ CP
  := PromonadMapF Q P HQ HP (PromonadFullIso.1 ^-1N PromonadFullIso.2)
    (promonad_inverse_pure P Q HP HQ PromonadFullIso Hu)
    (promonad_inverse_seq P Q HP HQ PromonadFullIso Hm).

(** The source composite compares with identity using the selected preimages. *)

(** 源端复合使用选定原像与恒等比较。 *)

Definition PromonadFullInverseLeftIso : (PromonadFullInverseF ∘F F) ≅N (@IdF CP)
  := PromonadMapInverseLeftIso P Q HP HQ PromonadFullIso Hu Hm.

(** The target composite uses the other original full-preimage equation. *)

(** 目标端复合使用另一原满性原像方程。 *)

Definition PromonadFullInverseRightIso : (F ∘F PromonadFullInverseF) ≅N (@IdF CQ)
  := PromonadMapInverseRightIso P Q HP HQ PromonadFullIso Hu Hm.

End FullInverse.
