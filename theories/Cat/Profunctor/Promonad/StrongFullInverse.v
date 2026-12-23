From Cats Require Export
  Cat.Profunctor.Promonad.FullInverse
  Cat.Profunctor.Promonad.Morphism.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Strong Monoid Inverses from Full Computation Witnesses

    Keep the original strong map and the Type-valued preimages of its fully
    faithful computation lifting. Existing natural-inverse recovery and
    StrongProfIso retain these same inverse values and supplied strengths. *)

(** * 从满计算见证得到强单体逆

    保留原强映射及其完全忠实计算提升的 Type 值原像。已有自然逆恢复及
    StrongProfIso 保留相同逆值与给定强度。 *)

Section StrongFullInverse.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC)).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : StrongProfHomS (MC := MC) P Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a.1 (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a.1 (X,Z) (x ⋙ᵖ[HP] y) ≈S a.1 (X,Y) x ⋙ᵖ[HQ] a.1 (Y,Z) y).
Context (H : is_fully_faithful (PromonadMapF P Q HP HQ a.1 Hu Hm)).
Let I := PromonadFullIso P Q HP HQ a.1 Hu Hm H.

(** Lift the recovered natural inverse with the existing inverse-strength law. *)

(** 用已有逆强度律提升恢复的自然逆。 *)

Definition StrongPromonadFullIso : P ≅[StrongProfCat C (MC := MC)] Q
  := StrongProfIso (MC := MC) P Q a I.2.

(** The selected backwards strong map reads the original full preimages. *)

(** 选定反向强映射读取原满性原像。 *)

Definition StrongPromonadFullInverseMap : StrongProfHomS (MC := MC) Q P
  := (StrongPromonadFullIso.2).1.

(** ** Local Isomorphism of the Existing Monoid Objects

    Only this layer requires the selected strong-pair coends and compatible
    operations. Reuse the operational monoid-hom criterion in both directions. *)

(** ** 已有单体对象的局部同构

    仅此层要求选定强对 coend 及相容运算。两个方向均复用运算单体态射判据。 *)

Context (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
  HasProfComp C C C Q P).
Context (SP : IsPromonadStrength MC HP (StrongProf_hasProfStrength P)).
Context (SQ : IsPromonadStrength MC HQ (StrongProf_hasProfStrength Q)).
Let K := StrongProfCat C (MC := MC).
Let SM := StrongProfMonoidal MC HC.
Let OP := StrongPromonadMonoidObj MC HC P HP SP.
Let OQ := StrongPromonadMonoidObj MC HC Q HQ SQ.

(** The original forward arrow satisfies both full diagrams. *)

(** 原正向态射满足两个完整交换图。 *)

Lemma strong_promonad_full_forward_hom : @is_monoid_hom K SM OP OQ a.
Proof.
  apply (snd (strong_promonad_hom_iff MC HC P Q HP HQ SP SQ a)).
  exact (Hu,Hm).
Qed.

(** The selected inverse satisfies both diagrams with the same preimage values. *)

(** 选定逆用相同原像值满足两个交换图。 *)

Lemma strong_promonad_full_inverse_hom
  : @is_monoid_hom K SM OQ OP StrongPromonadFullInverseMap.
Proof.
  apply (snd (strong_promonad_hom_iff MC HC Q P HQ HP SQ SP StrongPromonadFullInverseMap)).
  split.
  - exact (promonad_inverse_pure P Q HP HQ I Hu).
  - exact (promonad_inverse_seq P Q HP HQ I Hm).
Qed.

(** This is one local isomorphism in the existing monoid category; no global
    equivalence or equality of preservation witnesses is asserted. *)

(** 这是已有单体范畴中的一个局部同构；不声称全局等价或保持性见证相等。 *)

Definition StrongPromonadFullMonoidIso : OP ≅[@MonoidObjCat K SM] OQ.
Proof.
  exists (a; strong_promonad_full_forward_hom).
  exists (StrongPromonadFullInverseMap; strong_promonad_full_inverse_hom).
  split.
  - exact (fst (StrongPromonadFullIso.2).2).
  - exact (snd (StrongPromonadFullIso.2).2).
Defined.

End StrongFullInverse.
