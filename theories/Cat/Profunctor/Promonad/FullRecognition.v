From Cats Require Export
  Cat.Profunctor.Promonad.FullInverse
  Cat.Profunctor.Promonad.MapEquality.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import
  Core
  Hom.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Recognizing Fully Faithful Operational Liftings

    The original natural map, not an unspecified isomorphic replacement,
    is tested. Reuse the general hom-isomorphism criterion, transporting
    only the specified equality of respectful maps. Fullness keeps the
    supplied inverse values, without identifying respectfulness records. *)

(** * 识别完全忠实的运算提升

    检验原自然映射，而非未指定的同构替代。复用一般 Hom 同构判据，仅运输保相等
    映射的指定相等。满性保留给定逆值，不等同尊重性记录。 *)

Section Recognition.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : P ⇒ Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Let F := PromonadMapF P Q HP HQ a Hu Hm.

(** A given natural inverse supplies full preimages and faithfulness through
    the existing general criterion. Its inverse operation remains transparent. *)

(** 给定自然逆通过已有一般判据提供满性原像及忠实性。其逆运算保持透明。 *)

Definition PromonadMapFullyFaithful (I : is_nat_iso P Q a) : is_fully_faithful F.
Proof.
  apply (snd (fct_fully_faithful_iff_hom_iso F)). intros X Y.
  refine (is_iso_equiv (f := a (X,Y)) (g := fmap_resp F) _ (I (X,Y))).
  intro x. reflexivity.
Defined.

(** Full faithfulness recognizes a selected natural inverse of this same map.
    Both directions retain Type-valued witnesses, rather than truncating them. *)

(** 完全忠实性识别同一映射的选定自然逆。两个方向均保留 Type 值见证，不作截断。 *)

Lemma promonad_map_fully_faithful_iff
  : is_fully_faithful F ↔ is_nat_iso P Q a.
Proof.
  split.
  - intro H. exact (PromonadFullIso P Q HP HQ a Hu Hm H).2.
  - exact PromonadMapFullyFaithful.
Qed.

(** ** Comparing Independent Inverse Presentations

    Fix arbitrary full-preimage data and an independently given inverse.
    Inverse uniqueness compares the original choices only by NatEq. *)

(** ** 比较独立逆展示

    固定任意满性原像数据及独立给定逆。逆唯一性仅按 NatEq 比较原选择。 *)

Context (H : is_fully_faithful F) (I : is_nat_iso P Q a).
Let J := (PromonadFullIso P Q HP HQ a Hu Hm H).2.

(** No equality of the chosen backwards functions or law records is required. *)

(** 不要求所选反向函数或定律记录相等。 *)

Lemma promonad_full_inverse_compare : a ^-1N J ≈N a ^-1N I.
Proof. exact (promonad_inverse_choice_eq P Q a J I). Qed.

(** The two backwards computation functors compare by the accepted
    identity-component construction, keeping both original inverse choices. *)

(** 两个反向计算函子通过已接收的恒等分量构造比较，保留两个原逆选择。 *)

Definition PromonadFullInverseCompareIso
  : PromonadFullInverseF P Q HP HQ a Hu Hm H
    ≅N PromonadMapF Q P HQ HP (a ^-1N I)
      (promonad_inverse_pure P Q HP HQ (a; I) Hu)
      (promonad_inverse_seq P Q HP HQ (a; I) Hm)
  := PromonadMapInverseChoiceIso P Q HP HQ a J I Hu Hm.

End Recognition.
