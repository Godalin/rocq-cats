From Cats Require Export Cat.Profunctor.Promonad.MapRecovery.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Recognizing Pure Preservation by a Natural Comparison

    Fix respectful computation maps and their identity-object functor laws.
    A comparison with components equal to computation identities suffices;
    components need not be native identities or carry identical law records. *)

(** * 通过自然比较识别纯保持性

    固定保相等计算映射及其恒等对象函子律。比较分量按指定相等为计算恒等即足够；
    不要求分量原生为恒等，也不要求定律记录相同。 *)

Section Recognition.
Universes u p.
Context {C : Cat} (P Q : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q).
Context (m : ∀ (X Y : C), P (X,Y) →r Q (X,Y)).
Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Context (HF : @IsFct CP CQ (λ X, X) (λ X Y, m X Y)).
Let F := PromonadGivenF P Q HP HQ m HF.

(** Pure preservation supplies the canonical identity-component comparison. *)

(** 纯保持性给出规范恒等分量比较。 *)

Program Definition PromonadGivenPureN
    (Hu : ∀ (X Y : C) (f : Hom X Y), m X Y pureᵖ[HP; f] ≈S pureᵖ[HQ; f])
  : (F ∘F PromonadPureF P HP) ⇒ PromonadPureF Q HQ
  := MakeNat {|nt X := @id CQ X|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq CQ X Y
    (@comp CQ X Y Y (@id CQ Y) (m X Y pureᵖ[HP; f]))
    (@comp CQ X X Y pureᵖ[HQ; f] (@id CQ X))).
  rewrite (@comp_id_l CQ), (@comp_id_r CQ). exact (Hu X Y f).
Qed.

(** Naturality and specified identity components recover pure preservation. *)

(** 自然性与指定恒等分量恢复纯保持性。 *)

Lemma promonad_pure_of_comparison
    (N : (F ∘F PromonadPureF P HP) ⇒ PromonadPureF Q HQ)
    (HN : ∀ X : C, @HomEq CQ X X (N X) (@id CQ X))
    (X Y : C) (f : Hom X Y)
  : m X Y pureᵖ[HP; f] ≈S pureᵖ[HQ; f].
Proof.
  pose proof (nat_naturality N f) as E.
  change (@HomEq CQ X Y
    (@comp CQ X Y Y (N Y) (m X Y pureᵖ[HP; f]))
    (@comp CQ X X Y pureᵖ[HQ; f] (N X))) in E.
  rewrite (HN Y), (HN X), (@comp_id_l CQ), (@comp_id_r CQ) in E.
  exact E.
Qed.

(** The criterion retains a comparison and its Type-valued identity evidence. *)

(** 判据保留比较及其 Type 值恒等见证。 *)

Lemma promonad_pure_comparison_iff
  : (∃ N : (F ∘F PromonadPureF P HP) ⇒ PromonadPureF Q HQ,
      ∀ X : C, @HomEq CQ X X (N X) (@id CQ X))
    ↔ (∀ (X Y : C) (f : Hom X Y), m X Y pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Proof.
  split.
  - intros [N HN]. exact (promonad_pure_of_comparison N HN).
  - intro Hu. exists (PromonadGivenPureN Hu). intro X. reflexivity.
Qed.

(** ** Recovery from a Given Comparison

    Keep the original comparison and its specified identity evidence. Feed
    the derived pure law into recovery; no inverse or coend is required. *)

(** ** 从给定比较恢复

    保留原比较及其指定恒等见证。将导出的纯律交给恢复构造；无需逆或 coend。 *)

Context (N : (F ∘F PromonadPureF P HP) ⇒ PromonadPureF Q HQ).
Context (HN : ∀ X : C, @HomEq CQ X X (N X) (@id CQ X)).
Let Hu := promonad_pure_of_comparison N HN.

(** The recovered transformation keeps the same original respectful maps. *)

(** 恢复变换保留相同原保相等映射。 *)

Definition PromonadComparisonRecoveredN : P ⇒ Q
  := PromonadRecoveredN P Q HP HQ m HF Hu.

(** The supplied comparison agrees with its canonical normalization in NatEq. *)

(** 给定比较按 NatEq 与其规范正规化一致。 *)

Lemma promonad_pure_comparison_normalize : N ≈N PromonadGivenPureN Hu.
Proof. intro X. exact (HN X). Qed.

(** Pasting recovery with the given pure comparison agrees with the recovered
    map's pure comparison, without identifying any naturality witnesses. *)

(** 将恢复与给定纯比较拼接，与恢复映射的纯比较一致，不等同任何自然性见证。 *)

Lemma promonad_comparison_recovery_pure
  : (N ∘Nv (PromonadRecoveredCompareN P Q HP HQ m HF Hu ∘Nr PromonadPureF P HP))
    ≈N PromonadMapPureN P Q HP HQ PromonadComparisonRecoveredN Hu
      (promonad_recovery_seq P Q HP HQ m HF).
Proof.
  intro X. change (@HomEq CQ X X (@comp CQ X X X (N X) (@id CQ X)) (@id CQ X)).
  rewrite (@comp_id_r CQ). exact (HN X).
Qed.

End Recognition.
