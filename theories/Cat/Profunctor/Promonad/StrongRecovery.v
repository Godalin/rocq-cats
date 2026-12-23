From Cats Require Export
  Cat.Profunctor.Promonad.PureRecovery
  Cat.Profunctor.Promonad.Morphism.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Recovering Strong Operational Maps

    Fix the original computation maps and their identity-object functor laws.
    A pure comparison with specified identity components recovers an operational
    natural map. Its given Arrow context square is exactly strength preservation;
    no additional strength compatibility witness needs to be supplied. *)

(** * 恢复强运算映射

    固定原计算映射及其恒等对象函子律。分量按指定相等为恒等的纯比较恢复运算
    自然映射。给定 Arrow 上下文方块恰为强度保持性，无需另给强度相容见证。 *)

Section StrongRecovery.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC)).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q).
Context (SP : IsPromonadStrength MC HP (StrongProf_hasProfStrength P)).
Context (SQ : IsPromonadStrength MC HQ (StrongProf_hasProfStrength Q)).
Context (m : ∀ (X Y : C), P (X,Y) →r Q (X,Y)).
Let CP := PromonadCompCat P HP.
Let CQ := PromonadCompCat Q HQ.
Context (HF : @IsFct CP CQ (λ X, X) (λ X Y, m X Y)).
Let F := PromonadGivenF P Q HP HQ m HF.
Context (N : (F ∘F PromonadPureF P HP) ⇒ PromonadPureF Q HQ).
Context (HN : ∀ X : C, @HomEq CQ X X (N X) (@id CQ X)).
Let AP := ArrowOfPromonadOps MC P HP (StrongProf_hasProfStrength P) SP.
Let AQ := ArrowOfPromonadOps MC Q HQ (StrongProf_hasProfStrength Q) SQ.
Context (Hctx : ∀ (Z X Y : C) (x : P (X,Y)),
  m (Z ⊗ X) (Z ⊗ Y) (@arrow_context C CP MC AP
    (Arrow_hasArrow AP) X Y Z x) ≈S
    @arrow_context C CQ MC AQ (Arrow_hasArrow AQ) X Y Z (m X Y x)).
Let a := PromonadComparisonRecoveredN P Q HP HQ m HF N HN.

(** Keep the original context witness by conversion, not reconstruction. *)

(** 按转换保留原上下文见证，而非重建。 *)

Definition promonad_recovered_strength
  : is_prof_strength_hom
    (SP := StrongProf_hasProfStrength P)
    (SQ := StrongProf_hasProfStrength Q) a := Hctx.

(** The subset arrow retains the recovered components and given context token. *)

(** 子集态射保留恢复分量及给定上下文见证。 *)

Definition StrongPromonadRecoveredMap : StrongProfHomS (MC := MC) P Q
  := (a; promonad_recovered_strength).

(** ** The Existing Conditional Monoid Diagrams

    Only this final step uses the supplied strong-pair coends. Reuse the
    accepted unit/multiplication recognition theorem on the very same arrow. *)

(** ** 已有条件单体交换图

    仅此最后一步使用给定强对 coend。在完全相同态射上复用已接收的单位及乘法识别定理。 *)

Context (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
  HasProfComp C C C Q P).

(** Both full diagrams follow from recovered pure and composition laws. *)

(** 两个完整交换图由恢复的纯律及复合律导出。 *)

Lemma strong_promonad_recovered_hom
  : @is_monoid_hom (StrongProfCat C (MC := MC)) (StrongProfMonoidal MC HC)
      (StrongPromonadMonoidObj MC HC P HP SP)
      (StrongPromonadMonoidObj MC HC Q HQ SQ) StrongPromonadRecoveredMap.
Proof.
  apply (snd (strong_promonad_hom_iff MC HC P Q HP HQ SP SQ StrongPromonadRecoveredMap)).
  split.
  - exact (promonad_pure_of_comparison P Q HP HQ m HF N HN).
  - exact (promonad_recovery_seq P Q HP HQ m HF).
Qed.

End StrongRecovery.
