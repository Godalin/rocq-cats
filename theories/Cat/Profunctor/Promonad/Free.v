From Cats Require Export
  Cat.Profunctor.Coproduct
  Cat.Profunctor.Promonad.Morphism
  Cat.Profunctor.Promonad.OfMonoid
  Cat.Profunctor.Promonad.OfArrow.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.

Local Open Scope monoidal_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Free Arrows on Strong Profunctors

    Fix the coends for composition and the sum of powers of one strong
    profunctor. Its free monoid supplies pure maps and sequencing. The
    underlying strong profunctor supplies the context action. *)

(** * 强 Profunctor 上的自由 Arrow

    固定复合所需的余端和一个强 profunctor 的幂的余积。自由幺半群给出纯映射
    和顺序复合，底层强 profunctor 给出上下文作用。 *)

Section Paths.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC,
    HasProfComp C C C Q P).
Let K := @StrongProfCat _ MC.
Let SM := StrongProfMonoidal MC HC.
Local Existing Instance SM.
Context (P : K) `{HS : !@HasWordSum K SM P}.

Let M : @MonoidObj K SM := FreeMonoidObj P.
Let W : K := words P.

Definition FreeArrowOps : HasPromonadOps W
  := MonoidHasPromonadOps MC HC W (MonoidObj_hasMonoidObj M).

Definition FreeArrowStrength
  : IsPromonadStrength MC FreeArrowOps (StrongProf_hasProfStrength W)
  := MonoidPromonadIsStrength MC HC W (MonoidObj_hasMonoidObj M).

Definition FreeArrow : @Arrow C (PromonadCompCat W FreeArrowOps) MC
  := ArrowOfPromonadOps MC W FreeArrowOps (StrongProf_hasProfStrength W)
       FreeArrowStrength.

Definition free_arrow_inj : Hom[K] P W := word_single P.

(** A target presents its computations by a strong profunctor. A map
    already respects context; the two remaining conditions express
    preservation of pure arrows and sequential composition. *)

(** 目标用强 profunctor 呈现计算。映射已保持上下文，余下两个条件表达
    纯箭头和顺序复合的保持性。 *)

Context (Q : K) (H : HasPromonadOps Q)
  (S : IsPromonadStrength MC H (StrongProf_hasProfStrength Q)).
Let N := StrongPromonadMonoidObj MC HC Q H S.

Definition is_word_handler (g : StrongProfHomS (MC := MC) W Q)
  := (∀ (X Y : C) (f : Hom X Y),
        g.1 (X,Y) pureᵖ[FreeArrowOps; f] ≈S pureᵖ[H; f]) ∧
     (∀ (X Y Z : C) (x : W (X,Y)) (y : W (Y,Z)),
        g.1 (X,Z) (x ⋙ᵖ[FreeArrowOps] y)
          ≈S g.1 (X,Y) x ⋙ᵖ[H] g.1 (Y,Z) y).

Lemma free_arrow_hom (g : Hom[K] W Q)
  : is_word_handler g ↔ @is_monoid_hom K SM M N g.
Proof.
  pose proof (strong_promonad_hom_iff MC HC W Q FreeArrowOps H
    FreeArrowStrength S g) as E.
  pose proof (monoid_promonad_reassemble_unit MC HC W
    (MonoidObj_hasMonoidObj M)) as U.
  pose proof (monoid_promonad_reassemble_mul MC HC W
    (MonoidObj_hasMonoidObj M)) as V.
  split.
  - intro G. destruct (snd E G) as [Gu Gm]. split.
    + etransitivity; [| exact Gu].
      apply (@comp_proper K); [reflexivity | symmetry; exact U].
    + etransitivity; [| exact Gm].
      apply (@comp_proper K); [reflexivity | symmetry; exact V].
  - intros [Gu Gm]. apply (fst E). split.
    + etransitivity; [| exact Gu].
      apply (@comp_proper K); [reflexivity | exact U].
    + etransitivity; [| exact Gm].
      apply (@comp_proper K); [reflexivity | exact V].
Qed.

Definition free_arrow_extend (f : Hom[K] P Q)
  : ∃ g : Hom[K] W Q,
      is_unique (λ g : Hom[K] W Q,
        is_word_handler g ∧ g ∘ free_arrow_inj ≈ f) g
  := word_extension N is_word_handler free_arrow_hom f.

End Paths.

(** ** Interpreting into an Arrow

    With a common value bound the coproduct is available without an
    extra hypothesis. The target uses the lifted homs of its indexed
    computation category, so comparison never equates object types. *)

(** ** 解释到 Arrow

    使用公共值界时无需另假设余积。目标使用指标计算范畴的提升 Hom，
    比较不要求对象类型相等。 *)

Section Target.
Universe u.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : @StrongProf@{u u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ MC,
    HasProfComp C C C Q P).
Let K := @StrongProfCat _ MC.
Let SM := StrongProfMonoidal MC HC.
Local Existing Instance SM.
Context (P : K).
Let HS := StrongProfWords MC HC P.
Local Existing Instance HS.

Definition PathArrow := FreeArrow MC HC P.

Context {D : Cat} (A : @Arrow C D MC).

Definition ArrowTarget : K
  := MakeStrongProf (FctHomProf A A) (ArrowProfStrength MC A).

Definition free_arrow_handler (f : Hom[K] P ArrowTarget)
  := free_arrow_extend MC HC P ArrowTarget (FctHasPromonadOps A)
       (ArrowPromonadIsStrength MC A) f.

End Target.
