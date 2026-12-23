From Cats Require Export
  Cat.Profunctor.Promonad.MapCancellation
  Cat.Profunctor.Promonad.Morphism.
From Cats Require Import Cat.Core.
From Cats.Set.Category Require Import Core.
Local Open Scope monoidal_scope.
Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Cancelling Strong Operational Maps

    Keep the original maps and stored strengths. Cancel the composite strength
    square using faithful outer maps or full inner maps, then reuse operational
    cancellation and the accepted monoid-homomorphism criterion. *)

(** * 消去强运算映射

    保留原映射及存储强度。利用忠实外映射或满内映射消去复合强度方块，再复用
    运算消去律及已接收的单体态射判据。 *)

Section StrongCancellation.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (P Q R : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC)).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (HR : HasPromonadOps R).
Context (a : P ⇒ Q) (b : Q ⇒ R).
Context (Hcu : ∀ (X Y : C) (f : Hom X Y),
  b (X,Y) (a (X,Y) pureᵖ[HP; f]) ≈S pureᵖ[HR; f]).
Context (Hcm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  b (X,Z) (a (X,Z) (x ⋙ᵖ[HP] y)) ≈S
    b (X,Y) (a (X,Y) x) ⋙ᵖ[HR] b (Y,Z) (a (Y,Z) y)).
Context (Hc : is_prof_strength_hom
  (SP := StrongProf_hasProfStrength P)
  (SQ := StrongProf_hasProfStrength R) (b ∘Nv a)).

(** ** Faithful Outer Map

    No preservation law for the inner map is assumed. *)

(** ** 忠实外映射

    不预设内映射的任何保持律。 *)

Section Outer.
Context (Hbu : ∀ (X Y : C) (f : Hom X Y), b (X,Y) pureᵖ[HQ; f] ≈S pureᵖ[HR; f]).
Context (Hbm : ∀ (X Y Z : C) (x : Q (X,Y)) (y : Q (Y,Z)),
  b (X,Z) (x ⋙ᵖ[HQ] y) ≈S b (X,Y) x ⋙ᵖ[HR] b (Y,Z) y).
Context (HF : is_faithful (PromonadMapF Q R HQ HR b Hbu Hbm)).
Context (Hb : is_prof_strength_hom
  (SP := StrongProf_hasProfStrength Q)
  (SQ := StrongProf_hasProfStrength R) b).

(** The faithful component reflects the inner strength square. *)

(** 忠实分量反射内层强度方块。 *)

Lemma promonad_cancel_outer_strength
  : is_prof_strength_hom
    (SP := StrongProf_hasProfStrength P)
    (SQ := StrongProf_hasProfStrength Q) a.
Proof.
  intros Z X Y x. apply (HF (Z ⊗ X) (Z ⊗ Y)).
  change (b (Z ⊗ X,Z ⊗ Y) (a (Z ⊗ X,Z ⊗ Y)
    ((prof_strength (S := StrongProf_hasProfStrength P) Z) x)) ≈S
    b (Z ⊗ X,Z ⊗ Y)
      ((prof_strength (S := StrongProf_hasProfStrength Q) Z)
        (a (X,Y) x))).
  transitivity
    ((prof_strength (S := StrongProf_hasProfStrength R) Z)
      (b (X,Y) (a (X,Y) x))).
  - exact (Hc Z X Y x).
  - symmetry. exact (Hb Z X Y (a (X,Y) x)).
Qed.

(** Package the same inner map with its derived strength evidence. *)

(** 将同一内映射与导出的强度见证打包。 *)

Definition StrongPromonadCancelledInner : StrongProfHomS (MC := MC) P Q
  := (a; promonad_cancel_outer_strength).

(** Only the final monoid diagrams require the supplied coends and compatible
    source/target operations; the original subset arrow remains selected. *)

(** 仅最终单体交换图要求给定 coend 及相容的源目标运算；仍选用原子集态射。 *)

Lemma strong_promonad_cancelled_inner_hom
    (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
      HasProfComp C C C Q P)
    (SP : IsPromonadStrength MC HP (StrongProf_hasProfStrength P))
    (SQ : IsPromonadStrength MC HQ (StrongProf_hasProfStrength Q))
  : @is_monoid_hom (StrongProfCat C (MC := MC)) (StrongProfMonoidal MC HC)
      (StrongPromonadMonoidObj MC HC P HP SP) (StrongPromonadMonoidObj MC HC Q HQ SQ)
      StrongPromonadCancelledInner.
Proof.
  apply (snd (strong_promonad_hom_iff MC HC P Q HP HQ SP SQ StrongPromonadCancelledInner)).
  split.
  - exact (promonad_cancel_outer_pure P Q R HP HQ HR a b Hcu Hbu Hbm HF).
  - exact (promonad_cancel_outer_seq P Q R HP HQ HR a b Hcm Hbu Hbm HF).
Qed.
End Outer.

(** ** Full Inner Map

    Selected preimages descend the composite square; no outer preservation
    or inverse is assumed. *)

(** ** 满内映射

    选定原像使复合方块下降；不预设外层保持性或逆。 *)

Section Inner.
Context (Hau : ∀ (X Y : C) (f : Hom X Y), a (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Ham : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a (X,Z) (x ⋙ᵖ[HP] y) ≈S a (X,Y) x ⋙ᵖ[HQ] a (Y,Z) y).
Context (HF : is_full (PromonadMapF P Q HP HQ a Hau Ham)).
Context (Ha : is_prof_strength_hom
  (SP := StrongProf_hasProfStrength P)
  (SQ := StrongProf_hasProfStrength Q) a).

(** Use the image equation of the given preimage, not a choice equality. *)

(** 使用给定原像的像方程，而非选择相等。 *)

Lemma promonad_cancel_inner_strength
  : is_prof_strength_hom
    (SP := StrongProf_hasProfStrength Q)
    (SQ := StrongProf_hasProfStrength R) b.
Proof.
  intros Z X Y x. destruct (HF X Y x) as [x0 E].
  change (a (X,Y) x0 ≈S x) in E.
  change (b (Z ⊗ X,Z ⊗ Y)
    ((prof_strength (S := StrongProf_hasProfStrength Q) Z) x) ≈S
    (prof_strength (S := StrongProf_hasProfStrength R) Z) (b (X,Y) x)).
  rewrite <- E.
  transitivity (b (Z ⊗ X,Z ⊗ Y) (a (Z ⊗ X,Z ⊗ Y)
    ((prof_strength (S := StrongProf_hasProfStrength P) Z) x0))).
  - apply func_proper. symmetry. exact (Ha Z X Y x0).
  - exact (Hc Z X Y x0).
Qed.

(** Package the original outer map with its descended strength square. *)

(** 将原外映射与下降的强度方块打包。 *)

Definition StrongPromonadCancelledOuter : StrongProfHomS (MC := MC) Q R
  := (b; promonad_cancel_inner_strength).

(** Reuse operational cancellation for both full monoid diagrams. *)

(** 对两个完整单体交换图复用运算消去律。 *)

Lemma strong_promonad_cancelled_outer_hom
    (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
      HasProfComp C C C Q P)
    (SQ : IsPromonadStrength MC HQ (StrongProf_hasProfStrength Q))
    (SR : IsPromonadStrength MC HR (StrongProf_hasProfStrength R))
  : @is_monoid_hom (StrongProfCat C (MC := MC)) (StrongProfMonoidal MC HC)
      (StrongPromonadMonoidObj MC HC Q HQ SQ) (StrongPromonadMonoidObj MC HC R HR SR)
      StrongPromonadCancelledOuter.
Proof.
  apply (snd (strong_promonad_hom_iff MC HC Q R HQ HR SQ SR StrongPromonadCancelledOuter)).
  split.
  - exact (promonad_cancel_inner_pure P Q R HP HQ HR a b Hcu Hau).
  - exact (promonad_cancel_inner_seq P Q R HP HQ HR a b Hcm Hau Ham HF).
Qed.
End Inner.
End StrongCancellation.
