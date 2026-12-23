From Cats Require Export
  Cat.Profunctor.Promonad.StrongFullInverse
  Cat.Profunctor.Promonad.FullRecognition.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism.
From Cats.Set.Category Require Import Core.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Recognizing Local Strong Monoid Isomorphisms

    Forget the two existing layers of a supplied monoid isomorphism to read
    its original backwards transformation. General functorial preservation of
    inverses supplies the equations; no structure-category equivalence is used. *)

(** * 识别局部强单体同构

    忘却给定单体同构的两个已有层，读取其原反向变换。一般函子保持逆给出方程；
    不使用结构范畴之间的等价。 *)

Section Recognition.
Universes u p.
Context {C : Cat} (MC : HasMonoidal C).
Context (HC : ∀ Q P : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC),
  HasProfComp C C C Q P).
Context (P Q : StrongProf@{u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} C (MC := MC)).
Context (HP : HasPromonadOps P) (HQ : HasPromonadOps Q) (a : StrongProfHomS (MC := MC) P Q).
Context (Hu : ∀ (X Y : C) (f : Hom X Y), a.1 (X,Y) pureᵖ[HP; f] ≈S pureᵖ[HQ; f]).
Context (Hm : ∀ (X Y Z : C) (x : P (X,Y)) (y : P (Y,Z)),
  a.1 (X,Z) (x ⋙ᵖ[HP] y) ≈S a.1 (X,Y) x ⋙ᵖ[HQ] a.1 (Y,Z) y).
Context (SP : IsPromonadStrength MC HP (StrongProf_hasProfStrength P)).
Context (SQ : IsPromonadStrength MC HQ (StrongProf_hasProfStrength Q)).
Let K := StrongProfCat C (MC := MC).
Let SM := StrongProfMonoidal MC HC.
Let OP := StrongPromonadMonoidObj MC HC P HP SP.
Let OQ := StrongPromonadMonoidObj MC HC Q HQ SQ.
Context (Ha : @is_monoid_hom K SM OP OQ a).
Let f : @MonoidHomS K SM OP OQ := (a; Ha).
Let F := PromonadMapF P Q HP HQ a.1 Hu Hm.
Let forget
  := StrongProfForgetF C (MC := MC) ∘F (@MonoidObjForgetF K SM).

(** The selected inverse is read through the existing forgetful functors. *)

(** 经已有忘却函子读取选定逆。 *)

Definition StrongPromonadMonoidInverseN
    (I : @is_iso (@MonoidObjCat K SM) OP OQ f)
  : is_nat_iso P Q a.1
  := is_iso_nat_iso a.1 (fct_is_iso forget f I).

(** Fullness retains the same stored backwards values. *)

(** 满性保留相同所存反向值。 *)

Definition StrongPromonadMonoidFullyFaithful
    (I : @is_iso (@MonoidObjCat K SM) OP OQ f)
  : is_fully_faithful F
  := PromonadMapFullyFaithful P Q HP HQ a.1 Hu Hm
       (StrongPromonadMonoidInverseN I).

(** The local criterion concerns the given map and its given preservation
    record; reverse transport uses specified arrow equality, not record equality. *)

(** 局部判据涉及给定映射及其给定保持性记录；反向运输使用指定态射相等，而非记录相等。 *)

Lemma strong_promonad_monoid_iso_iff
  : @is_iso (@MonoidObjCat K SM) OP OQ f ↔ is_fully_faithful F.
Proof.
  split.
  - exact StrongPromonadMonoidFullyFaithful.
  - intro H.
    pose (J := StrongPromonadFullMonoidIso MC P Q HP HQ a Hu Hm H HC SP SQ).
    refine (is_iso_equiv (f := J.1) (g := f) _ J.2).
    change (@HomEq K P Q a a). reflexivity.
Qed.

(** ** Recovery Compared with the Supplied Inverse

    Recovering from the derived fullness data keeps the original backwards
    values; specified equality compares the resulting strong arrows. *)

(** ** 恢复与给定逆的比较

    从导出的满性数据恢复保留原反向值；指定相等比较所得强态射。 *)

Context (I : @is_iso (@MonoidObjCat K SM) OP OQ f).

(** Inverse uniqueness compares the recovered arrow with the stored inverse,
    without comparing its strength or monoid-law witnesses. *)

(** 逆唯一性将恢复态射与所存逆比较，不比较其强度或单体律见证。 *)

Lemma strong_promonad_monoid_inverse_compare
  : @HomEq K Q P
      (StrongPromonadFullInverseMap MC P Q HP HQ a Hu Hm (StrongPromonadMonoidFullyFaithful I))
      (I.1).1.
Proof.
  exact (promonad_full_inverse_compare P Q HP HQ a.1 Hu Hm
    (StrongPromonadMonoidFullyFaithful I) (StrongPromonadMonoidInverseN I)).
Qed.

End Recognition.
