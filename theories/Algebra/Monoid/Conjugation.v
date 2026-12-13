From Cats Require Export Algebra.Monoid.Category.
From Cats Require Import Cat.Functor.Transport.

(** * Conjugating Endomorphism Monoids

    A specified object isomorphism transports endomorphisms. Reuse the
    general functor transport so its unit and composition laws are inherited.
    No groupoid or commutativity assumption is needed. *)

(** * 自态射幺半群的共轭

    指定对象同构运输自态射。复用一般函子运输以继承单位及复合律，
    不要求群胚或交换性。 *)

(** The one-object inclusion keeps the same native endomorphism. *)

(** 单对象嵌入保留同一原生自态射。 *)

Program Definition EndMonoidInclusionF (C : Cat) (X : @Ob C)
  : Fct B(EndMonoid C X) C
  := MakeFct
    {|fobj _ := X
    ; fmap _ _ f := f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** ** Transport by a Specified Isomorphism

    Fix a category and an isomorphism with its supplied inverse. The
    transported action reads that inverse, not an independently chosen one. *)

(** ** 沿指定同构运输

    固定范畴及带给定逆的同构；运输作用读取此逆，而非独立选择的另一个逆。 *)

Section Conjugation.
Context {C : Cat} {X Y : @Ob C} (i : X ≅ Y).
Let T := TransportF (EndMonoidInclusionF C X) (λ _, Y) (λ _, iso_symm i).

(** Restrict the transported action to its target endomorphism monoid. *)

(** 将运输作用限制到其目标自态射幺半群。 *)

Program Definition EndMonoidConjugationF : Fct B(EndMonoid C X) B(EndMonoid C Y)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := @fmap _ _ T tt tt f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g H. exact (@fmap_proper _ _ _ _ (isFct T) tt tt f g H). Qed.
Next Obligation. exact (@fmap_id _ _ _ _ (isFct T) tt). Qed.
Next Obligation. exact (@fmap_comp _ _ _ _ (isFct T) tt tt tt f g). Qed.

(** The native arrow action uses precisely the two supplied maps. *)

(** 原生箭头作用恰用两张给定映射。 *)

Lemma end_monoid_conjugation_map (f : Hom X X)
  : @fmap _ _ EndMonoidConjugationF tt tt f = i.1 ∘ f ∘ i.2.1.
Proof. reflexivity. Qed.

End Conjugation.

(** Conjugating back by the same inverse recovers the original endomorphism. *)

(** 用同一个逆反向共轭，恢复原自态射。 *)

Lemma end_monoid_conjugation_l {C : Cat} {X Y : @Ob C} (i : X ≅ Y) (f : Hom X X)
  : @fmap _ _ (EndMonoidConjugationF (iso_symm i)) tt tt
      (@fmap _ _ (EndMonoidConjugationF i) tt tt f) ≈ f.
Proof.
  change ((i.2.1 ∘ (i.1 ∘ f ∘ i.2.1) ∘ i.1) ≈ f).
  rewrite !comp_assoc, (fst i.2.2), comp_id_r,
    <- comp_assoc, (fst i.2.2), comp_id_l. reflexivity.
Qed.

(** The reverse round trip is the same argument on the inverse isomorphism. *)

(** 反向往返是在逆同构上使用同一论证。 *)

Lemma end_monoid_conjugation_r {C : Cat} {X Y : @Ob C} (i : X ≅ Y) (f : Hom Y Y)
  : @fmap _ _ (EndMonoidConjugationF i) tt tt
      (@fmap _ _ (EndMonoidConjugationF (iso_symm i)) tt tt f) ≈ f.
Proof. exact (end_monoid_conjugation_l (iso_symm i) f). Qed.

(** Equality of forward maps suffices: inverse compatibility is derived
    from uniqueness, not imposed on the two selected inverse records. *)

(** 正向映射相等已足够；逆的相容性由唯一性导出，不对两份选定逆记录附加要求。 *)

Lemma end_monoid_conjugation_equiv {C : Cat} {X Y : @Ob C}
    (i j : X ≅ Y) (H : i.1 ≈ j.1) (f : Hom X X)
  : @fmap _ _ (EndMonoidConjugationF i) tt tt f ≈
      @fmap _ _ (EndMonoidConjugationF j) tt tt f.
Proof.
  assert (K : i.2.1 ≈ j.2.1).
  { refine (@inverse_unique C X Y i.1 i.2.1 j.2.1 (fst i.2.2) _).
    change ((i.1 ∘ j.2.1) ≈ id[Y]). rewrite H. exact (snd j.2.2). }
  change ((i.1 ∘ f ∘ i.2.1) ≈ (j.1 ∘ f ∘ j.2.1)).
  rewrite H, K. reflexivity.
Qed.

(** ** Natural Inverse Comparisons

    Keep the two conjugation functors and compare their composites with
    identity by unit components. Functor records need not be equal. *)

(** ** 自然逆比较

    保留两个共轭函子，以单位分量比较其复合与恒等，不要求函子记录相等。 *)

Section InverseComparisons.
Context {C : Cat} {X Y : @Ob C} (i : X ≅ Y).

(** Unit components give the source-side natural comparison. *)

(** 单位分量给出源侧自然比较。 *)

Program Definition EndMonoidConjugationUnitN
  : (EndMonoidConjugationF (iso_symm i) ∘F EndMonoidConjugationF i) ⇒
      (IdF : Fct B(EndMonoid C X) B(EndMonoid C X))
  := MakeNat {|nt _ := id[X]|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq C X X
    (@comp C X X X id[X] (@fmap _ _ (EndMonoidConjugationF (iso_symm i)) tt tt
      (@fmap _ _ (EndMonoidConjugationF i) tt tt f)))
    (@comp C X X X f id[X])).
  rewrite comp_id_l, comp_id_r. apply end_monoid_conjugation_l.
Qed.

(** Unit components also give the target-side comparison. *)

(** 单位分量也给出目标侧比较。 *)

Program Definition EndMonoidConjugationCounitN
  : (EndMonoidConjugationF i ∘F EndMonoidConjugationF (iso_symm i)) ⇒
      (IdF : Fct B(EndMonoid C Y) B(EndMonoid C Y))
  := MakeNat {|nt _ := id[Y]|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq C Y Y
    (@comp C Y Y Y id[Y] (@fmap _ _ (EndMonoidConjugationF i) tt tt
      (@fmap _ _ (EndMonoidConjugationF (iso_symm i)) tt tt f)))
    (@comp C Y Y Y f id[Y])).
  rewrite comp_id_l, comp_id_r. apply end_monoid_conjugation_r.
Qed.

(** Retain the native unit inverse of each source comparison component. *)

(** 保留每个源侧比较分量的原生单位逆。 *)

Definition end_monoid_conjugation_unit_iso
  : (EndMonoidConjugationF (iso_symm i) ∘F EndMonoidConjugationF i) ≅N IdF.
Proof. exists EndMonoidConjugationUnitN. intros []. exists id[X]. split; exact (@comp_id_l C X X id[X]). Defined.

(** Retain the native unit inverse of each target comparison component. *)

(** 保留每个目标侧比较分量的原生单位逆。 *)

Definition end_monoid_conjugation_counit_iso
  : (EndMonoidConjugationF i ∘F EndMonoidConjugationF (iso_symm i)) ≅N IdF.
Proof. exists EndMonoidConjugationCounitN. intros []. exists id[Y]. split; exact (@comp_id_l C Y Y id[Y]). Defined.

End InverseComparisons.
