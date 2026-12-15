From Cats Require Export Algebra.Monoid.Category.
From Cats Require Import
  Algebra.Monoid.Presentation
  Cat.Functor.Transport.

(** * Conjugating Endomorphism Monoids

    A specified object isomorphism transports endomorphisms. Reuse the
    general functor transport to inherit its unit and composition laws.
    No groupoid or commutativity assumption is needed. *)

(** * 自态射幺半群的共轭

    指定对象同构运输自态射。复用一般函子运输以继承单位及复合律，
    不要求群胚或交换性。 *)

Section Conjugation.
Context {C : Cat}.

(** ** Transport by a Specified Isomorphism

    Transport uses the inverse stored in the given isomorphism. *)

(** ** 沿指定同构运输

    运输使用给定同构中保存的逆。 *)

Section Transport.
Context {X Y : C} (i : X ≅ Y).
Let T := TransportF (EndMonoidInclusionF C X : Fct B(EndMonoid C X) C)
  (λ _, Y) (λ _, iso_symm i).

(** Restrict the transported action to its target endomorphism monoid. *)

(** 将运输作用限制到其目标自态射幺半群。 *)

Program Definition EndMonoidConjugationF
  : Fct B(EndMonoid C X) B(EndMonoid C Y)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := @fmap _ _ T tt tt f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g H. exact (@fmap_proper _ _ _ _ (isFct T) tt tt f g H).
Qed.
Next Obligation. exact (fmap_id (IsFct := isFct T) (X := tt)). Qed.
Next Obligation. exact (@fmap_comp _ _ _ _ (isFct T) tt tt tt f g). Qed.

(** The native arrow action uses precisely the two supplied maps. *)

(** 原生箭头作用恰用两张给定映射。 *)

Lemma end_monoid_conjugation_map (f : Hom X X)
  : @fmap _ _ EndMonoidConjugationF tt tt f = i.1 ∘ f ∘ i.2.1.
Proof. reflexivity. Qed.

End Transport.

(** Conjugating back recovers the original endomorphism. *)

(** 用同一个逆反向共轭，恢复原自态射。 *)

Lemma end_monoid_conjugation_l {X Y : C} (i : X ≅ Y) (f : Hom X X)
  : @fmap _ _ (EndMonoidConjugationF (iso_symm i)) tt tt
      (@fmap _ _ (EndMonoidConjugationF i) tt tt f) ≈ f.
Proof.
  change ((i.2.1 ∘ (i.1 ∘ f ∘ i.2.1) ∘ i.1) ≈ f).
  rewrite !comp_assoc, (fst i.2.2), comp_id_r,
    <- comp_assoc, (fst i.2.2), comp_id_l. reflexivity.
Qed.

(** Apply the same argument to the inverse isomorphism. *)

(** 反向往返是在逆同构上使用同一论证。 *)

Lemma end_monoid_conjugation_r {X Y : C} (i : X ≅ Y) (f : Hom Y Y)
  : @fmap _ _ (EndMonoidConjugationF i) tt tt
      (@fmap _ _ (EndMonoidConjugationF (iso_symm i)) tt tt f) ≈ f.
Proof. exact (end_monoid_conjugation_l (iso_symm i) f). Qed.

(** Equality of forward maps suffices: inverse compatibility is derived
    from uniqueness, not imposed on the two selected inverse records. *)

(** 正向映射相等已足够；逆的相容性由唯一性导出，不对两份选定逆记录附加要求。 *)

Lemma end_monoid_conjugation_equiv {X Y : C}
    (i j : X ≅ Y) (H : i.1 ≈ j.1) (f : Hom X X)
  : @fmap _ _ (EndMonoidConjugationF i) tt tt f ≈
      @fmap _ _ (EndMonoidConjugationF j) tt tt f.
Proof.
  assert (K : i.2.1 ≈ j.2.1).
  { refine (inverse_unique i.1 i.2.1 j.2.1 (fst i.2.2) _).
    change ((i.1 ∘ j.2.1) ≈ id[Y]). rewrite H. exact (snd j.2.2). }
  change ((i.1 ∘ f ∘ i.2.1) ≈ (j.1 ∘ f ∘ j.2.1)).
  rewrite H, K. reflexivity.
Qed.

(** ** Composition of Specified Conjugations

    Conjugation preserves identities and composition up to the
    chosen arrow equality. *)

(** ** 指定共轭的复合

    共轭按指定态射相等保持恒等与复合。 *)

(** Conjugation by the identity acts as the original endomorphism. *)

(** 沿恒等的共轭作用为原自态射。 *)

Lemma end_monoid_conjugation_id (X : C) (f : Hom X X)
  : @fmap _ _ (EndMonoidConjugationF (@iso_refl C X)) tt tt f ≈ f.
Proof.
  change ((id[X] ∘ f ∘ id[X]) ≈ f).
  rewrite comp_id_l, comp_id_r. reflexivity.
Qed.

(** Composite conjugation reads the supplied inverses in reverse order. *)

(** 复合共轭以逆序读取给定逆。 *)

Lemma end_monoid_conjugation_comp {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z) (f : Hom X X)
  : @fmap _ _ (EndMonoidConjugationF (iso_trans i j)) tt tt f ≈
      @fmap _ _ (EndMonoidConjugationF j) tt tt
        (@fmap _ _ (EndMonoidConjugationF i) tt tt f).
Proof.
  change (((j.1 ∘ i.1) ∘ f ∘ (i.2.1 ∘ j.2.1)) ≈
    (j.1 ∘ (i.1 ∘ f ∘ i.2.1) ∘ j.2.1)).
  rewrite !comp_assoc. reflexivity.
Qed.

(** ** Natural Comparisons

    Each of the five pointwise equations yields a natural isomorphism
    through [monoid_fct_iso]. Both components are the selected unit. *)

(** ** 自然比较

    下面的五个自然同构均由逐点方程通过 [monoid_fct_iso] 得到。
    正反两个方向的分量都取选定的单位元。 *)

(** Conjugation along the inverse cancels on either side. *)

(** 沿逆同构共轭给出左右两侧的消去律。 *)

Section InverseComparisons.
Context {X Y : C} (i : X ≅ Y).

Definition end_monoid_conjugation_unit_iso
  : EndMonoidConjugationF (iso_symm i) ∘F EndMonoidConjugationF i
    ≅N IdF.
Proof. apply monoid_fct_iso. exact (end_monoid_conjugation_l i). Defined.

Definition end_monoid_conjugation_counit_iso
  : EndMonoidConjugationF i ∘F EndMonoidConjugationF (iso_symm i)
    ≅N IdF.
Proof. apply monoid_fct_iso. exact (end_monoid_conjugation_r i). Defined.

Definition EndMonoidConjugationUnitN
  := end_monoid_conjugation_unit_iso.1.

Definition EndMonoidConjugationCounitN
  := end_monoid_conjugation_counit_iso.1.

End InverseComparisons.

(** Compare identity, composition and equal forward maps. The selected
    inverse witnesses need not be equal. *)

(** 比较恒等、复合以及相等的正向映射，无需选定的逆见证相等。 *)

Definition end_monoid_conjugation_id_iso (X : C)
  : EndMonoidConjugationF (@iso_refl C X) ≅N IdF.
Proof. apply monoid_fct_iso. exact (end_monoid_conjugation_id X). Defined.

Definition EndMonoidConjugationIdN (X : C)
  := (end_monoid_conjugation_id_iso X).1.

Definition end_monoid_conjugation_comp_iso {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z)
  : EndMonoidConjugationF (iso_trans i j)
    ≅N EndMonoidConjugationF j ∘F EndMonoidConjugationF i.
Proof.
  apply monoid_fct_iso. exact (end_monoid_conjugation_comp i j).
Defined.

Definition EndMonoidConjugationCompN {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z)
  := (end_monoid_conjugation_comp_iso i j).1.

Definition end_monoid_conjugation_eq_iso {X Y : C}
    (i j : X ≅ Y) (E : i.1 ≈ j.1)
  : EndMonoidConjugationF i ≅N EndMonoidConjugationF j.
Proof.
  apply monoid_fct_iso. exact (end_monoid_conjugation_equiv i j E).
Defined.

Definition EndMonoidConjugationEqN {X Y : C}
    (i j : X ≅ Y) (E : i.1 ≈ j.1)
  := (end_monoid_conjugation_eq_iso i j E).1.

(** ** Coherence for Composition and Identities *)

(** ** 复合与恒等的相干性 *)

(** Base associativity compares the two selected composites. *)

(** 基范畴结合律比较两种所选复合。 *)

Definition EndMonoidConjugationAssocN {W X Y Z : C}
    (i : W ≅ X) (j : X ≅ Y) (k : Y ≅ Z)
  : EndMonoidConjugationF (iso_trans (iso_trans i j) k) ⇒
      EndMonoidConjugationF (iso_trans i (iso_trans j k)).
Proof.
  refine (EndMonoidConjugationEqN _ _ _).
  change ((k.1 ∘ (j.1 ∘ i.1)) ≈ ((k.1 ∘ j.1) ∘ i.1)).
  symmetry. apply comp_assoc.
Defined.

(** The two comparison paths for three isomorphisms agree. *)

(** 两条三阶段比较路径按目标 Hom 相等一致。 *)

Lemma end_monoid_conjugation_assoc_coherence {W X Y Z : C}
    (i : W ≅ X) (j : X ≅ Y) (k : Y ≅ Z)
  : (WhiskerLN (EndMonoidConjugationF k)
       (EndMonoidConjugationCompN i j) ∘Nv
     EndMonoidConjugationCompN (iso_trans i j) k)
    ≈N ((CompF_assoc (EndMonoidConjugationF k) (EndMonoidConjugationF j)
        (EndMonoidConjugationF i)).1 ∘Nv
      (WhiskerRN (EndMonoidConjugationCompN j k)
         (EndMonoidConjugationF i) ∘Nv
        (EndMonoidConjugationCompN i (iso_trans j k) ∘Nv
          EndMonoidConjugationAssocN i j k))).
Proof.
  intros [].
  change ((k.1 ∘ id[Y] ∘ k.2.1) ∘ id[Z]
    ≈ id[Z] ∘ (id[Z] ∘ (id[Z] ∘ id[Z]))).
  rewrite !comp_id_r. exact (snd k.2.2).
Qed.

(** The source unit path includes the right functor unitor. *)

(** 源侧单位路径包含函子右单位比较。 *)

Lemma end_monoid_conjugation_id_l_coherence {X Y : C} (i : X ≅ Y)
  : ((CompF_id_r (EndMonoidConjugationF i)).1 ∘Nv
      (WhiskerLN (EndMonoidConjugationF i) (EndMonoidConjugationIdN X) ∘Nv
        EndMonoidConjugationCompN (@iso_refl C X) i)) ≈N
    EndMonoidConjugationEqN (iso_trans (@iso_refl C X) i) i
      (comp_id_r i.1).
Proof.
  intros [].
  change (id[Y] ∘ ((i.1 ∘ id[X] ∘ i.2.1) ∘ id[Y]) ≈ id[Y]).
  rewrite comp_id_l, !comp_id_r. exact (snd i.2.2).
Qed.

(** The target unit path includes the left functor unitor. *)

(** 目标侧单位路径包含函子左单位比较。 *)

Lemma end_monoid_conjugation_id_r_coherence {X Y : C} (i : X ≅ Y)
  : ((CompF_id_l (EndMonoidConjugationF i)).1 ∘Nv
      (WhiskerRN (EndMonoidConjugationIdN Y) (EndMonoidConjugationF i) ∘Nv
        EndMonoidConjugationCompN i (@iso_refl C Y))) ≈N
    EndMonoidConjugationEqN (iso_trans i (@iso_refl C Y)) i
      (comp_id_l i.1).
Proof.
  intros [].
  change (id[Y] ∘ (id[Y] ∘ id[Y]) ≈ id[Y]).
  rewrite !comp_id_l. reflexivity.
Qed.

(** ** Changing the Specified Conjugating Isomorphism

    Any two parallel object isomorphisms induce naturally isomorphic
    conjugation functors. The comparison may have a nonidentity
    component, so their actions can differ. *)

(** ** 改变指定共轭同构

    任意两条平行对象同构诱导自然同构的共轭函子。比较通常不是恒等；
    它不把共轭作用按指定态射相等等同起来。 *)

Section Change.
Context {X Y : C}.

(** Change from conjugation by [i] to conjugation by [j] using [j] after
    the stored reverse of [i]. *)

(** 使用 [j] 复合 [i] 的所存反向，从沿 [i] 的共轭改为沿 [j] 的共轭。 *)

Program Definition EndMonoidConjugationChangeN (i j : X ≅ Y)
  : EndMonoidConjugationF i ⇒ EndMonoidConjugationF j
  := MakeNat {|nt _ := j.1 ∘ i.2.1|} {|nat_naturality := _|}.
Next Obligation.
  change ((j.1 ∘ i.2.1) ∘ (i.1 ∘ f ∘ i.2.1)
    ≈ (j.1 ∘ f ∘ j.2.1) ∘ (j.1 ∘ i.2.1)).
  rewrite !comp_assoc, <- (comp_assoc i.2.1 i.1),
    <- (comp_assoc j.2.1 j.1), (fst i.2.2), (fst j.2.2), !comp_id_l.
  reflexivity.
Qed.

(** The inverse component uses [i] after the inverse of [j]. *)

(** 保留显式逆分量：[i] 复合 [j] 的所存反向。 *)

Definition end_monoid_conjugation_change_iso (i j : X ≅ Y)
  : EndMonoidConjugationF i ≅N EndMonoidConjugationF j
  := (EndMonoidConjugationChangeN i j; λ _, (iso_trans (iso_symm i) j).2).

(** *** Coherence under Change

    Composition uses [NatEq] and requires no equality of witnesses. *)

(** *** 改变同构的相干性

    比较按 NatEq 复合，无需逆记录相等。 *)

(** Changing to the same isomorphism gives the identity. *)

(** 改为同一指定同构给出恒等比较。 *)

Lemma end_monoid_conjugation_change_id (i : X ≅ Y)
  : EndMonoidConjugationChangeN i i ≈N IdN.
Proof. intros []. exact (snd i.2.2). Qed.

(** Consecutive changes agree with the direct change. *)

(** 连续改变与直接改变一致。 *)

Lemma end_monoid_conjugation_change_comp (i j k : X ≅ Y)
  : (EndMonoidConjugationChangeN j k ∘Nv EndMonoidConjugationChangeN i j)
    ≈N EndMonoidConjugationChangeN i k.
Proof.
  intros [].
  change ((k.1 ∘ j.2.1) ∘ (j.1 ∘ i.2.1) ≈ k.1 ∘ i.2.1).
  rewrite comp_assoc, <- (comp_assoc j.2.1 j.1), (fst j.2.2), comp_id_l.
  reflexivity.
Qed.

(** Equal forward maps recover the identity-component comparison. *)

(** 在正向态射相等时，此比较与恒等分量比较一致。 *)

Lemma end_monoid_conjugation_change_eq (i j : X ≅ Y) (E : i.1 ≈ j.1)
  : EndMonoidConjugationChangeN i j ≈N EndMonoidConjugationEqN i j E.
Proof.
  intros []. change (j.1 ∘ i.2.1 ≈ id[Y]).
  rewrite <- E. exact (snd i.2.2).
Qed.

End Change.

End Conjugation.
