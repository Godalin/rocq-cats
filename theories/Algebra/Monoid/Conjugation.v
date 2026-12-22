From Cats Require Export
  Algebra.Monoid.Category.
From Cats Require Import
  Algebra.Monoid.Action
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
Let T
  : Fct B(EndMonoid C X) C
  := TransportF (EndMonoidInclusionF C X)
      (λ _, Y) (λ _, iso_symm i).

(** Restrict the transported action to its target
    endomorphism monoid. *)

(** 将运输作用限制到其目标自态射幺半群。 *)

Definition EndMonoidConjF
  : Fct B(EndMonoid C X) B(EndMonoid C Y)
  := MonoidMapF (action_map T).

(** The native arrow action uses precisely the two supplied maps. *)

(** 原生箭头作用恰用两张给定映射。 *)

Lemma end_monoid_conj_map (f : Hom X X)
  : act EndMonoidConjF f = i.1 ∘ f ∘ i.2.1.
Proof. reflexivity. Qed.

End Transport.

(** Conjugating back recovers the original endomorphism. *)

(** 用同一个逆反向共轭，恢复原自态射。 *)

Lemma end_monoid_conj_l {X Y : C}
    (i : X ≅ Y) (f : Hom X X)
  : act (EndMonoidConjF (iso_symm i))
      (act (EndMonoidConjF i) f) ≈ f.
Proof.
  rewrite !end_monoid_conj_map.
  rewrite !comp_assoc, (fst i.2.2), comp_id_r,
    <- comp_assoc, (fst i.2.2), comp_id_l. reflexivity.
Qed.

(** Apply the same argument to the inverse isomorphism. *)

(** 反向往返是在逆同构上使用同一论证。 *)

Lemma end_monoid_conj_r {X Y : C}
    (i : X ≅ Y) (f : Hom Y Y)
  : act (EndMonoidConjF i)
      (act (EndMonoidConjF (iso_symm i)) f) ≈ f.
Proof. exact (end_monoid_conj_l (iso_symm i) f). Qed.

(** Cancel the common forward arrow to compare the two actions
    without comparing inverse witnesses. *)

(** 消去共同的正向箭头即可比较两种作用，无需比较逆见证。 *)

Lemma end_monoid_conj_equiv {X Y : C}
    (i j : X ≅ Y) (H : i.1 ≈ j.1) (f : Hom X X)
  : act (EndMonoidConjF i) f ≈ act (EndMonoidConjF j) f.
Proof.
  rewrite !end_monoid_conj_map.
  apply (iso_cancel_r i).
  rewrite !comp_assoc, (fst i.2.2), H, (fst j.2.2). reflexivity.
Qed.

(** ** Composition of Specified Conjugations

    Conjugation preserves identities and composition up to the
    chosen arrow equality. *)

(** ** 指定共轭的复合

    共轭按指定态射相等保持恒等与复合。 *)

(** Conjugation by the identity acts as the original endomorphism. *)

(** 沿恒等的共轭作用为原自态射。 *)

Lemma end_monoid_conj_id (X : C)
    (f : Hom X X)
  : act (EndMonoidConjF iso_refl) f ≈ f.
Proof.
  rewrite end_monoid_conj_map, comp_id_l, comp_id_r.
  reflexivity.
Qed.

(** Composite conjugation reads the supplied
    inverses in reverse order. *)

(** 复合共轭以逆序读取给定逆。 *)

Lemma end_monoid_conj_comp {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z) (f : Hom X X)
  : act (EndMonoidConjF (iso_trans i j)) f
    ≈ act (EndMonoidConjF j) (act (EndMonoidConjF i) f).
Proof.
  rewrite !end_monoid_conj_map. cbn.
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

Section InvComparisons.
Context {X Y : C} (i : X ≅ Y).

Definition end_monoid_conj_unit_iso
  : EndMonoidConjF (iso_symm i) ∘F EndMonoidConjF i ≅N IdF.
Proof.
  apply monoid_fct_iso. exact (end_monoid_conj_l i).
Defined.

Definition end_monoid_conj_counit_iso
  : EndMonoidConjF i ∘F EndMonoidConjF (iso_symm i) ≅N IdF.
Proof.
  apply monoid_fct_iso. exact (end_monoid_conj_r i).
Defined.

Definition EndMonoidConjUnitN
  := end_monoid_conj_unit_iso.1.

Definition EndMonoidConjCounitN
  := end_monoid_conj_counit_iso.1.

End InvComparisons.

(** Compare identity, composition and equal forward maps. The selected
    inverse witnesses need not be equal. *)

(** 比较恒等、复合以及相等的正向映射，无需选定的逆见证相等。 *)

Definition end_monoid_conj_id_iso (X : C)
  : EndMonoidConjF (@iso_refl C X) ≅N IdF.
Proof.
  apply monoid_fct_iso. exact (end_monoid_conj_id X).
Defined.

Definition EndMonoidConjIdN (X : C)
  := (end_monoid_conj_id_iso X).1.

Definition end_monoid_conj_comp_iso
    {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z)
  : EndMonoidConjF (iso_trans i j)
    ≅N EndMonoidConjF j ∘F EndMonoidConjF i.
Proof.
  apply monoid_fct_iso. exact (end_monoid_conj_comp i j).
Defined.

Definition EndMonoidConjCompN {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z)
  := (end_monoid_conj_comp_iso i j).1.

Definition end_monoid_conj_eq_iso {X Y : C}
    (i j : X ≅ Y) (E : i.1 ≈ j.1)
  : EndMonoidConjF i ≅N EndMonoidConjF j.
Proof.
  apply monoid_fct_iso. exact (end_monoid_conj_equiv i j E).
Defined.

Definition EndMonoidConjEqN {X Y : C}
    (i j : X ≅ Y) (E : i.1 ≈ j.1)
  := (end_monoid_conj_eq_iso i j E).1.

(** ** Coherence for Composition and Identities *)

(** ** 复合与恒等的相干性 *)

(** Base associativity compares the two selected composites. *)

(** 基范畴结合律比较两种所选复合。 *)

Definition EndMonoidConjAssocN
    {W X Y Z : C}
    (i : W ≅ X) (j : X ≅ Y) (k : Y ≅ Z)
  : EndMonoidConjF (iso_trans (iso_trans i j) k)
    ⇒ EndMonoidConjF (iso_trans i (iso_trans j k)).
Proof.
  refine (EndMonoidConjEqN _ _ _).
  symmetry. apply comp_assoc.
Defined.

(** The two comparison paths for three isomorphisms agree. *)

(** 两条三阶段比较路径按目标 Hom 相等一致。 *)

Lemma end_monoid_conj_assoc_coherence
    {W X Y Z : C}
    (i : W ≅ X) (j : X ≅ Y) (k : Y ≅ Z)
  : (EndMonoidConjF k ∘Nl EndMonoidConjCompN i j)
    ∘Nv EndMonoidConjCompN (iso_trans i j) k
    ≈N (CompF_assoc (EndMonoidConjF k)
        (EndMonoidConjF j) (EndMonoidConjF i)).1
      ∘Nv (EndMonoidConjCompN j k ∘Nr EndMonoidConjF i)
      ∘Nv EndMonoidConjCompN i (iso_trans j k)
      ∘Nv EndMonoidConjAssocN i j k.
Proof.
  intros [].
  change (act (EndMonoidConjF k) 1 ⋅ 1 ≈S 1 ⋅ (1 ⋅ (1 ⋅ 1)))%alg.
  rewrite !unit_r. exact (act_unit (EndMonoidConjF k)).
Qed.

(** The source unit path includes the right functor unitor. *)

(** 源侧单位路径包含函子右单位比较。 *)

Lemma end_monoid_conj_id_l_coherence
    {X Y : C}
    (i : X ≅ Y)
  : (CompF_id_r (EndMonoidConjF i)).1
    ∘Nv (EndMonoidConjF i ∘Nl EndMonoidConjIdN X)
    ∘Nv EndMonoidConjCompN iso_refl i
    ≈N EndMonoidConjEqN (iso_trans iso_refl i) i (comp_id_r i.1).
Proof.
  intros [].
  change (1 ⋅ (act (EndMonoidConjF i) 1 ⋅ 1) ≈S 1)%alg.
  rewrite unit_l, unit_r. exact (act_unit (EndMonoidConjF i)).
Qed.

(** The target unit path includes the left functor unitor. *)

(** 目标侧单位路径包含函子左单位比较。 *)

Lemma end_monoid_conj_id_r_coherence
    {X Y : C}
    (i : X ≅ Y)
  : (CompF_id_l (EndMonoidConjF i)).1
    ∘Nv (EndMonoidConjIdN Y ∘Nr EndMonoidConjF i)
    ∘Nv EndMonoidConjCompN i iso_refl
    ≈N EndMonoidConjEqN (iso_trans i iso_refl) i (comp_id_l i.1).
Proof.
  intros [].
  change (1 ⋅ (1 ⋅ 1) ≈S (1 : EndMonoid C Y))%alg.
  rewrite !unit_l. reflexivity.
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

#[program]
Definition EndMonoidConjChangeN
    (i j : X ≅ Y)
  : EndMonoidConjF i ⇒ EndMonoidConjF j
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

Definition end_monoid_conj_change_iso
    (i j : X ≅ Y)
  : EndMonoidConjF i ≅N EndMonoidConjF j
  := (EndMonoidConjChangeN i j;
      λ _, (iso_trans (iso_symm i) j).2).

(** *** Coherence under Change

    Composition uses [NatEq] and requires no equality of witnesses. *)

(** *** 改变同构的相干性

    比较按 NatEq 复合，无需逆记录相等。 *)

(** Changing to the same isomorphism gives the identity. *)

(** 改为同一指定同构给出恒等比较。 *)

Lemma end_monoid_conj_change_id (i : X ≅ Y)
  : EndMonoidConjChangeN i i ≈N IdN.
Proof. intros []. exact (snd i.2.2). Qed.

(** Consecutive changes agree with the direct change. *)

(** 连续改变与直接改变一致。 *)

Lemma end_monoid_conj_change_comp
    (i j k : X ≅ Y)
  : EndMonoidConjChangeN j k
    ∘Nv EndMonoidConjChangeN i j
    ≈N EndMonoidConjChangeN i k.
Proof.
  intros [].
  change ((k.1 ∘ j.2.1) ∘ (j.1 ∘ i.2.1) ≈ k.1 ∘ i.2.1).
  rewrite comp_assoc, <- (comp_assoc j.2.1 j.1), (fst j.2.2), comp_id_l.
  reflexivity.
Qed.

(** Equal forward maps recover the identity-component comparison. *)

(** 在正向态射相等时，此比较与恒等分量比较一致。 *)

Lemma end_monoid_conj_change_eq
    (i j : X ≅ Y) (E : i.1 ≈ j.1)
  : EndMonoidConjChangeN i j ≈N EndMonoidConjEqN i j E.
Proof.
  intros []. change (j.1 ∘ i.2.1 ≈ id[Y]).
  rewrite <- E. exact (snd i.2.2).
Qed.

End Change.

End Conjugation.
