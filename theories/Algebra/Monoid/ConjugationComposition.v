From Cats Require Export Algebra.Monoid.Conjugation.
From Cats Require Import Cat.Core Cat.Functor.Core Cat.Natural.

(** * Composition of Specified Conjugations

    Conjugation respects identities and composition up to specified equality.
    Natural comparisons keep unit components and their same unit inverses. *)

(** * 指定共轭的复合

    共轭按指定相等保持恒等与复合。自然比较保留单位分量及其同一个单位逆。 *)

(** Conjugation by the identity acts as the original endomorphism. *)

(** 沿恒等的共轭作用为原自态射。 *)

Lemma end_monoid_conjugation_id {C : Cat} (X : C) (f : Hom X X)
  : @fmap _ _ (EndMonoidConjugationF (@iso_refl C X)) tt tt f ≈ f.
Proof.
  change ((id[X] ∘ f ∘ id[X]) ≈ f).
  rewrite comp_id_l, comp_id_r. reflexivity.
Qed.

(** Composite conjugation reads the supplied inverses in reverse order. *)

(** 复合共轭以逆序读取给定逆。 *)

Lemma end_monoid_conjugation_comp {C : Cat} {X Y Z : C}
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

    Use the endomorphism categories without choosing any groupoid structure. *)

(** ** 自然比较

    使用自态射范畴，不选择任何群胚结构。 *)

Section Comparisons.
Context {C : Cat}.

(** Unit components compare identity conjugation with the identity functor. *)

(** 单位分量比较恒等共轭与恒等函子。 *)

Program Definition EndMonoidConjugationIdN (X : C)
  : EndMonoidConjugationF (@iso_refl C X) ⇒ IdF
  := MakeNat {|nt _ := id[X]|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq C X X
    (@comp C X X X id[X] (@fmap _ _ (EndMonoidConjugationF (@iso_refl C X)) tt tt f))
    (@comp C X X X f id[X])).
  rewrite comp_id_l, comp_id_r. apply end_monoid_conjugation_id.
Qed.

(** Retain the identity inverse of each comparison component. *)

(** 保留每个比较分量的恒等逆。 *)

Definition end_monoid_conjugation_id_iso (X : C)
  : EndMonoidConjugationF (@iso_refl C X) ≅N IdF.
Proof.
  exists (EndMonoidConjugationIdN X). intros []. exists id[X].
  split; exact (@comp_id_l C X X id[X]).
Defined.

(** Unit components compare composite and successive conjugation. *)

(** 单位分量比较复合共轭与逐次共轭。 *)

Program Definition EndMonoidConjugationCompN {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z)
  : EndMonoidConjugationF (iso_trans i j) ⇒
      (EndMonoidConjugationF j ∘F EndMonoidConjugationF i)
  := MakeNat {|nt _ := id[Z]|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq C Z Z
    (@comp C Z Z Z id[Z] (@fmap _ _ (EndMonoidConjugationF (iso_trans i j)) tt tt f))
    (@comp C Z Z Z (@fmap _ _ (EndMonoidConjugationF j) tt tt
      (@fmap _ _ (EndMonoidConjugationF i) tt tt f)) id[Z])).
  rewrite comp_id_l, comp_id_r. apply end_monoid_conjugation_comp.
Qed.

(** Keep the same unit as the selected inverse comparison. *)

(** 保留同一个单位作为所选反向比较。 *)

Definition end_monoid_conjugation_comp_iso {X Y Z : C}
    (i : X ≅ Y) (j : Y ≅ Z)
  : EndMonoidConjugationF (iso_trans i j) ≅N
      (EndMonoidConjugationF j ∘F EndMonoidConjugationF i).
Proof.
  exists (EndMonoidConjugationCompN i j). intros []. exists id[Z].
  split; exact (@comp_id_l C Z Z id[Z]).
Defined.

End Comparisons.

(** ** Coherence of the Comparisons

    Equal forward arrows give identity-component comparisons, even when
    their selected inverse witnesses differ. Composition coherence retains
    the base associativity and both functor-composition boundaries. *)

(** ** 比较的相干性

    正向箭头相等给出恒等分量比较，即使选定逆见证不同。复合相干性保留
    基范畴结合律和两端的函子复合边界。 *)

Section Coherence.
Context {C : Cat}.

(** Compare selected isomorphisms through forward-arrow equality alone. *)

(** 仅通过正向箭头相等比较选定同构。 *)

Program Definition EndMonoidConjugationEqN {X Y : C}
    (i j : X ≅ Y) (E : i.1 ≈ j.1)
  : EndMonoidConjugationF i ⇒ EndMonoidConjugationF j
  := MakeNat {|nt _ := id[Y]|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq C Y Y
    (@comp C Y Y Y id[Y] (@fmap _ _ (EndMonoidConjugationF i) tt tt f))
    (@comp C Y Y Y (@fmap _ _ (EndMonoidConjugationF j) tt tt f) id[Y])).
  rewrite comp_id_l, comp_id_r. exact (end_monoid_conjugation_equiv i j E f).
Qed.

(** Its inverse is the same native identity, not an equality of witnesses. *)

(** 其逆为同一原生恒等，而非见证的相等。 *)

Definition end_monoid_conjugation_eq_iso {X Y : C}
    (i j : X ≅ Y) (E : i.1 ≈ j.1)
  : EndMonoidConjugationF i ≅N EndMonoidConjugationF j.
Proof.
  exists (EndMonoidConjugationEqN i j E). intros []. exists id[Y].
  split; exact (@comp_id_l C Y Y id[Y]).
Defined.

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

(** The two three-stage comparison paths agree in the target Hom equality. *)

(** 两条三阶段比较路径按目标 Hom 相等一致。 *)

Lemma end_monoid_conjugation_assoc_coherence {W X Y Z : C}
    (i : W ≅ X) (j : X ≅ Y) (k : Y ≅ Z)
  : (WhiskerLN (EndMonoidConjugationF k) (EndMonoidConjugationCompN i j) ∘Nv
      EndMonoidConjugationCompN (iso_trans i j) k) ≈N
    ((CompF_assoc (EndMonoidConjugationF k) (EndMonoidConjugationF j)
        (EndMonoidConjugationF i)).1 ∘Nv
      (WhiskerRN (EndMonoidConjugationCompN j k) (EndMonoidConjugationF i) ∘Nv
        (EndMonoidConjugationCompN i (iso_trans j k) ∘Nv
          EndMonoidConjugationAssocN i j k))).
Proof.
  intros [].
  change (@HomEq C Z Z
    (@comp C Z Z Z (@fmap _ _ (EndMonoidConjugationF k) tt tt id[Y]) id[Z])
    (@comp C Z Z Z id[Z] (@comp C Z Z Z id[Z] (@comp C Z Z Z id[Z] id[Z])))).
  assert (E : @fmap _ _ (EndMonoidConjugationF k) tt tt id[Y] ≈ id[Z]).
  { exact (@fmap_id _ _ _ _ (isFct (EndMonoidConjugationF k)) tt). }
  rewrite E, !comp_id_l. reflexivity.
Qed.

(** The source unit path includes the right functor unitor. *)

(** 源侧单位路径包含函子右单位比较。 *)

Lemma end_monoid_conjugation_id_l_coherence {X Y : C} (i : X ≅ Y)
  : ((CompF_id_r (EndMonoidConjugationF i)).1 ∘Nv
      (WhiskerLN (EndMonoidConjugationF i) (EndMonoidConjugationIdN X) ∘Nv
        EndMonoidConjugationCompN (@iso_refl C X) i)) ≈N
    EndMonoidConjugationEqN (iso_trans (@iso_refl C X) i) i
      (@comp_id_r C X Y i.1).
Proof.
  intros [].
  change (@HomEq C Y Y
    (@comp C Y Y Y id[Y]
      (@comp C Y Y Y (@fmap _ _ (EndMonoidConjugationF i) tt tt id[X]) id[Y])) id[Y]).
  assert (E : @fmap _ _ (EndMonoidConjugationF i) tt tt id[X] ≈ id[Y]).
  { exact (@fmap_id _ _ _ _ (isFct (EndMonoidConjugationF i)) tt). }
  rewrite E, !comp_id_l. reflexivity.
Qed.

(** The target unit path includes the left functor unitor. *)

(** 目标侧单位路径包含函子左单位比较。 *)

Lemma end_monoid_conjugation_id_r_coherence {X Y : C} (i : X ≅ Y)
  : ((CompF_id_l (EndMonoidConjugationF i)).1 ∘Nv
      (WhiskerRN (EndMonoidConjugationIdN Y) (EndMonoidConjugationF i) ∘Nv
        EndMonoidConjugationCompN i (@iso_refl C Y))) ≈N
    EndMonoidConjugationEqN (iso_trans i (@iso_refl C Y)) i
      (@comp_id_l C X Y i.1).
Proof.
  intros [].
  change (@HomEq C Y Y
    (@comp C Y Y Y id[Y] (@comp C Y Y Y id[Y] id[Y])) id[Y]).
  rewrite !comp_id_l. reflexivity.
Qed.

End Coherence.
