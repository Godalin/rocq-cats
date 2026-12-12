From Cats Require Export Algebra.Monoid.ConjugationComposition.
From Cats Require Import Cat.Core Cat.Functor.Core Cat.Natural.

(** * Changing the Specified Conjugating Isomorphism

    Any two parallel object isomorphisms induce naturally isomorphic
    conjugation functors. The comparison is generally not the identity;
    it does not identify the conjugation actions by specified arrow equality. *)

(** * 改变指定共轭同构

    任意两条平行对象同构诱导自然同构的共轭函子。比较通常不是恒等；
    它不把共轭作用按指定态射相等等同起来。 *)

(** ** Explicit Comparison and Reverse

    Work in an arbitrary category, using only the two supplied inverses. *)

(** ** 显式比较及反向

    在任意范畴中工作，仅使用两份给定逆。 *)

Section Change.
Context {C : Cat} {X Y : C} (i j : X ≅ Y).

(** Change from conjugation by [i] to conjugation by [j] using [j] after
    the stored reverse of [i]. *)

(** 使用 [j] 复合 [i] 的所存反向，从沿 [i] 的共轭改为沿 [j] 的共轭。 *)

Program Definition EndMonoidConjugationChangeN
  : EndMonoidConjugationF i ⇒ EndMonoidConjugationF j
  := MakeNat {|nt _ := j.1 ∘ i.2.1|} {|nat_naturality := _|}.
Next Obligation.
  change (@HomEq C Y Y
    (@comp C Y Y Y (j.1 ∘ i.2.1) (i.1 ∘ f ∘ i.2.1))
    (@comp C Y Y Y (j.1 ∘ f ∘ j.2.1) (j.1 ∘ i.2.1))).
  rewrite !comp_assoc, <- (comp_assoc i.2.1 i.1),
    <- (comp_assoc j.2.1 j.1), (fst i.2.2), (fst j.2.2), !comp_id_l.
  reflexivity.
Qed.

(** Retain the explicit reverse component [i] after the stored reverse of [j]. *)

(** 保留显式逆分量：[i] 复合 [j] 的所存反向。 *)

Program Definition end_monoid_conjugation_change_iso
  : EndMonoidConjugationF i ≅N EndMonoidConjugationF j
  := (EndMonoidConjugationChangeN; λ _, (i.1 ∘ j.2.1; _)).
Next Obligation.
  split.
  - change ((i.1 ∘ j.2.1) ∘ (j.1 ∘ i.2.1) ≈ id[Y]).
    rewrite comp_assoc, <- (comp_assoc j.2.1 j.1), (fst j.2.2), comp_id_l.
    exact (snd i.2.2).
  - change ((j.1 ∘ i.2.1) ∘ (i.1 ∘ j.2.1) ≈ id[Y]).
    rewrite comp_assoc, <- (comp_assoc i.2.1 i.1), (fst i.2.2), comp_id_l.
    exact (snd j.2.2).
Qed.

End Change.

(** ** Specified Coherence

    The comparisons compose by NatEq, without equality of inverse records. *)

(** ** 指定相干性

    比较按 NatEq 复合，无需逆记录相等。 *)

Section Coherence.
Context {C : Cat} {X Y : C}.

(** Changing to the same specified isomorphism is the identity comparison. *)

(** 改为同一指定同构给出恒等比较。 *)

Lemma end_monoid_conjugation_change_id (i : X ≅ Y)
  : EndMonoidConjugationChangeN i i ≈N IdN.
Proof. intros []. exact (snd i.2.2). Qed.

(** Consecutive changes agree with the direct change. *)

(** 连续改变与直接改变一致。 *)

Lemma end_monoid_conjugation_change_comp (i j k : X ≅ Y)
  : (EndMonoidConjugationChangeN j k ∘Nv EndMonoidConjugationChangeN i j) ≈N
      EndMonoidConjugationChangeN i k.
Proof.
  intros [].
  change ((k.1 ∘ j.2.1) ∘ (j.1 ∘ i.2.1) ≈ k.1 ∘ i.2.1).
  rewrite comp_assoc, <- (comp_assoc j.2.1 j.1), (fst j.2.2), comp_id_l.
  reflexivity.
Qed.

(** Under forward-arrow equality, this is the accepted identity-component comparison. *)

(** 在正向态射相等时，此比较与已接收的恒等分量比较一致。 *)

Lemma end_monoid_conjugation_change_eq (i j : X ≅ Y) (E : i.1 ≈ j.1)
  : EndMonoidConjugationChangeN i j ≈N EndMonoidConjugationEqN i j E.
Proof.
  intros []. change (j.1 ∘ i.2.1 ≈ id[Y]).
  rewrite <- E. exact (snd i.2.2).
Qed.

End Coherence.
