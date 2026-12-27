From Stdlib Require Import Arith.PeanoNat.
From Cats.DomainTheory Require Export Core.

#[local]
Open Scope order_scope.

(** * Kleene's Fixed Point Theorem

    Iterating a Scott continuous endomap from the least element
    gives an increasing sequence. Its directed join is the least
    pre-fixed point and is fixed. No arbitrary meets are needed. *)

(** * Kleene 不动点定理

    从最小元开始迭代 Scott 连续自映射得到递增序列。
    它的有向上确界是最小前不动点，也是一个不动点。
    整个构造无须任意下确界。 *)

Section Iteration.
Universes i.
Context {D : DCPO@{_ _ _ i}} `{!HasBottom D} (f : ScottMap D D).

Definition approx (n : nat)
  : D
  := Nat.iter n f ⊥.

Lemma approx_step (n : nat)
  : approx n ≤ approx (S n).
Proof.
  induction n.
  - apply bottom_leq.
  - exact (scott_mono (f := f) _ _ IHn).
Qed.

Definition approx_directed
  : is_directed approx.
Proof.
  assert (b : ∀ m n, approx n ≤ approx (m + n)).
  { intros m n. induction m; [reflexivity|].
    exact (leq_trans _ _ _ IHm (approx_step (m + n))). }
  split; [exact O |]. intros i j. exists (i + j)%nat.
  split; [rewrite Nat.add_comm |]; apply b.
Defined.

Definition kleene
  : D
  := djoin (HasDJoin := DCPO_hasDJoin D) approx approx_directed.

Lemma kleene_leq (x : D) (h : f x ≤ x)
  : kleene ≤ x.
Proof.
  apply djoin_leq. intro n. induction n.
  - apply bottom_leq.
  - exact (leq_trans _ _ _ (scott_mono (f := f) _ _ IHn) h).
Qed.

Lemma kleene_prefixed : f kleene ≤ kleene.
Proof.
  apply (snd (scott_join (f := f) approx approx_directed)).
  intro n. exact (leq_djoin approx approx_directed (S n)).
Qed.

Lemma kleene_fixed : f kleene ≈S kleene.
Proof.
  apply leq_antisym; [exact kleene_prefixed|].
  apply kleene_leq. exact (scott_mono (f := f) _ _ kleene_prefixed).
Qed.

End Iteration.
