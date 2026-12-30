From Stdlib Require Import
  Arith.PeanoNat.
From Cats Require Export
  DomainTheory.Core.
From Cats Require Import
  DomainTheory.Function.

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
  : is_directed approx
  := chain_directed approx approx_step.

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

(** ** Continuous Choice of Least Fixed Points

    The diagonal of a directed family of maps and their least
    fixed points suffices to compute the join of evaluations. *)

(** ** 最小不动点的连续选取

    对于有向函数族及其最小不动点，只需用对角族计算求值的上确界。 *)

Section Operator.
Universes u i.
Constraint i < u.
Context (D : DCPO@{u u u i}) `{!HasBottom D}.

Lemma kleene_mono (f g : ScottExp D D) (p : f ≤ g)
  : kleene f ≤ kleene g.
Proof.
  apply kleene_leq.
  exact (leq_trans _ _ _ (p _) (kleene_prefixed g)).
Qed.

Definition ScottFix
  : ScottMap (ScottExp D D) D.
Proof.
  refine (MakeScottMap (λ f, kleene f) _).
  constructor; [exact kleene_mono |].
  intros I f h.
  assert (d : is_directed (λ j, kleene (f j))).
  { split; [exact (fst h)|]. intros j k.
    destruct (snd h j k) as [l [p q]]. exists l.
    exact (kleene_mono _ _ p, kleene_mono _ _ q). }
  split.
  - intro j. exact (kleene_mono _ _ (leq_djoin f h j)).
  - intros z b.
    refine (leq_trans _ _ _ _ (djoin_leq _ d z b)).
    apply kleene_leq.
    assert (both : ∀ j k, ∃ l,
      f j ≤ f l ∧ kleene (f k) ≤ kleene (f l)).
    { intros j k. destruct (snd h j k) as [l [p q]].
      exists l. exact (p, kleene_mono _ _ q). }
    apply (snd (eval_join f _ h d both)).
    intro j. exact (leq_trans _ _ _ (kleene_prefixed (f j))
      (leq_djoin _ d j)).
Defined.

Lemma ScottFix_id : ScottFix (ScottId D) ≈S ⊥.
Proof.
  apply leq_antisym; [apply kleene_leq; apply bottom_leq|].
  apply bottom_leq.
Qed.

End Operator.
