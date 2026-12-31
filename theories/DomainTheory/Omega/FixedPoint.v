From Stdlib Require Import
  Arith.PeanoNat.
From Cats.DomainTheory.Omega Require Export
  Function.

#[local]
Open Scope order_scope.

(** * Kleene Iteration

    Only the orbit of bottom needs a join. The map need not
    preserve bottom, and no directed joins are assumed. *)

(** * Kleene 迭代

    只需要底元素的迭代链有上确界。映射无须保底，
    也无须假设任意有向族存在上确界。 *)

Section Iteration.
Context {D : OmegaCPO} `{!HasBottom D} (f : OmegaMap D D).

Definition omega_approx (n : nat)
  : D
  := Nat.iter n f ⊥.

Lemma omega_approx_step
  : is_omega_chain omega_approx.
Proof.
  intro n. induction n.
  - apply bottom_leq.
  - exact (omega_mono (f := f) _ _ IHn).
Qed.

Definition omega_kleene
  : D
  := omega_join omega_approx omega_approx_step.

(** Every pre-fixed point bounds the approximants. *)

(** 每个前不动点都是所有逼近元的上界。 *)

Lemma omega_kleene_leq (x : D) (h : f x ≤ x)
  : omega_kleene ≤ x.
Proof.
  apply omega_join_leq. intro n. induction n.
  - apply bottom_leq.
  - exact (leq_trans _ _ _ (omega_mono (f := f) _ _ IHn) h).
Qed.

Lemma omega_kleene_prefixed
  : f omega_kleene ≤ omega_kleene.
Proof.
  apply (snd (omega_continuous (f := f) _ omega_approx_step)).
  intro n. exact (leq_omega_join _ omega_approx_step (S n)).
Qed.

Lemma omega_kleene_fixed
  : f omega_kleene ≈S omega_kleene.
Proof.
  apply leq_antisym; [exact omega_kleene_prefixed|].
  apply omega_kleene_leq.
  exact (omega_mono (f := f) _ _ omega_kleene_prefixed).
Qed.

End Iteration.

(** ** Continuity of the Least Fixed Point Operator

    The join of the fixed points is pre-fixed for the
    pointwise join of the maps by joint continuity of evaluation. *)

(** ** 最小不动点算子的连续性

    由求值的联合连续性，各映射不动点的上确界是映射逐点
    上确界的前不动点。 *)

Section Operator.
Context (D : OmegaCPO) `{!HasBottom D}.

Lemma omega_kleene_mono (f g : OmegaExp D D) (p : f ≤ g)
  : omega_kleene f ≤ omega_kleene g.
Proof.
  apply omega_kleene_leq.
  exact (leq_trans _ _ _ (p _) (omega_kleene_prefixed g)).
Qed.

(** A common criterion for chain and directed continuity.
    Suppose [g] bounds the maps and [x] is the join of their
    least fixed points. If evaluation at [x] is computed on
    the diagonal, then [x] is pre-fixed for [g]. *)

(** 链连续性与有向连续性的共同判据。设 [g] 是映射族的上界，
    [x] 是各映射最小不动点的上确界。若 [g] 在 [x] 处的求值
    可由对角族计算，则 [x] 是 [g] 的前不动点。 *)

Lemma omega_kleene_join {I : Type} (f : I → OmegaExp D D)
    (g : OmegaExp D D) (x : D) (upper : ∀ i, f i ≤ g)
    (join : is_ajoin (λ i, omega_kleene (f i)) x)
    (diag : is_ajoin (λ i, f i (omega_kleene (f i))) (g x))
  : is_ajoin (λ i, omega_kleene (f i)) (omega_kleene g).
Proof.
  split.
  - intro i. exact (omega_kleene_mono _ _ (upper i)).
  - intros z b. change (omega_kleene g ≤ z). transitivity x.
    + apply omega_kleene_leq. apply (snd diag). intro i.
      exact (leq_trans _ _ _ (omega_kleene_prefixed (f i))
        (fst join i)).
    + exact (snd join z b).
Qed.

Definition OmegaFix
  : OmegaMap (OmegaExp D D) D.
Proof.
  refine (MakeOmegaMap (λ f, omega_kleene f) _).
  constructor; [exact omega_kleene_mono|].
  intros f h.
  assert (d : is_omega_chain (λ n, omega_kleene (f n))).
  { intro n. exact (omega_kleene_mono _ _ (h n)). }
  exact (omega_kleene_join f (omega_join f h) (omega_join _ d)
    (leq_omega_join f h) (omega_join_universal _ d)
    (omega_eval_join f _ h d)).
Defined.

Lemma OmegaFix_id
  : OmegaFix (OmegaId D) ≈S ⊥.
Proof.
  apply leq_antisym; [apply omega_kleene_leq; apply bottom_leq|].
  apply bottom_leq.
Qed.

End Operator.
