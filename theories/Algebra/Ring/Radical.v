From Stdlib Require Import Arith.PeanoNat.
From Cats.Algebra.Ring Require Export Prime.
From Cats.Data.Nat Require Export Semiring.
From Cats.Set.Closure Require Import Core.

#[local]
Open Scope ring_scope.

(** * The Radical of an Ideal

    A witness records a power in the ideal. To add two
    elements, consume one factor of their sum at a time.
    A common multiplier keeps track of the factors already
    consumed, so the proof needs no binomial coefficients. *)

(** * 理想的根

    见证给出落在理想中的幂。证明加法封闭时，逐次展开和的
    一个因子。用公共乘子记录已展开的因子，无须二项式系数。 *)

Section Sum.
Context {R : CommRing} (I : Ideal R) (a b : R).

Lemma power_sum_mem (m n : nat) (z : R)
    (p : I (z ⋅ power a m)) (q : I (z ⋅ power b n))
  : I (z ⋅ power (a + b) (m + n)).
Proof.
  revert n z p q. induction m as [|m ih]; intros n.
  - intros z p _. change (I (z ⋅ 1)) in p.
    rewrite unit_r in p. exact (ideal_mul_r _ z p).
  - induction n as [|n j]; intros z p q.
    + change (I (z ⋅ 1)) in q.
      rewrite unit_r in q. exact (ideal_mul_r _ z q).
    + change (I (z ⋅ ((a + b) ⋅ power (a + b) (m + S n)))).
      rewrite <- assoc, mul_add_l, mul_add_r.
      apply (@subgroup_bop _ I _).
      * apply ih.
        -- rewrite assoc. exact p.
        -- rewrite assoc, comm_l. exact (ideal_mul_l a _ q).
      * rewrite Nat.add_succ_r. apply j.
        -- rewrite assoc, comm_l. exact (ideal_mul_l b _ p).
        -- rewrite assoc. exact q.
Qed.

End Sum.

(** ** Closure on the Ideal Poset

    Flattening multiplies the two exponents. The exponent zero
    is harmless since any ideal containing one is the whole ring. *)

(** ** 理想偏序上的闭包

    两次取根可通过两个指数相乘而压平。允许零次幂，因为包含一
    的理想就是整个环。 *)

Section Radical.
Context {R : CommRing}.
Let A := RingIdealPoset R.

Definition Radical (I : A)
  : A.
Proof.
  refine (MakeIdeal R (λ x : R, ∃ n : nat, I (power x n)) _ _).
  - constructor.
    + intros x y e. split; intros [n p]; exists n.
      * rewrite <- e. exact p.
      * rewrite e. exact p.
    + exists 1%nat. change (I ((0 : R) ⋅ 1)).
      rewrite unit_r. exact (@subgroup_unit _ I _).
    + intros x y [m p] [n q]. exists (m + n)%nat.
      pose proof (power_sum_mem I x y m n 1) as h.
      rewrite !unit_l in h. exact (h p q).
    + intros x [n p]. exists n.
      pose proof (ideal_mul_l (power (M := R) (-(1 : R)) n) _ p) as k.
      rewrite <- (power_mul (M := R) (-(1 : R)) x n) in k.
      rewrite (neg_mul (1 : R) x), unit_l in k. exact k.
  - constructor; intros a x [n p]; exists n.
    + change (I (power (M := R) (a ⋅ x) n)).
      rewrite (power_mul (M := R) a x n). exact (ideal_mul_l _ _ p).
    + change (I (power (M := R) (x ⋅ a) n)).
      rewrite (power_mul (M := R) x a n). exact (ideal_mul_r _ _ p).
Defined.

Definition RadicalClos
  : Clos (@leq A _).
Proof.
  refine (MakeClos Radical _). constructor.
  - intros I J h x [n p]. exists n. exact (h _ p).
  - intros I x p. exists 1%nat. change (I (x ⋅ 1)).
    rewrite unit_r. exact p.
  - intros I x [n [m p]]. exists (m * n)%nat.
    rewrite <- power_power. exact p.
Defined.

End Radical.

(** ** Comparison with the Prime Closure

    Every prime is closed under taking roots, so passing to
    the radical preserves the vanishing locus. The reverse
    inclusion of closures would require enough prime ideals. *)

(** ** 与素理想交闭包的比较

    每个素理想对取根封闭，因而取根不改变零点集。
    两个闭包之间的反向包含还需要足够多的素理想。 *)

Section PrimeRoots.
Context {R : CommRing}.

Lemma prime_power (P : PrimePoset R) (x : R) (n : nat)
    (h : P (power x n))
  : P x.
Proof.
  induction n as [|n ih].
  - destruct (avoids_one P h).
  - destruct (@prime_factor R P _ x (power x n) h) as [p|p].
    + exact p.
    + exact (ih p).
Qed.

Lemma Radical_vanishing (I : Ideal R) (P : PrimePoset R)
  : vanishing (Radical (R := R) I) P ↔ vanishing I P.
Proof.
  split.
  - intros h a p. exact (h a (closure_inflate
      (RadicalClos (R := R)) I a p)).
  - intros h a [n p]. exact (prime_power P a n (h _ p)).
Qed.

Lemma Radical_PrimeClos (I : RingIdealPoset R)
  : @leq (RingIdealPoset R) _ (Radical (R := R) I) (PrimeClos R I).
Proof.
  intros a p P q. exact (snd (Radical_vanishing I P) q a p).
Qed.

End PrimeRoots.
