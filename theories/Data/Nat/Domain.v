From Stdlib Require Import
  Arith.PeanoNat.
From Cats.Data.Nat Require Export
  Lattice.
From Cats.DomainTheory.DCPO Require Export
  Ideal
  Scott
  FixedPoint.

#[local]
Open Scope order_scope.

(** * Finite Observations and Infinity

    Complete the natural number chain by ideals. Infinity is
    the join of the finite stages. We do not assume that every
    ideal can be decided to be finite or infinite. *)

(** * 有限观察与无穷

    对自然数链取理想完备化。无穷是所有有限阶段的上确界。
    不假定可以判定任意理想是有限的还是无穷的。 *)

Definition NatDomain
  : AlgebraicDCPO@{_ _ _ Set}
  := IdealDomain (P := NatPoset).

Definition finite_stage (n : nat)
  : NatDomain
  := principal (P := NatPoset) n.

Definition finite_directed
  : is_directed finite_stage.
Proof.
  split; [exact O |]. intros n m. exists (Nat.max n m). split.
  - apply (snd (principal_order (P := NatPoset) n _)).
    exact (nat_le_of_le (Nat.le_max_l n m)).
  - apply (snd (principal_order (P := NatPoset) m _)).
    exact (nat_le_of_le (Nat.le_max_r n m)).
Defined.

Definition infinity
  : NatDomain
  := djoin finite_stage finite_directed.

Definition leq_infinity (A : NatDomain) : A ≤ infinity
  := λ n _, (n; nat_le_refl n).

Lemma finite_compact (n : nat) : is_compact (finite_stage n).
Proof. exact (principal_compact (P := NatPoset) n). Qed.

Lemma infinity_not_compact : is_compact infinity → Empty_set.
Proof.
  intro k. destruct (k nat finite_stage finite_directed
    (reflexivity infinity)) as [n p].
  pose proof (p (S n) (S n; nat_le_refl (S n))) as e.
  destruct (Nat.nle_succ_diag_l n (nat_le_to_le e)).
Qed.

(** Every Scott observation of infinity already succeeds at
    a finite stage. The principal upper set of infinity is
    Alexandrov open but fails this Scott test. *)

(** 对无穷的任何 Scott 开观察在某个有限阶段便已成立。
    无穷的主上集是 Alexandrov 开集，却不满足此 Scott 条件。 *)

Definition finite_observation (U : OpenSet (ScottSpace NatDomain))
    (h : U infinity)
  : ∃ n, U (finite_stage n)
  := snd (@openness _ U _) nat finite_stage finite_directed h.

Lemma infinity_alex_open
  : is_open (AlexSpace NatDomain) (λ y, infinity ≤ y).
Proof. exact (PrincipalUpper_open infinity). Qed.

Lemma infinity_not_scott
  : is_open (ScottSpace NatDomain) (λ y, infinity ≤ y) → Empty_set.
Proof.
  intro h. apply infinity_not_compact.
  exact (snd (compact_iff_open infinity) h).
Qed.

(** ** Successor at the Limit

    Extend successor from the finite stages by the universal
    property. Its Kleene approximants are the finite stages,
    and its least fixed point is infinity. *)

(** ** 极限处的后继

    用泛性质从有限阶段延拓后继。其 Kleene 逼近元恰为各有限
    阶段，故其最小不动点为无穷。 *)

Definition NatDomain_HasBottom
  : HasBottom NatDomain
  := IdealCompletion_HasBottom (P := NatLatticeWithBottom).

#[local]
Existing Instance NatDomain_HasBottom.

Definition stage_succ_mono
  : is_monotone NatPoset NatDomain (λ n, finite_stage (S n))
  := λ n m h, snd (principal_order (P := NatPoset) _ _)
      (succ_monotone n m h).

Definition DomainSucc
  : ScottMap NatDomain NatDomain
  := IdealExt _ stage_succ_mono.

Lemma DomainSucc_approx (n : nat)
  : approx DomainSucc n ≈S finite_stage n.
Proof.
  induction n; [reflexivity|].
  change (DomainSucc (approx DomainSucc n) ≈S finite_stage (S n)).
  rewrite IHn. exact (IdealExt_β _ stage_succ_mono n).
Qed.

Lemma DomainSucc_kleene : kleene DomainSucc ≈S infinity.
Proof. apply djoin_ext. exact DomainSucc_approx. Qed.

Lemma DomainSucc_infinity : DomainSucc infinity ≈S infinity.
Proof. rewrite <- DomainSucc_kleene. apply kleene_fixed. Qed.
