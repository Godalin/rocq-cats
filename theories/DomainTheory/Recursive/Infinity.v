From Stdlib Require Import
  Arith.PeanoNat.
From Cats.DomainTheory.Recursive Require Export
  Bilimit.

#[local]
Open Scope order_scope.

(** * Changing Towers

    Discarding the first stage preserves the bilimit. Applying
    the self-map construction also preserves it, by approximating
    both input and output at a common finite stage. *)

(** * 变换嵌入投影塔

    去掉首层保持双极限。自映射域构造也保持双极限，
    关键在于可用同一个有限阶段同时逼近输入和输出。 *)

Section ChangingTowers.
Universes u i.
Constraint i < u.
Context {X : nat → DCPO@{u u u i}} {s : Steps X}
    {D : DCPO@{u u u i}} {b : ∀ n, EPPair (X n) D}
    (hb : IsBilimit X s D b).

Lemma tail_bilimit
  : IsBilimit (tail X) (next_steps s) D (λ n, b (S n)).
Proof.
  constructor.
  - exact (λ n, @leg_embed _ _ _ _ hb (S n)).
  - exact (λ n, @leg_proj _ _ _ _ hb (S n)).
  - intro x. split; [intro n; apply ep_bound|].
    intros z h. apply (snd (@leg_density _ _ _ _ hb x)).
    intro n. exact (transitivity (stage_approx_step hb x n) (h n)).
Qed.

Lemma end_density (f : ScottExp D D)
  : is_ajoin (λ n, embed (EndEP (b n)) (proj (EndEP (b n)) f)) f.
Proof.
  split; [intro n; apply ep_bound|].
  intros g h x.
  apply (snd (scott_preserves f _ (stage_approx_directed hb x) x
    (@leg_density _ _ _ _ hb x))). intro j.
  apply (snd (@leg_density _ _ _ _ hb (f (stage_approx (b := b) j x)))).
  intro k.
  refine (leq_trans _ _ _ _ (h (j + k)%nat x)).
  refine (leq_trans _ _ _ (chain_le _ (stage_approx_step hb _) j k) _).
  apply (scott_mono (f := stage_approx (b := b) (j + k)%nat)).
  apply (scott_mono (f := f)).
  rewrite Nat.add_comm. exact (chain_le _ (stage_approx_step hb x) k j).
Qed.

Lemma end_bilimit
  : IsBilimit (λ n, ScottExp (X n) (X n)) (λ n, EndEP (s n))
      (ScottExp D D) (λ n, EndEP (b n)).
Proof.
  constructor.
  - intros n f.
    apply ScottExp_ext. intro y.
    change (embed (b (S n)) (embed (s n)
      (f (proj (s n) (proj (b (S n)) y))))
      ≈S embed (b n) (f (proj (b n) y))).
    rewrite (@leg_embed _ _ _ _ hb n),
        (@leg_proj _ _ _ _ hb n). reflexivity.
  - intros n f.
    apply ScottExp_ext. intro x.
    change (proj (s n) (proj (b (S n))
      (f (embed (b (S n)) (embed (s n) x))))
      ≈S proj (b n) (f (embed (b n) x))).
    rewrite (@leg_proj _ _ _ _ hb n),
        (@leg_embed _ _ _ _ hb n). reflexivity.
  - exact end_density.
Qed.

End ChangingTowers.

(** ** Scott's Recursive Domain

    Starting from a pointed dcpo, form the successive self-map
    domains. The tail is exactly the tower of self-map domains,
    including its embedding and projection maps. *)

(** ** Scott 递归域

    从有底元的有向完备偏序集出发，反复构造自映射域。
    原塔去掉首层后恰为自映射域塔，嵌入和投影也逐层一致。 *)

Section Infinity.
Universes u i.
Constraint i < u.
Context (A : DCPO@{u u u i}) `{!HasBottom A}.

Fixpoint DStage (n : nat)
  : DCPO@{u u u i}
  := match n with
     | O => A
     | S k => ScottExp (DStage k) (DStage k)
     end.

Fixpoint DStep (n : nat)
  : EPPair (DStage n) (DStage (S n))
  := match n as k return EPPair (DStage k) (DStage (S k)) with
     | O => ConstantEP A
     | S k => EndEP (DStep k)
     end.

Definition DInfinity
  : DCPO@{u u u i}
  := ThreadDomain (X := DStage) DStep.

(** Both sides are bilimits of the tail tower. Uniqueness
    yields a pair of mutually inverse Scott continuous maps. *)

(** 两侧都是尾塔的双极限。唯一性给出一对互逆的 Scott 连续映射。 *)

Definition DInfinity_iso
  : DInfinity ≅[DCPOCat] ScottExp DInfinity DInfinity
  := bilimit_iso (tail_bilimit (thread_bilimit (X := DStage) DStep))
       (end_bilimit (thread_bilimit (X := DStage) DStep)).

(** Application is the join of finite evaluations. At stage
    [n], the function is read one level above its argument. *)

(** 应用是有限层求值的上确界。在第 [n] 层求值时，函数的
    读取层数比自变量高一层。 *)

Lemma DInfinity_apply (f x : DInfinity)
  : is_ajoin
      (λ n, embed (Stage (X := DStage) DStep n) (f (S n) (x n)))
      (DInfinity_iso.1 f x).
Proof.
  pose (h := thread_bilimit (X := DStage) DStep).
  pose (p := partial_step (tail_bilimit h)
    (λ n, embed (EndEP (Stage (X := DStage) DStep n)))
    (@leg_embed _ _ _ _ (end_bilimit h))).
  pose (k := eval_directed _ _ _ (chain_directed _ p) f).
  exact (djoin_universal _ (eval_directed _ _ _ k x)).
Qed.

Definition DInfinity_seed
  : EPPair A DInfinity
  := Stage (X := DStage) DStep O.

Definition DInfinity_HasBottom
  : HasBottom DInfinity
  := BottomOfLeast (embed DInfinity_seed ⊥)
    (λ y, snd (ep_adj DInfinity_seed ⊥ y) (bottom_leq _)).

(** The solution preserves all distinctions in the seed. *)

(** 初始域中可区分的点在解中仍然可区分。 *)

Lemma DInfinity_seed_reflect (x y : A)
    (h : embed DInfinity_seed x ≈S embed DInfinity_seed y)
  : x ≈S y.
Proof.
  pose proof (scott_proper (proj DInfinity_seed) _ _ h) as p.
  rewrite !ep_section in p. exact p.
Qed.

End Infinity.
