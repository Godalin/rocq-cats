From Stdlib Require Import
  Arith.PeanoNat.
From Cats.DomainTheory.Recursive Require Export
  Tower.

#[local]
Open Scope order_scope.

(** * Bilimits

    Each stage embeds in the common domain. Coherence relates
    adjacent stages, and density recovers every point as the
    join of its finite observations. *)

(** * 双极限

    各层嵌入同一个域。相容性联系相邻两层，稠密性则表示
    每一点都可以从其各层近似的上确界恢复。 *)

Minks.Mixin IsBilimit (X : nat → DCPO) (s : Steps X)
    (D : DCPO) (b : ∀ n, EPPair (X n) D)
  :=
  { leg_embed (n : nat) (x : X n)
      : embed (b (S n)) (embed (s n) x) ≈S embed (b n) x
  ; leg_proj (n : nat) (x : D)
      : proj (s n) (proj (b (S n)) x) ≈S proj (b n) x
  ; leg_density (x : D)
      : is_ajoin (λ n, embed (b n) (proj (b n) x)) x
  }.

Lemma thread_bilimit {X : nat → DCPO} (s : Steps X)
  : IsBilimit X s (ThreadDomain s) (Stage s).
Proof.
  constructor.
  - intros n x. split; intro m; apply leq_of_equiv.
    + exact (across_embed s n m x).
    + symmetry. exact (across_embed s n m x).
  - intros n a. exact (@thread_step _ _ _ (Thread_isThread _ _ a) n).
  - intro a. split; [intro n; apply ep_bound|].
    intros z h n. exact (leq_trans _ _ _
      (leq_of_equiv _ _ (symmetry (across_self s n (a n)))) (h n n)).
Qed.

(** ** Continuous Maps out of a Bilimit

    A compatible family out of the stages extends by taking
    the pointwise join of the finite approximations. *)

(** ** 从双极限出发的连续映射

    给定从各层出发的相容映射，取有限近似的逐点上确界得到延拓。 *)

Section Colimit.
Universes u i.
Constraint i < u.
Context {X : nat → DCPO@{u u u i}} {s : Steps X}
    {D E : DCPO@{u u u i}} {b : ∀ n, EPPair (X n) D}
    (hb : IsBilimit X s D b)
    (f : ∀ n, ScottMap (X n) E)
    (hf : ∀ n x, f (S n) (embed (s n) x) ≈S f n x).

Definition partial_map (n : nat)
  : ScottExp D E
  := ScottComp (f n) (proj (b n)).

Lemma partial_step (n : nat)
  : partial_map n ≤ partial_map (S n).
Proof.
  intro x.
  change (f n (proj (b n) x) ≤ f (S n) (proj (b (S n)) x)).
  rewrite <- (hf n), <- (@leg_proj _ _ _ _ hb n x).
  exact (scott_mono (f := f (S n)) _ _ (ep_bound (s n) _)).
Qed.

End Colimit.

(** Once embedded, a point is recovered exactly at every
    subsequent stage. *)

(** 一个点嵌入后，在所有后续阶段都能精确恢复。 *)

Section Approximants.
Universes u i.
Constraint i < u.
Context {X : nat → DCPO@{u u u i}} {s : Steps X}
    {D : DCPO@{u u u i}} {b : ∀ n, EPPair (X n) D}
    (hb : IsBilimit X s D b).

Definition stage_approx (n : nat)
  : ScottMap D D
  := ScottComp (embed (b n)) (proj (b n)).

Lemma stage_approx_step (x : D) (n : nat)
  : stage_approx n x ≤ stage_approx (S n) x.
Proof.
  exact (partial_step hb (λ j, embed (b j))
    (@leg_embed _ _ _ _ hb) n x).
Qed.

Lemma stage_approx_directed (x : D)
  : is_directed (λ n, stage_approx n x).
Proof. exact (chain_directed _ (stage_approx_step x)). Qed.

Lemma stage_fixed (n j : nat) (x : X n)
  : let k := (j + n)%nat in
    embed (b k) (proj (b k) (embed (b n) x)) ≈S embed (b n) x.
Proof.
  apply leq_antisym; [apply ep_bound|].
  refine (leq_trans _ _ _ _
    (chain_le _ (stage_approx_step (embed (b n) x)) j n)).
  change (embed (b n) x ≤ embed (b n) (proj (b n) (embed (b n) x))).
  rewrite ep_section. reflexivity.
Qed.

End Approximants.

(** ** The Colimit Map

    On a point from stage [n], the partial maps stabilize
    at the prescribed value from [n] onwards. *)

(** ** 余极限映射

    对来自第 [n] 层的点，各部分映射从该层起稳定在指定的值。 *)

Section Extension.
Universes u i.
Constraint i < u.
Context {X : nat → DCPO@{u u u i}} {s : Steps X}
    {D E : DCPO@{u u u i}} {b : ∀ n, EPPair (X n) D}
    (hb : IsBilimit X s D b)
    (f : ∀ n, ScottMap (X n) E)
    (hf : ∀ n x, f (S n) (embed (s n) x) ≈S f n x).

Definition ExtendStages
  : ScottMap D E
  := ScottJoin D E (partial_map f)
    (chain_directed _ (partial_step hb f hf)).

Lemma partial_stable (n j : nat) (x : X n)
  : f (j + n)%nat (proj (b (j + n)%nat) (embed (b n) x))
    ≈S f n x.
Proof.
  induction j.
  - change (f n (proj (b n) (embed (b n) x)) ≈S f n x).
    rewrite ep_section. reflexivity.
  - set (k := (j + n)%nat).
    change (f (S k) (proj (b (S k)) (embed (b n) x)) ≈S f n x).
    transitivity (f k (proj (b k) (embed (b n) x))); [|exact IHj].
    rewrite <- (hf k). apply scott_proper.
    rewrite <- (stage_fixed hb n j x) at 1.
    rewrite <- (@leg_embed _ _ _ _ hb (j + n)%nat). apply ep_section.
Qed.

Lemma ExtendStages_beta (n : nat) (x : X n)
  : ExtendStages (embed (b n) x) ≈S f n x.
Proof.
  pose (p := eval_directed D E (partial_map f)
    (chain_directed _ (partial_step hb f hf)) (embed (b n) x)).
  apply leq_antisym.
  - apply (djoin_leq _ p). intro j.
    refine (leq_trans _ _ _
      (chain_le _ (partial_step hb f hf) n j _) _).
    rewrite Nat.add_comm.
    exact (leq_of_equiv _ _ (partial_stable n j x)).
  - refine (leq_trans _ _ _ _ (leq_djoin _ p n)).
    exact (leq_of_equiv _ _ (symmetry (partial_stable n O x))).
Qed.

End Extension.

(** ** Determination by Stages

    Agreement on the embeddings implies pointwise agreement
    of continuous maps. The two comparison maps are inverse
    by this uniqueness property. *)

(** ** 由各层确定映射

    连续映射若在各层的嵌入上一致，就逐点一致。
    由此唯一性得到两个比较映射互逆。 *)

Section Comparison.
Universes u i.
Constraint i < u.
Context {X : nat → DCPO@{u u u i}} {s : Steps X}
    {D E : DCPO@{u u u i}} {b : ∀ n, EPPair (X n) D}
    (hb : IsBilimit X s D b).

Lemma stages_leq (f g : ScottMap D E)
    (h : ∀ n x, f (embed (b n) x) ≤ g (embed (b n) x))
    (x : D)
  : f x ≤ g x.
Proof.
  apply (snd (scott_preserves f _ (stage_approx_directed hb x) x
    (@leg_density _ _ _ _ hb x))). intro n.
  exact (leq_trans _ _ _ (h n _)
    (scott_mono (f := g) _ _ (ep_bound (b n) x))).
Qed.

Lemma stages_ext (f g : ScottMap D E)
    (h : ∀ n x, f (embed (b n) x) ≈S g (embed (b n) x))
    (x : D)
  : f x ≈S g x.
Proof.
  apply leq_antisym; apply stages_leq; intros n y; apply leq_of_equiv.
  - apply h.
  - symmetry. apply h.
Qed.

Lemma ExtendStages_unique (f : ∀ n, ScottMap (X n) E)
    (hf : ∀ n x, f (S n) (embed (s n) x) ≈S f n x)
    (g : ScottMap D E)
    (h : ∀ n x, g (embed (b n) x) ≈S f n x) (x : D)
  : g x ≈S ExtendStages hb f hf x.
Proof.
  apply stages_ext. intros n y. rewrite h. symmetry.
  apply ExtendStages_beta.
Qed.

Context {c : ∀ n, EPPair (X n) E} (hc : IsBilimit X s E c).

Definition CompareStages
  : ScottMap D E
  := ExtendStages hb (λ n, embed (c n)) (@leg_embed _ _ _ _ hc).

Lemma CompareStages_beta (n : nat) (x : X n)
  : CompareStages (embed (b n) x) ≈S embed (c n) x.
Proof. exact (ExtendStages_beta hb _ (@leg_embed _ _ _ _ hc) n x). Qed.

End Comparison.

Lemma compare_section {X : nat → DCPO} {s : Steps X}
    {D E : DCPO} {b : ∀ n, EPPair (X n) D}
    {c : ∀ n, EPPair (X n) E}
    (hb : IsBilimit X s D b) (hc : IsBilimit X s E c) (x : D)
  : CompareStages hc hb (CompareStages hb hc x) ≈S x.
Proof.
  refine (stages_ext hb
    (ScottComp (CompareStages hc hb) (CompareStages hb hc))
    (ScottId D) _ x).
  intros n y. transitivity (CompareStages hc hb (embed (c n) y)).
  - exact (scott_proper (CompareStages hc hb) _ _
      (CompareStages_beta hb hc n y)).
  - exact (CompareStages_beta hc hb n y).
Qed.

Definition bilimit_iso {X : nat → DCPO} {s : Steps X}
    {D E : DCPO} {b : ∀ n, EPPair (X n) D}
    {c : ∀ n, EPPair (X n) E}
    (hb : IsBilimit X s D b) (hc : IsBilimit X s E c)
  : D ≅[DCPOCat] E.
Proof.
  exists (CompareStages hb hc), (CompareStages hc hb).
  split.
  - exact (compare_section hb hc).
  - exact (compare_section hc hb).
Defined.

(** ** Compatible Maps into the Thread Domain

    Read each component of a cone at the same argument.
    The coordinate projections determine the resulting map. *)

(** ** 到相容族域的相容映射

    在同一个自变量处读取锥的各个分量。
    各层投影唯一确定所得映射。 *)

Section Limit.
Universes u i.
Constraint i < u.
Context {X : nat → DCPO@{u u u i}} (s : Steps X)
    {D : DCPO@{u u u i}} (f : ∀ n, ScottMap D (X n))
    (h : ∀ n x, proj (s n) (f (S n) x) ≈S f n x).

Definition LiftStages
  : ScottMap D (ThreadDomain s).
Proof.
  refine (@MakeScottMap _ _
    (λ x, MakeThread X s (λ n, f n x) {|thread_step n := h n x|}) _).
  constructor.
  - intros x y p n. exact (scott_mono (f := f n) _ _ p).
  - intros I a k. split.
    + intros j n. exact (fst (scott_join (f := f n) a k) j).
    + intros b p n. exact (snd (scott_join (f := f n) a k)
        (b n) (λ j, p j n)).
Defined.

Lemma LiftStages_beta (n : nat) (x : D)
  : ReadStage s n (LiftStages x) ≈S f n x.
Proof. reflexivity. Qed.

Lemma LiftStages_unique (g : ScottMap D (ThreadDomain s))
    (p : ∀ n x, ReadStage s n (g x) ≈S f n x) (x : D)
  : g x ≈S LiftStages x.
Proof.
  split; intro n; apply leq_of_equiv; [apply p|symmetry; apply p].
Qed.

End Limit.
