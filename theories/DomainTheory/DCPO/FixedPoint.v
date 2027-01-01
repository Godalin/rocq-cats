From Cats Require Export
  DomainTheory.DCPO.Core
  DomainTheory.Omega.FixedPoint.
From Cats Require Import
  DomainTheory.DCPO.Function.

#[local]
Open Scope order_scope.

(** * Kleene's Fixed Point Theorem

    A Scott map preserves increasing chains. Use that weaker
    property for iteration and directed joins for continuity
    of the operator on the Scott function space. *)

(** * Kleene 不动点定理

    Scott 映射保持递增链的上确界。迭代只用这一较弱性质，
    在 Scott 函数空间上证明算子连续时再用有向上确界。 *)

Section Iteration.
Universes i.
Context {D : DCPO@{_ _ _ i}} `{!HasBottom D} (f : ScottMap D D).

Definition approx (n : nat)
  : D
  := omega_approx (ScottMapToOmegaMap f) n.

Lemma approx_step (n : nat)
  : approx n ≤ approx (S n).
Proof. exact (omega_approx_step (ScottMapToOmegaMap f) n). Qed.

Definition approx_directed
  : is_directed approx
  := chain_directed approx approx_step.

Definition kleene
  : D
  := omega_kleene (ScottMapToOmegaMap f).

Lemma kleene_leq (x : D) (h : f x ≤ x)
  : kleene ≤ x.
Proof. exact (omega_kleene_leq (ScottMapToOmegaMap f) x h). Qed.

Lemma kleene_prefixed : f kleene ≤ kleene.
Proof. exact (omega_kleene_prefixed (ScottMapToOmegaMap f)). Qed.

Lemma kleene_fixed : f kleene ≈S kleene.
Proof. exact (omega_kleene_fixed (ScottMapToOmegaMap f)). Qed.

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
  exact (omega_kleene_mono (DCPOToOmegaCPO D)
    (ScottMapToOmegaMap f) (ScottMapToOmegaMap g) p).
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
  assert (both : ∀ j k, ∃ l,
    f j ≤ f l ∧ kleene (f k) ≤ kleene (f l)).
  { intros j k. destruct (snd h j k) as [l [p q]].
    exists l. exact (p, kleene_mono _ _ q). }
  exact (omega_kleene_join (DCPOToOmegaCPO D)
    (λ j, ScottMapToOmegaMap (f j)) (ScottMapToOmegaMap (djoin f h))
    (djoin _ d) (leq_djoin f h) (djoin_universal _ d)
    (eval_join f _ h d both)).
Defined.

Lemma ScottFix_id : ScottFix (ScottId D) ≈S ⊥.
Proof. exact (OmegaFix_id (DCPOToOmegaCPO D)). Qed.

End Operator.
