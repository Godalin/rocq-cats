From Stdlib Require Import
  Arith.PeanoNat.
From Cats.DomainTheory.Omega Require Export
  Core.

#[local]
Open Scope order_scope.

(** * The Function Space

    Continuous maps are ordered pointwise. A chain of maps
    has a pointwise join, which is continuous by [ajoin_columns]. *)

(** * 函数空间

    连续映射逐点比较。映射链的上确界逐点给出，
    其连续性由 [ajoin_columns] 得到。 *)

Section Functions.
Context (D E : OmegaCPO).

Definition OmegaPoset
  : Poset
  := MapPoset (E := E) (OmegaMap_omegaFunction D E).

(** Evaluate the given chain at each input. *)

(** 在每个输入处对给定的映射链求值。 *)

Section Pointwise.
Context (f : nat → OmegaPoset) (h : is_omega_chain f).

Definition omega_eval_chain (x : D)
  : is_omega_chain (λ n, f n x)
  := λ n, h n x.

Definition omega_point_join (x : D)
  : E
  := omega_join _ (omega_eval_chain x).

Definition OmegaMapJoin
  : OmegaPoset.
Proof.
  refine (@MakeOmegaMap D E omega_point_join _). constructor.
  - intros x y p. apply omega_join_leq. intro n.
    exact (leq_trans _ _ _ (omega_mono (f := f n) _ _ p)
      (leq_omega_join _ (omega_eval_chain y) n)).
  - intros a k.
    exact (ajoin_columns (P := E) (λ i j, f i (a j))
      (λ i, f i (omega_join a k)) _
      (λ i, omega_continuous (f := f i) a k)
      (omega_join_universal _ (omega_eval_chain _))
      _ (λ j, omega_join_universal _ (omega_eval_chain (a j)))).
Defined.

End Pointwise.

Definition OmegaPoset_HasOmegaJoin
  : HasOmegaJoin OmegaPoset.
Proof.
  refine {|omega_join := OmegaMapJoin; omega_join_universal := _|}.
  intros f h. split.
  - intros n x. exact (leq_omega_join _ (omega_eval_chain f h x) n).
  - intros g b x. exact (omega_join_leq _ (omega_eval_chain f h x)
      (g x) (λ n, b n x)).
Defined.

Definition OmegaExp
  : OmegaCPO
  := OmegaCPOOfPoset OmegaPoset OmegaPoset_HasOmegaJoin.

End Functions.

(** ** Joint Continuity

    The stage at the sum of two indices dominates both
    stages. Evaluation therefore preserves simultaneous joins. *)

(** ** 联合连续性

    两个下标之和对应的项同时支配这两项，因此求值保持同步上确界。 *)

Section Evaluation.
Context {D E : OmegaCPO}.

Lemma OmegaExp_at (f g : OmegaExp D E) (e : f ≈S g) (x : D)
  : f x ≈S g x.
Proof. exact (leq_antisym _ _ (fst e x) (snd e x)). Qed.

Lemma OmegaExp_ext (f g : OmegaExp D E) (e : ∀ x, f x ≈S g x)
  : f ≈S g.
Proof.
  split; intro x; apply leq_of_equiv; [apply e|symmetry; apply e].
Qed.

Lemma omega_eval_join (f : nat → OmegaExp D E) (a : nat → D)
    (h : is_omega_chain f) (k : is_omega_chain a)
  : is_ajoin (λ n, f n (a n)) (omega_join f h (omega_join a k)).
Proof.
  refine (ajoin_cofinal (P := E) (λ i j, f i (a j))
    (λ i, f i (omega_join a k)) _
    (λ i, omega_continuous (f := f i) a k)
    (omega_join_universal _ (omega_eval_chain D E f h _))
    (λ i, i) (λ j, j) _).
  intros i j. exists (i + j)%nat.
  assert (p : f i ≤ f (i + j)%nat).
  { rewrite Nat.add_comm. exact (chain_le f h j i). }
  exact (leq_trans _ _ _ (p (a j))
    (omega_mono (f := f (i + j)%nat) _ _ (chain_le a k i j))).
Qed.

End Evaluation.
