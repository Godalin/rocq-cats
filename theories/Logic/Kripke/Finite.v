From Cats.Logic.Kripke Require Export Modality.
From Cats.Set Require Export Finite Decision.

#[local]
Open Scope kripke_scope.

(** * Searching Finite Frames

    Enumerate representatives and test accessibility. A search
    can establish a property of all successors or exhibit a
    successor satisfying the alternative. Repeated worlds do
    not require an equality test. *)

(** * 有限框架上的搜索

    枚举代表元并检验可达性。搜索可以证明所有后继都满足某个
    性质，也可以找出满足另一性质的后继。即使世界重复出现，
    也无须判定它们是否相等。 *)

Section Successors.
Context {K : KripkeFrame} `{!HasFiniteCover K}
  (step : ∀ x y : K, Decision (access x y)).

Definition successor_search (P Q : K → Type)
    (h : ∀ x y, x ≈S y → P x → P y)
    (d : ∀ y, P y ∨ Q y) (x : K)
  : (□[K] P) x ∨ (◇[K] Q) x.
Proof.
  refine (finite_search (X := K) (λ y, access x y → P y)
    (λ y, access x y ∧ Q y) _ _).
  - intros y z e p a. apply (h y z e), p.
    exact (snd (access_proper x x (reflexivity x) y z e) a).
  - intro y. destruct (step x y) as [a|n].
    + destruct (d y) as [p|q].
      * left. exact (λ _, p).
      * right. exact (a, q).
    + left. intro a. destruct (n a).
Defined.

Context (P : K → Type) `{h : !Proper ([≈S] ==> iffT) P}
  (d : ∀ y, Decision (P y)).

(** Retain an actual failing successor when necessity fails. *)

(** 必然性不成立时保留一个实际的反例后继。 *)

Definition box_or_counterexample (x : K)
  : (□[K] P) x ∨ (◇[K] (λ y, ¬ P y)) x
  := successor_search P _ (λ y z e, fst (h y z e)) d x.

Definition box_decision (x : K)
  : Decision ((□[K] P) x).
Proof.
  destruct (box_or_counterexample x) as [p|[y [a n]]].
  - left. exact p.
  - right. exact (λ q, n (q y a)).
Defined.

Definition diamond_decision (x : K)
  : Decision ((◇[K] P) x).
Proof.
  assert (alt : ∀ y, (¬ P y) ∨ P y).
  { intro y. destruct (d y) as [p|n]; [right|left]; assumption. }
  destruct (successor_search _ P
    (λ y z e n p, n (snd (h y z e) p)) alt x) as [n|q].
  - right. intros [y [a p]]. exact (n y a p).
  - left. exact q.
Defined.

End Successors.
