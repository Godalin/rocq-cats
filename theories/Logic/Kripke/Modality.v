From Cats.Logic.Kripke Require Export Core.
From Cats.Order Require Export Predicate.

(** * Modal Operators

    Necessity tests every successor. Possibility returns a
    successor, an accessibility witness and evidence there.
    Neither operator is defined by classical negation. *)

(** * 模态算子

    必然性检验每个后继。可能性给出一个后继、可达见证及在该处
    成立的证据。两个算子均不依赖经典否定。 *)

Definition box (K : KripkeFrame) (P : K → Type) (x : K)
  := ∀ y, access x y → P y.

Definition diamond (K : KripkeFrame) (P : K → Type) (x : K)
  := ∃ y, access x y ∧ P y.

Declare Scope kripke_scope.
Delimit Scope kripke_scope with kripke.

Notation "'□[' K ']' P"
  := (box K P)
  (at level 1, P at level 0, format "□[ K ]  P")
  : kripke_scope.

Notation "'◇[' K ']' P"
  := (diamond K P)
  (at level 1, P at level 0, format "◇[ K ]  P")
  : kripke_scope.

#[local]
Open Scope kripke_scope.

(** ** Modal Adjunction

    A witness at a predecessor can be passed along the edge
    exactly when it supplies evidence at every successor. *)

(** ** 模态伴随

    一个前驱处的见证能够沿边传递，恰好意味着它可以为每个后继
    提供证据。 *)

Section ModalAdjunction.
Context (K : KripkeFrame).

Definition diamond_box_galois
  : @is_galois (PredicatePoset K) (PredicatePoset K)
      (diamond (ConverseFrame K)) (box K).
Proof.
  intros P Q. split.
  - intros h x p y r. exact (h y (x; (r, p))).
  - intros h y [x [r p]]. exact (h x p y r).
Defined.

Definition box_monotone
  : is_monotone (PredicatePoset K) (PredicatePoset K) (box K)
  := galois_monotone_r diamond_box_galois.

#[global]
Instance box_proper (P : K → Type)
  : Proper ([≈S] ==> iffT) (□[K] P).
Proof.
  intros x y e. split; intros h z a; apply h.
  - exact (snd (access_proper x y e z z (reflexivity z)) a).
  - exact (fst (access_proper x y e z z (reflexivity z)) a).
Defined.

#[global]
Instance diamond_proper (P : K → Type)
  : Proper ([≈S] ==> iffT) (◇[K] P).
Proof.
  intros x y e. split; intros [z [a p]]; exists z; split.
  - exact (fst (access_proper x y e z z (reflexivity z)) a).
  - exact p.
  - exact (snd (access_proper x y e z z (reflexivity z)) a).
  - exact p.
Defined.

End ModalAdjunction.

Definition diamond_monotone (K : KripkeFrame)
  : is_monotone (PredicatePoset K) (PredicatePoset K) (diamond K)
  := galois_monotone_l (diamond_box_galois (ConverseFrame K)).

(** ** Frame Conditions

    Taking the successors of the current world as a test
    predicate recovers the frame condition from its modal law.
    This predicate respects world equality by construction. *)

(** ** 框架条件

    用当前世界的后继集作检验谓词，可以从模态律恢复框架条件。
    该谓词由可达关系的定义保证尊重世界相等。 *)

Section FrameConditions.
Context (K : KripkeFrame).

Definition box_reflexive
  : Reflexive (@access K _) ↔
    (∀ P : K → Type, entails K (□[K] P) P).
Proof.
  split.
  - intros r P x h. exact (h x (r x)).
  - intros h x. exact (h (access x) x (λ y a, a)).
Defined.

Definition box_transitive
  : Transitive (@access K _) ↔
    (∀ P : K → Type, entails K (□[K] P) (□[K] (□[K] P))).
Proof.
  split.
  - intros t P x h y a z b. exact (h z (t x y z a b)).
  - intros h x y z a b.
    exact (h (access x) x (λ y p, p) y a z b).
Defined.

End FrameConditions.
