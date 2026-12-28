From Cats.Logic.IPC Require Export Heyting.
From Cats.Topology Require Export Basis.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.

(** * Forcing on Open Sets

    A point forces a formula when it belongs to the interpreting
    open. A basis and small points let us take the interior of
    pointwise implication. *)

(** * 开集上的强迫关系

    一个点属于公式所解释的开集，就称该点强迫此公式。
    给定基且点的宇宙足够小时，可以对逐点蕴含取内部。 *)

Section Forcing.
Universes u e m o.
Constraint u <= m.
Context {X : TopSpace@{u e m o}} `{!HasBasis X}.
Let H := OpenHeyting (X := X).
Context {V : Type} (v : V → OpenSet X).

Definition forces (x : X) (A : Formula V)
  := interpret (H := H) v A x.

(** A point satisfying every hypothesis belongs to the open
    interpreting the conjunction of the whole context. *)

(** 一个点若强迫每条假设，就属于整个上下文的合取所解释的开集。 *)

Definition forces_premises (x : X) (Γ : list (Formula V))
    (h : ∀ B, Hyp Γ B → forces x B)
  : premises (H := H) v Γ x.
Proof.
  induction Γ as [|A Γ ih].
  - exact tt.
  - split.
    + exact (ih (λ B i, h B (inr i))).
    + exact (h A (inl here)).
Defined.

Definition forces_deriv {Γ A} (d : Γ ⊢ᵢ A) (x : X)
    (h : ∀ B, Hyp Γ B → forces x B)
  : forces x A
  := soundness (H := H) v d x (forces_premises x Γ h).

Definition forces_sound {A} (d : ⊢ᵢ A) (x : X)
  : forces x A
  := soundness (H := H) v d x tt.

Definition forces_persistent {x y : X} (h : specializes x y)
    (A : Formula V)
  : forces x A → forces y A
  := h (interpret (H := H) v A) openness.

Definition forces_false (x : X)
  : ¬ forces x ⊥ᵢ.
Proof. intros [[] _]. Defined.

Definition forces_and (x : X) (A B : Formula V)
  : forces x (A ∧ᵢ B) ↔ (forces x A ∧ forces x B)
  := ((λ p, p), (λ p, p)).

Definition forces_or (x : X) (A B : Formula V)
  : forces x (A ∨ᵢ B) ↔ (forces x A ∨ forces x B).
Proof.
  split.
  - intros [[|] p]; [left|right]; exact p.
  - intros [p|p]; [exists true|exists false]; exact p.
Defined.

(** Implication must hold throughout some neighborhood. *)

(** 蕴含须在某个邻域内处处成立。 *)

Definition forces_imp (x : X) (A B : Formula V)
  : forces x (A ⇒ᵢ B) ↔
    is_neighborhood x (λ y, forces y A → forces y B)
  := interior_neighborhood _ x.

Definition forces_apply (x : X) (A B : Formula V)
    (f : forces x (A ⇒ᵢ B)) (p : forces x A)
  : forces x B
  := neighborhood_contains x (fst (forces_imp x A B) f) p.

Definition forces_not (x : X) (A : Formula V)
    (n : forces x (¬ᵢ A))
  : ¬ forces x A
  := λ p, forces_false x (forces_apply x A _ n p).

(** A formula unforced here but true at a later point refutes
    excluded middle here. If it is true at a generic point,
    its double negation holds everywhere. *)

(** 若此处不强迫某公式，而后继点强迫它，则排中律在此处失效。
    若泛点强迫某公式，则所有点都强迫它的双重否定。 *)

Lemma refute_excluded_middle (A : Formula V) (x y : X)
    (h : specializes x y) (p : ¬ forces x A) (q : forces y A)
  : ¬ (⊢ᵢ A ∨ᵢ ¬ᵢ A).
Proof.
  intro d.
  destruct (fst (forces_or x A _) (forces_sound d x)) as [a|n].
  - exact (p a).
  - exact (forces_not y A (forces_persistent h _ n) q).
Qed.

Definition generic_double_neg (A : Formula V) (y : X)
    (h : ∀ x, specializes x y) (q : forces y A)
  : ∀ x, forces x (¬ᵢ ¬ᵢ A).
Proof.
  intro x. apply (snd (forces_imp x _ _)).
  exists (λ _, unit). split; [apply open_full|].
  split; [exact tt|]. intros z _ n.
  destruct (forces_not y A (forces_persistent (h z) _ n) q).
Defined.

End Forcing.
