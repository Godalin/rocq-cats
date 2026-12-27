From Cats.Set Require Export Morphism.

(** * Topologies on Setoids

    A subset is presented by a family of types. An open subset
    respects the specified equality of points. Openness itself
    depends only on mutual entailment at each point.

    A witness for a union supplies an index and a membership
    witness. Indices may be as large as membership witnesses. *)

(** * 广集上的拓扑

    子集由类型族给出。开集的隶属关系尊重点的指定相等，
    开放性本身只依赖逐点的相互蕴含。

    并集的隶属见证给出一个指标和相应的隶属见证。
    指标可以与隶属见证处于同一宇宙。 *)

Minks.Mixin HasTopology@{u e m o} (X : SetC@{u e})
  :=
  { is_open : (X → Type@{m}) → Type@{o}
  ; open_ext (U V : X → Type@{m})
    : (∀ x, U x ↔ V x) → is_open U → is_open V
  ; open_transport (U : X → Type@{m})
    : is_open U → ∀ x y, x ≈S y → U x → U y
  ; open_full : is_open (λ _, unit)
  ; open_inter (U V : X → Type@{m})
    : is_open U → is_open V → is_open (λ x, U x ∧ V x)
  ; open_union {I : Type@{m}} (U : I → X → Type@{m})
    : (∀ i, is_open (U i)) → is_open (λ x, ∃ i, U i x)
  }.

Arguments is_open _ {_} _.
Arguments open_ext {_ _ _ _} _ _.
Arguments open_transport {_ _ _} _ {_ _} _ _.
Arguments open_full {_ _}.
Arguments open_inter {_ _ _ _} _ _.
Arguments open_union {_ _ _} _ _.

Minks.Struct TopSpace@{u e m o}
  extends SetBase@{u e}
  with  hasTopology : HasTopology@{u e m o}.

(** Equivalent presentations give the same openness and membership
    up to mutual entailment. *)

(** 等价表示的开放性和隶属关系分别相互蕴含。 *)

#[global]
Instance is_open_proper (X : SetC) `{!HasTopology X}
  : Proper (pointwise_relation X iffT ==> iffT) (is_open X).
Proof.
  intros U V E. split; apply open_ext.
  - exact E.
  - intro x. symmetry. apply E.
Qed.

Lemma open_respects {X : SetC} `{!HasTopology X} {U : X → Type}
    (h : is_open X U)
  : Proper ([≈S] ==> iffT) U.
Proof.
  intros x y E. split; apply (open_transport h).
  - exact E.
  - symmetry. exact E.
Qed.

(** A constant predicate is a union of copies of the whole space,
    indexed by its witnesses. The empty index gives the empty set. *)

(** 常值谓词是以其见证为指标的全空间之并。空指标给出空集。 *)

Lemma open_const {X : SetC} `{!HasTopology X} (A : Type)
  : is_open X (λ _, A).
Proof.
  refine (open_ext _ (open_union (λ (_ : A) (_ : X), unit)
    (λ _, open_full))).
  intro x. split; [intros [a _]; exact a | intro a; exact (a; tt)].
Qed.

Lemma open_empty {X : SetC} `{!HasTopology X}
  : is_open X (λ _, Empty_set).
Proof. apply open_const. Qed.
