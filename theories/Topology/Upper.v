From Cats.Topology Require Export Continuous.
From Cats.Order Require Export Upper.

(** * Topologies of Upper Sets

    A relation containing the specified equality determines
    a topology. An open set contains every successor of each
    of its points. No transitivity assumption is needed. *)

(** * 上闭集拓扑

    包含指定相等的关系决定一个拓扑。一个集合是开集，当且仅当
    它包含其中每一点的所有后继。这里不要求关系具有传递性。 *)

Definition UpperTopology@{u e r m o} {X : SetC@{u e}}
    (R : X → X → Type@{r})
    (H : ∀ x y, x ≈S y → R x y)
  : HasTopology@{u e m o} X
  :=
  {|is_open := is_upper R
  ; open_ext _ _ := upper_ext R
  ; open_transport _ h x y E := h x y (H x y E)
  ; open_full := upper_const R unit
  ; open_inter _ _ := upper_inter R
  ; open_union _ := upper_union R
  |}.

(** Equality gives the discrete topology. Every respectful
    predicate is open. The total relation gives the indiscrete
    topology, where membership transfers between any two points. *)

(** 相等关系给出离散拓扑，每个保相等谓词都是开集。
    全关系给出不可分拓扑，隶属见证可在任意两点间传递。 *)

Definition DiscreteSpace (X : SetC)
  : TopSpace
  := MakeTopSpace X (UpperTopology [≈S] (λ _ _ E, E)).

Definition IndiscreteSpace (X : SetC)
  : TopSpace
  := MakeTopSpace X (UpperTopology (λ _ _, unit) (λ _ _ _, tt)).

Definition discrete_continuous {X : SetC} {Y : TopSpace}
    (f : X →r Y)
  : IsContinuous (DiscreteSpace X) Y f.
Proof.
  constructor. intros U h x y E.
  exact (open_transport h (func_proper f x y E)).
Qed.

(** The union indexed by the target uses a membership universe
    large enough to contain the target points. *)

(** 以目标点为指标取并时，隶属见证的宇宙须能容纳目标点。 *)

Definition indiscrete_continuous@{v m +}
    {X : TopSpace@{_ _ m _}} {Y : SetC@{v _}}
    (f : X →r Y)
  : IsContinuous X (IndiscreteSpace Y) f.
Proof.
  constructor. intros U h.
  refine (open_ext (U := λ _, ∃ y, U y) _ _).
  - intro x. split.
    + intros [y u]. exact (h y (f x) tt u).
    + intro u. exists (f x). exact u.
  - apply open_const.
Qed.
