From Cats.Topology Require Export Specialization.
From Cats.Order Require Export Filter Predicate.

#[local]
Open Scope order_scope.

(** * Neighborhood Filters

    Work in the predicate order. A neighborhood of a point
    contains an open set around it. Its witness remembers
    that open set and the inclusion into the given predicate. *)

(** * 邻域滤子

    在谓词序中，点的邻域包含该点的某个开邻域。
    见证保留这个开集及其到给定谓词的包含映射。 *)

Section Neighborhoods.
Universes u e m o.
Context {X : TopSpace@{u e m o}} (x : X).

Definition is_neighborhood (U : X → Type@{m})
  := ∃ V : X → Type@{m}, is_open X V ∧ V x ∧ entails X V U.

Definition open_neighborhood {U : X → Type@{m}}
    (h : is_open X U) (u : U x)
  : is_neighborhood U
  := (U; (h, (u, λ _ v, v))).

Definition neighborhood_contains {U : X → Type@{m}}
    (h : is_neighborhood U)
  : U x.
Proof. destruct h as [V [_ [v i]]]. exact (i x v). Defined.

(** Two neighborhoods have the intersection of their open
    witnesses as a common refinement. *)

(** 两个邻域各自所含开邻域的交给出一个公共加细。 *)

Definition NeighborhoodFilter
  : OrderFilter (PredicatePoset@{u m _ _} X).
Proof.
  refine (MakeOrderFilter (PredicatePoset X) is_neighborhood
    {|upper_closed := _|}
    {|filter_inhabited := _
    ; filter_bound := _
    |}).
  - intros U V i [W [h [w j]]].
    exists W. exact (h, (w, λ y v, i y (j y v))).
  - exists (λ _, unit). exact (open_neighborhood open_full tt).
  - intros U V [A [h [a i]]] [B [k [b j]]].
    exists (λ y, A y ∧ B y). split.
    + exact (open_neighborhood (open_inter h k) (a, b)).
    + exact (λ y p, i y (fst p), λ y p, j y (snd p)).
Defined.

End Neighborhoods.

(** Continuous maps pull neighborhoods back to neighborhoods. *)

(** 连续映射将邻域拉回为邻域。 *)

Definition neighborhood_preimage {X Y : TopSpace}
    (f : ContMap X Y) (x : X) {U : Y → Type}
    (h : is_neighborhood (f x) U)
  : is_neighborhood x (λ y, U (f y)).
Proof.
  destruct h as [V [k [v i]]]. exists (λ y, V (f y)).
  exact (open_preimage (f := f) k, (v, λ y, i (f y))).
Defined.

(** Specialization is inclusion of neighborhood filters. *)

(** 特化序就是邻域滤子的包含序。 *)

Definition specializes_iff_neighborhoods {X : TopSpace} (x y : X)
  : specializes x y ↔
    (∀ U, NeighborhoodFilter x U → NeighborhoodFilter y U).
Proof.
  split.
  - intros p U [V [h [v i]]]. exists V. exact (h, (p V h v, i)).
  - intros p U h u. exact (neighborhood_contains y
      (p U (open_neighborhood x h u))).
Defined.

(** In the Alexandrov topology, the principal upper set is
    the smallest neighborhood when comparisons fit in the
    membership universe. *)

(** 在 Alexandrov 拓扑中，若比较见证能放入隶属宇宙，
    则主上集是最小邻域。 *)

Definition alex_neighborhood@{r m +} {P : Preorder@{_ _ r}}
    (x : P) (U : P → Type@{m})
  : is_neighborhood (X := AlexSpace@{_ _ r m _} P) x U
    ↔ entails P (PrincipalUpper x) U.
Proof.
  split.
  - intros [V [h [v i]]] y p. exact (i y (h x y p v)).
  - intro i. exists (PrincipalUpper x).
    exact (PrincipalUpper_open x, (reflexivity x, i)).
Defined.
