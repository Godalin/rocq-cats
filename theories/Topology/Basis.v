From Cats.Topology Require Export Open Neighborhood.
From Cats.Order Require Export Heyting.
From Cats.Set.Closure Require Import Core.

#[local]
Open Scope order_scope.

(** * Small Bases and Interior

    A basis refines every open at each of its points. Its index
    type fits the membership universe. This avoids forming a
    union indexed by the entire type of opens. *)

(** * 小基与内部

    基在每一点处加细含该点的开集。基的指标类型可放入隶属宇宙，
    因而无须对全体开集取并。 *)

Minks.Mixin HasBasis@{u e m o +} (X : TopSpace@{u e m o})
  :=
  { basisIndex : Type@{m}
  ; basic : basisIndex → OpenSet X
  ; basis_refine (U : OpenSet X) (x : X)
    : U x → ∃ i, basic i x ∧ entails X (basic i) U
  }.

Arguments basisIndex _ {_}.
Arguments basic {_ _} _.
Arguments basis_refine {_ _} _ _ _.

(** ** Generating a Topology from a Basis

    A covering family of respectful predicates generates a
    topology when any two basic neighborhoods of a point
    admit a common basic refinement there. *)

(** ** 从基生成拓扑

    一族保相等的谓词覆盖所有点，且每点的任意两个基本邻域
    在该点有共同的基本加细，就可用它生成拓扑。 *)

Section Generated.
Universes m.
Context {X : SetC} {I : Type@{m}} (B : I → X → Type@{m})
    (transport : ∀ i x y, x ≈S y → B i x → B i y)
    (cover : ∀ x, ∃ i, B i x)
    (refine_inter : ∀ i j x, B i x → B j x →
      ∃ k, B k x ∧ entails X (B k) (λ y, B i y ∧ B j y)).

Definition basis_open (U : X → Type@{m})
  := ∀ x, U x → ∃ i, B i x ∧ entails X (B i) U.

Definition BasisSpace
  : TopSpace@{_ _ m _}.
Proof.
  refine (MakeTopSpace X
    {|is_open := basis_open
    ; open_ext := _
    ; open_transport := _
    ; open_full := _
    ; open_inter := _
    ; open_union := _
    |}).
  - intros U V e h x v.
    destruct (h x (snd (e x) v)) as [i [b k]].
    exists i. exact (b, λ y a, fst (e y) (k y a)).
  - intros U h x y e u. destruct (h x u) as [i [b k]].
    exact (k y (transport i x y e b)).
  - intros x _. destruct (cover x) as [i p].
    exists i. exact (p, λ _ _, tt).
  - intros U V h k x [u v].
    destruct (h x u) as [i [p a]], (k x v) as [j [q b]].
    destruct (refine_inter i j x p q) as [l [w c]].
    exists l. split; [exact w|]. intros y t.
    exact (a y (fst (c y t)), b y (snd (c y t))).
  - intros J U h x [j u]. destruct (h j x u) as [i [b k]].
    exists i. exact (b, λ y a, (j; k y a)).
Defined.

Definition BasicOpen (i : I)
  : OpenSet BasisSpace.
Proof.
  refine (MakeOpenSet _ (B i) _). constructor.
  intros x b. exists i. exact (b, λ _ a, a).
Defined.

Definition BasisSpace_HasBasis
  : HasBasis BasisSpace.
Proof.
  refine {|basisIndex := I; basic := BasicOpen; basis_refine := _|}.
  intros U. exact (@openness BasisSpace U _).
Defined.

End Generated.

(** Checking inverse images of basic opens suffices when the
    source admits unions indexed by basic opens with evidence
    of containment in a target open. *)

(** 若源空间允许以附带包含见证的基本开集为指标取并，
    检查基本开集的原像就足以证明连续性。 *)

Lemma continuous_of_basis {X Y : TopSpace} `{!HasBasis Y}
    (f : X →r Y)
    (h : ∀ i, is_open X (λ x, basic i (f x)))
  : IsContinuous X Y f.
Proof.
  constructor. intros U u.
  pose (J := ∃ i : basisIndex Y, entails Y (basic i) U).
  refine (open_ext _ (open_union
    (λ j : J, λ x, basic j.1 (f x)) (λ j, h j.1))).
  intro x. split.
  - intros [j b]. exact (j.2 (f x) b).
  - intro p.
    destruct (basis_refine (MakeOpenSet Y U {|openness := u|})
      (f x) p) as [i [b k]].
    exists (i; k). exact b.
Qed.

(** Basic tests suffice to compare points by specialization. *)

(** 用基本开集即可判定特化关系。 *)

Lemma basis_specialization {X : TopSpace} `{!HasBasis X} (x y : X)
  : specializes x y ↔ (∀ i, basic i x → basic i y).
Proof.
  split.
  - intros p i. exact (p _ (@openness _ (basic i) _)).
  - intros h U k u.
    destruct (basis_refine (MakeOpenSet X U {|openness := k|}) x u)
      as [i [b a]].
    exact (a y (h i b)).
Qed.

(** Principal upper sets form a basis when points and comparisons
    fit the membership universe. *)

(** 若点和比较见证能放入隶属宇宙，则主上集构成一组基。 *)

Definition AlexSpace_HasBasis@{u e r m o} (P : Preorder@{u e r})
  : HasBasis (AlexSpace@{u e r m o} P).
Proof.
  refine
    {|basisIndex := P
    ; basic x := MakeOpenSet (AlexSpace P) (PrincipalUpper x)
        {|openness := PrincipalUpper_open x|}
    ; basis_refine := _
    |}.
  intros U x h. exists x. split; [exact (reflexivity x) |].
  intros y p. exact ((@openness (AlexSpace P) U _ x y p h)).
Defined.

(** ** Interior and the Open Inclusion

    Assume that points can index small unions. Membership in
    the interior is equivalent to the neighborhood condition. *)

(** ** 内部与开集嵌入

    假设点可作为小并的指标。属于内部等价于满足邻域条件。 *)

Section Interiors.
Universes u e m o.
Constraint u <= m.
Context {X : TopSpace@{u e m o}} `{!HasBasis X}.
Let O := OpenFrame X.
Let A := PredicatePoset@{u m _ _} X.

Definition interior (U : A)
  : O
  := ajoin (S := O) (λ i : (∃ j : basisIndex X,
      entails X (basic j) U), basic i.1).

Definition interior_neighborhood (U : A) (x : X)
  : interior U x ↔ is_neighborhood x U.
Proof.
  split.
  - intros [[i h] w]. exists (basic i). exact (openness, (w, h)).
  - intros [V [k [v h]]].
    destruct (basis_refine (MakeOpenSet X V {|openness := k|}) x v)
      as [i [w p]].
    exists (i; λ y a, h y (p y a)). exact w.
Defined.

Definition interior_galois
  : @is_galois O A (OpenSet_openMember X) interior.
Proof.
  intros V U. split.
  - intros h x v. apply (snd (interior_neighborhood U x)).
    exists V. exact (openness, (v, h)).
  - intros h x v. apply (neighborhood_contains x).
    exact (fst (interior_neighborhood U x) (h x v)).
Defined.

(** The interior of pointwise implication is right adjoint
    to binary intersection. *)

(** 逐点蕴含的内部是二元交的右伴随。 *)

Definition OpenFrame_HasImplication
  : HasImplication O.
Proof.
  refine
    {|imply (U V : O) := interior (λ x, U x → V x)
    ; imply_universal := _
    |}.
  intros U V W. split.
  - intro h. apply (fst (interior_galois W _)).
    exact (λ x w u, h x (w, u)).
  - intros h x w. exact (snd (interior_galois W _) h x
      (fst w) (snd w)).
Defined.

Definition OpenHeyting
  : HeytingAlgebra
  := HeytingAlgebraOfBoundedLattice
    (FrameToBoundedDistributiveLattice O) OpenFrame_HasImplication.

(** Positive closure requires every basic neighborhood to meet
    the predicate. It needs no decision procedure for membership. *)

(** 正闭包要求每个基本邻域都与谓词相交，无须判定隶属关系。 *)

Definition TopClos
  : Clos (entails X).
Proof.
  refine (MakeClos (λ U x, ∀ i : basisIndex X, basic i x →
    ∃ y, basic i y ∧ U y)
    {|closure_monotone := _
    ; closure_inflate := _
    ; closure_flatten := _
    |}).
  - intros U V h x k i b. destruct (k i b) as [y [v u]].
    exists y. exact (v, h y u).
  - intros U x u i b. exists x. exact (b, u).
  - intros U x k i b. destruct (k i b) as [y [v h]]. exact (h i v).
Defined.

(** The positive condition is independent of the chosen basis. *)

(** 正闭包的隶属条件不依赖基的选择。 *)

Definition TopClos_iff (U : A) (x : X)
  : TopClos U x ↔
    ∀ V : OpenSet X, V x → ∃ y, V y ∧ U y.
Proof.
  split.
  - intros h V v. destruct (basis_refine V x v) as [i [b p]].
    destruct (h i b) as [y [a u]]. exists y. exact (p y a, u).
  - exact (λ h i, h (basic i)).
Defined.

End Interiors.

(** The closure of a singleton is the lower set of that point
    in the specialization preorder. *)

(** 单点集的闭包就是该点在特化预序下的主下集。 *)

Lemma TopClos_point {X : TopSpace} `{!HasBasis X} (x y : X)
  : TopClos (λ z, z ≈S y) x ↔ specializes x y.
Proof.
  split.
  - intros h U u p.
    destruct (fst (TopClos_iff _ x) h
      (MakeOpenSet X U {|openness := u|}) p) as [z [a e]].
    exact (open_transport u e a).
  - intro h. apply (snd (TopClos_iff _ x)).
    intros U p. exists y.
    exact (h _ (@openness X U _) p, reflexivity y).
Qed.

(** ** Recovering a Space from Specialization

    A least open neighborhood at each point suffices. Take
    their union over the members of a specialization upper set.
    The two maps are identities on representatives. *)

(** ** 从特化序恢复空间

    假设每一点都有最小开邻域。对特化序的上闭集，取其各点的
    最小开邻域之并。两个方向的映射在代表元上都是恒等。 *)

Section AlexandrovRecovery.
Universes u e m o.
Constraint u <= m, m < o.
Context (X : TopSpace@{u e m o})
  (N : X → OpenSet X) (center : ∀ x, N x x)
  (least : ∀ x (U : OpenSet X), U x → entails X (N x) U).

Let Y : TopSpace@{u e m o} := AlexSpace (Specialization X).

Lemma least_open_upper (U : X → Type@{m}) (h : is_open Y U)
  : is_open X U.
Proof.
  refine (open_ext _ (open_union (λ a : (∃ x, U x), N a.1)
    (λ a, openness))).
  intro y. split.
  - intros [[x v] n]. refine (h x y _ v).
    intros V k w. exact (least x (MakeOpenSet X V
      {|openness := k|}) w y n).
  - intro v. exists (y; v). exact (center y).
Qed.

Definition alex_space_iso
  : X ≅[TopCat] Y.
Proof.
  assert (f : IsContinuous X Y id_resp).
  { constructor. exact least_open_upper. }
  assert (g : IsContinuous Y X id_resp).
  { constructor. intros U h x y p. exact (p U h). }
  exists (@MakeContMap X Y id_resp f), (@MakeContMap Y X id_resp g).
  split; intro x; reflexivity.
Defined.

End AlexandrovRecovery.
