From Cats.DomainTheory.DCPO Require Export
  Ideal
  Scott.
From Cats.Topology Require Export
  Basis
  Point.

#[local]
Open Scope order_scope.

(** * The Scott Space of an Ideal Completion

    Membership of a generator is a Scott open. Every open is
    the union of these tests over the principal ideals that
    it contains. The index involves points of the original
    preorder, never the entire type of ideals. *)

(** * 理想完备化的 Scott 空间

    理想含给定生成元是 Scott 开条件。每个开集都是这类基本开集
    的并，指标取遍落在该开集中的主理想的生成元，无须以全体
    理想作为指标。 *)

Section IdealOpens.
Universes u e r m.
Constraint u <= m, r <= m.
Context (P : Preorder@{u e r}).
Let D : DCPO@{_ _ _ m} := IdealCompletion P.
Let X : TopSpace@{_ _ m _} := ScottSpace D.
Let O := OpenFrame X.

Definition member_open (x : P)
  : OpenSet X.
Proof.
  refine (MakeOpenSet X (λ A, A x) _).
  constructor. split.
  - intros A B h. exact (h x).
  - intros I a h v. exact v.
Defined.

Definition ideal_open_refine (U : OpenSet X) (A : D) (v : U A)
  : ∃ x : P, A x ∧ U (principal x).
Proof.
  destruct (@openness X U _) as [p q].
  pose (d := principal_directed A).
  destruct (q _ _ d (p _ _ (snd (principal_join A) _
    (leq_djoin _ d)) v)) as [[x w] k].
  exists x. exact (w, k).
Defined.

Definition ideal_open_upper (U : OpenSet X) {x : P}
    (v : U (principal x)) (A : D) (w : A x)
  : U A
  := fst (@openness X U _) _ _ (snd (principal_leq x A) w) v.

Definition IdealSpace_HasBasis
  : HasBasis X.
Proof.
  refine
    {|basisIndex := P
    ; basic := member_open
    ; basis_refine := _
    |}.
  intros U A v. destruct (ideal_open_refine U A v) as [x [w k]].
  exists x. exact (w, ideal_open_upper U k).
Defined.

Definition member_family (U : O) (i : ∃ x : P, U (principal x))
  : O
  := member_open i.1.

Lemma member_cover (U : O)
  : U ≈S ajoin (S := O) (member_family U).
Proof.
  split.
  - intros A v. destruct (ideal_open_refine U A v) as [x [w k]].
    exists (x; k). exact w.
  - intros A [[x v] w]. exact (ideal_open_upper U v A w).
Qed.

(** ** The Frame of Scott Opens

    Restrict to principal ideals in one direction. In the
    other direction test whether an ideal meets the upper set.
    Directedness is precisely what makes this preserve meets. *)

(** ** Scott 开集框架

    一个方向限制到主理想，另一个方向检验理想是否与上闭集相交。
    正是有向性保证后一个方向保持二元交。 *)

Let L : Frame@{_ _ _ m} := UpperSetFrame P.

Let Y : TopSpace@{_ _ m _} := AlexSpace P.

Definition principal_map
  : ContMap Y X.
Proof.
  assert (h : is_monotone P D principal).
  { exact (λ x y, snd (principal_order x y)). }
  refine (MakeContMap (MakeFunS_resp
    {|resp_func := principal
    ; resp_proper := monotone_proper h
    |}) _).
  constructor. intros V v x y e. exact (fst v _ _ (h x y e)).
Defined.

Definition hits (V : L)
  : O.
Proof.
  refine (MakeOpenSet X (λ A, ∃ x : P, A x ∧ V x) _).
  constructor. split.
  - intros A B e [x [a v]]. exists x. exact (e x a, v).
  - intros I a d [x [[j w] v]]. exists j, x. exact (w, v).
Defined.

#[program]
Definition UpperToScott
  : FrameMap L O
  := MakeFrameMap
    (MakeFunS_resp {|resp_func := hits; resp_proper := _|}) _.
Next Obligation.
  intros U V [h k]. split; intros A [x [a v]]; exists x.
  - exact (a, h x v).
  - exact (a, k x v).
Qed.
Next Obligation.
  constructor.
  - split; [exact (λ _ _, tt)|]. intros A _.
    destruct (ideal_inhabited (P := P) A) as [x h].
    exists x. exact (h, tt).
  - intros U V. split.
    + intros A [x [a [u v]]]. exact ((x; (a, u)), (x; (a, v))).
    + intros A [[x [a u]] [y [b v]]].
      destruct (ideal_bound (P := P) A x y a b) as [z [c [e f]]].
      exists z.
      exact (c, (upper_closed x z e u, upper_closed y z f v)).
  - intros I F. split.
    + intros A [x [a [j v]]]. exists j, x. exact (a, v).
    + intros A [j [x [a v]]]. exists x. exact (a, (j; v)).
Qed.

(** Pullback along the principal map is invertible on opens. *)

(** 沿主理想映射取逆像在开集上可逆。 *)

Definition principal_open_iso
  : O ≅[FrameCat] OpenFrame Y.
Proof.
  exists (OpenPreimage principal_map),
    ((UpperToScott : Hom[FrameCat] L O) ∘ (alex_open_iso P).1).
  split.
  - intro U. split.
    + intros A [x [a v]]. exact (ideal_open_upper U v A a).
    + exact (ideal_open_refine U).
  - intro V. split.
    + intros x [y [e v]]. exact (@openness Y V _ y x e v).
    + intros x v. exists x. exact (reflexivity x, v).
Defined.

Definition ideal_open_iso
  : O ≅[FrameCat] L
  := iso_trans principal_open_iso (alex_open_iso P).

(** ** Recovering an Ideal from a Point

    A frame point selects exactly the basic opens corresponding
    to members of one ideal. Preservation of top gives a member,
    and preservation of intersection gives directedness. *)

(** ** 从点恢复理想

    框架的点选出的基本开集恰对应一个理想的元素。
    保持最大元给出非空性，保持二元交给出有向性。 *)

Section RecoverIdeal.
Context (p : FramePoint O).

Definition point_member (x : P)
  : Type@{m}
  := p (member_open x).

Definition point_cover (U : O)
  : p U ↔ ∃ x, point_member x ∧ U (principal x).
Proof.
  pose proof (func_proper p _ _ (member_cover U)) as d.
  pose proof (map_ajoin (f := p) (member_family U)) as j.
  split.
  - intro v. destruct (fst j tt (fst d tt v)) as [[x w] k].
    exists x. exact (k, w).
  - intros [x [k w]]. apply (snd d tt). apply (snd j tt).
    exists (x; w). exact k.
Defined.

Definition point_ideal
  : D.
Proof.
  assert (k0 : IsUpper P^od point_member).
  { constructor. intros x y e v.
    refine (frame_map_monotone p (member_open x) (member_open y)
      _ tt v).
    intros A a. exact (lower_closed (P := P) A x y e a). }
  refine (MakeOrderFilter P^od point_member k0 _). constructor.
  - destruct (fst (point_cover ⊤) (snd (map_top (f := p)) tt tt))
      as [x [k _]].
    exists x. exact k.
  - intros x y a b.
    pose (U := (member_open x : O)).
    pose (V := (member_open y : O)).
    destruct (fst (point_cover (U ⊓ V))
      (snd (map_frame_meet (f := p) U V) tt (a, b)))
      as [z [k w]].
    exists z. exact (k, w).
Defined.

Definition point_evaluation (U : O)
  : p U ↔ U point_ideal.
Proof.
  split.
  - intro v. destruct (fst (point_cover U) v) as [x [k w]].
    exact (ideal_open_upper U w point_ideal k).
  - intro v. apply (snd (point_cover U)).
    exact (ideal_open_refine U point_ideal v).
Defined.

End RecoverIdeal.

Definition IdealCompletion_sober
  : is_sober X.
Proof.
  intro p. exists (point_ideal p). split.
  - exact (point_evaluation p).
  - intros A h. split; intro x.
    + exact (snd (h (member_open x))).
    + exact (fst (h (member_open x))).
Defined.

End IdealOpens.
