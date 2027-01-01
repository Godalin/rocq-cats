From Cats.DomainTheory.DCPO Require Export
  Core.
From Cats.Topology Require Export
  Open.

#[local]
Open Scope order_scope.

(** * The Scott Topology

    Scott opens are upper sets inaccessible by small directed
    joins. For an intersection, directedness brings the two
    membership witnesses to a common stage. *)

(** * Scott 拓扑

    Scott 开集是小有向上确界不可达的上闭集。对二元交，
    有向性把两个隶属见证送到同一项。 *)

Section ScottOpens.
Universes i m.
Context (D : DCPO@{_ _ _ i}).

Definition is_scott_open (U : D → Type@{m})
  := is_upper (@leq D _) U ∧
    (∀ (I : Type@{i}) (a : I → D) (h : is_directed a),
      U (djoin a h) → ∃ j, U (a j)).

Definition ScottTopology
  : HasTopology@{_ _ m _} D.
Proof.
  refine
    {|is_open := is_scott_open
    ; open_ext := _
    ; open_transport U h x y e := fst h x y (leq_of_equiv x y e)
    ; open_full := (upper_const _ unit, λ _ _ h _, (fst h; tt))
    ; open_inter := _
    ; open_union := _
    |}.
  - intros U V E [p q]. split; [exact (upper_ext _ E p)|].
    intros I a h v. destruct (q I a h (snd (E _) v)) as [j w].
    exists j. exact (fst (E _) w).
  - intros U V [p q] [s t]. split; [exact (upper_inter _ p s)|].
    intros I a h [u v]. destruct (q I a h u) as [j b].
    destruct (t I a h v) as [k c].
    destruct (snd h j k) as [l [x y]].
    exists l. exact (p _ _ x b, s _ _ y c).
  - intros J U f.
    split; [exact (upper_union _ U (λ j, fst (f j)))|].
    intros I a h [j v]. destruct (snd (f j) I a h v) as [k w].
    exists k. exists j. exact w.
Defined.

Definition ScottSpace
  : TopSpace
  := MakeTopSpace D ScottTopology.

End ScottOpens.

(** ** From Orders to Spaces

    A Scott map carries a directed join to a least upper bound,
    so a Scott open meeting that bound meets the image family. *)

(** ** 从序到空间

    Scott 映射把有向上确界送到像族的最小上界。
    因而包含该上界的 Scott 开集也包含像族的某一项。 *)

Definition scott_continuous {D E : DCPO} (f : ScottMap D E)
  : IsContinuous (ScottSpace D) (ScottSpace E) (scott_resp f).
Proof.
  constructor. intros U [p q]. split.
  - intros x y e. exact (p _ _ (scott_mono (f := f) x y e)).
  - intros I a h v.
    pose (d := directed_image (scott_mono (f := f)) h).
    apply (q I (λ j, f (a j)) d).
    exact (p _ _ (snd (scott_join (f := f) a h) _
      (leq_djoin _ d)) v).
Defined.

#[program]
Definition ScottF
  : Fct DCPOCat TopCat
  := MakeFct
    {|fobj := ScottSpace
    ; fmap _ _ f := MakeContMap (scott_resp f) (scott_continuous f)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g e. exact e. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** ** Compact Tests

    A principal upper set is Scott open exactly when its
    generator is compact. On an algebraic dcpo these opens
    distinguish the order and refine every open. *)

(** ** 紧元素检验

    主上集为 Scott 开集当且仅当其生成元紧。在代数有向完备
    偏序中，这些开集既能检出序关系，又能加细每个开集。 *)

Section CompactTests.
Universes r i m.
Constraint r <= m.
Context {D : DCPO@{_ _ r i}}.
Let X : TopSpace@{_ _ m _} := ScottSpace D.

Definition compact_iff_open (x : D)
  : is_compact x ↔ is_open X (λ y, x ≤ y).
Proof.
  split.
  - intro k. split; [exact (λ _ _ p q, transitivity q p) | exact k].
  - exact snd.
Defined.

Context `{!IsAlgebraic D}.

Definition compact_test (x y : D)
    (h : ∀ k, is_compact k → k ≤ x → k ≤ y)
  : x ≤ y.
Proof.
  destruct (compact_basis x) as [I [a [d [k p]]]].
  exact (snd p y (λ j, h _ (k j) (fst p j))).
Defined.

Definition scott_specialization (x y : D)
  : specializes (X := X) x y ↔ x ≤ y.
Proof.
  split.
  - intro p. apply compact_test. intros k h.
    exact (p _ (fst (compact_iff_open k) h)).
  - intros p U h. exact (fst h x y p).
Defined.

Lemma ScottSpace_t0 : is_t0 X.
Proof.
  intros x y e. apply leq_antisym.
  - apply (fst (scott_specialization x y)).
    intros U h. exact (fst (e U h)).
  - apply (fst (scott_specialization y x)).
    intros U h. exact (snd (e U h)).
Qed.

Definition scott_open_compact (U : OpenSet X) (x : D) (v : U x)
  : ∃ k, is_compact k ∧ U k ∧ k ≤ x.
Proof.
  destruct (compact_basis x) as [I [a [d [c b]]]].
  destruct (@openness X U _) as [p q].
  destruct (q I a d (p _ _ (snd b _ (leq_djoin a d)) v))
    as [j w].
  exists (a j). exact (c j, (w, fst b j)).
Defined.

End CompactTests.

(** When the target is algebraic, topological continuity
    recovers monotonicity and preservation of directed joins.
    The source need not be algebraic. *)

(** 若目标为代数有向完备偏序，拓扑连续性即推出单调性和
    保持有向上确界。源偏序无须是代数的。 *)

Section RecoverScott.
Universes i r m.
Constraint r <= m.
Context {D : DCPO@{_ _ _ i}} {E : DCPO@{_ _ r i}}
  `{!IsAlgebraic E}.
Let X : TopSpace@{_ _ m _} := ScottSpace D.
Let Y : TopSpace@{_ _ m _} := ScottSpace E.
Context (f : ContMap X Y).

Definition continuous_scott_mono
  : is_monotone D E f.
Proof.
  intros x y p. apply (fst (scott_specialization (D := E) _ _)).
  exact (specialization_monotone f x y (λ U h, fst h x y p)).
Defined.

Definition continuous_scott
  : IsScott D E f.
Proof.
  constructor; [exact continuous_scott_mono|].
  intros I a h. split.
  - intro j. exact (continuous_scott_mono _ _ (leq_djoin a h j)).
  - intros z b. apply (compact_test (D := E)).
    intros k c p.
    pose (u := fst (compact_iff_open (D := E) k) c).
    destruct (snd (@open_preimage X Y f _ (λ y, k ≤[E] y) u)
      I a h p) as [j q].
    exact (leq_trans _ _ _ q (b j)).
Defined.

End RecoverScott.
