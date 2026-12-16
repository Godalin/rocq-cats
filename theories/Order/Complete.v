From Cats Require Export
  Order.Lattice.

Local Open Scope order_scope.

(** * Small Families of Bounds

    Choose the size of the indexing types independently of the carrier,
    its equality and its comparison witnesses. A join is a meet in the
    dual order. *)

(** * 小指标族的界

    指标类型的大小独立于载体、相等和比较见证。上确界是反序中的下确界。 *)

Definition is_ameet {S : SetC} `{!HasOrder S}
    {I : Type} (f : I → S) (m : S)
  := (∀ i, m ≤ f i) ∧ (∀ z, (∀ i, z ≤ f i) → z ≤ m).

Definition is_ajoin {S : SetC} `{!HasOrder S}
    {I : Type} (f : I → S) (j : S)
  := @is_ameet S DualOrder I f j.

Minks.Mixin HasAMeet@{u e r i} (S : SetC@{u e})
  extends HasOrder@{u e r} S
  :=
  { ameet {I : Type@{i}} (f : I → S) : S
  ; ameet_universal {I : Type@{i}} (f : I → S) : is_ameet f (ameet f)
  }.
Arguments ameet {_ _ _ _} _.
Arguments ameet_universal {_ _ _ _} _.

Minks.Mixin HasAJoin@{u e r i} (S : SetC@{u e})
  extends HasOrder@{u e r} S
  :=
  { dualAMeet : @HasAMeet@{u e r i} S DualOrder
  }.

(** Choose joins by giving their upper-bound property directly. *)

(** 通过上界泛性质直接选取上确界。 *)

Definition AJoinOfUniversal {S : SetC} `{!HasOrder S}
    (j : ∀ I : Type, (I → S) → S)
    (H : ∀ I f, is_ajoin f (j I f))
  : HasAJoin S
  := {|dualAMeet := @Build_HasAMeet S DualOrder j H|}.

Minks.Struct CompleteMeetSemilattice@{u e r i}
  extends Poset@{u e r}
  with  hasAMeet as hasAMeet : HasAMeet@{u e r i}.

Minks.Struct CompleteJoinSemilattice@{u e r i}
  extends Poset@{u e r}
  with  hasAJoin as hasAJoin : HasAJoin@{u e r i}.

Minks.Struct CompleteLattice@{u e r i}
  extends CompleteMeetSemilattice@{u e r i},
          CompleteJoinSemilattice@{u e r i}
  exports HasCompleteLattice [Poset].

(** ** Lower Bounds and Finite Families

    A Boolean family selects two entries. The empty family has every
    element as a lower bound. Neither operation requires a second choice. *)

(** ** 下界和有限族

    布尔族选取两个元素。任意元素都是空族的下界。这些运算无需额外选择。 *)

Section FamilyMeets.
Context {S : SetC} `{!HasOrder S} `{!HasAMeet S}.

Definition ameet_leq {I : Type} (f : I → S) (i : I)
  : ameet f ≤ f i
  := fst (ameet_universal f) i.

Definition leq_ameet {I : Type} (f : I → S) (z : S)
  : (∀ i, z ≤ f i) → z ≤ ameet f
  := snd (ameet_universal f) z.

Definition HasMeetOfAMeet : HasMeet S.
Proof.
  refine {|meet x y := ameet (λ b : bool, if b then x else y)
         ; meet_universal := _|}.
  intros x y. pose (f := λ b : bool, if b then x else y).
  split.
  - exact (ameet_leq f true, ameet_leq f false).
  - intros z h k. apply leq_ameet. intros [|]; [exact h | exact k].
Defined.

Definition HasTopOfAMeet : HasTop S.
Proof.
  refine {|top := ameet (λ i : Empty_set, match i with end)
         ; leq_top := _|}.
  intro x. apply leq_ameet. intros [].
Defined.

Context `{!IsPreorder S} `{!IsPoset S}.

Global Instance ameet_proper {I : Type}
  : Proper (pointwise_relation I [≈S] ==> [≈S]) (@ameet S _ _ I).
Proof.
  intros f g E. apply leq_antisym; apply leq_ameet; intro i.
  - transitivity (f i); [apply ameet_leq | apply leq_of_equiv, E].
  - transitivity (g i); [apply ameet_leq |].
    apply leq_of_equiv. symmetry. apply E.
Qed.

End FamilyMeets.

(** ** Upper Bounds and Finite Views

    The duality is applied to the whole family, including its witnesses.
    These conversions are explicit because the binary operations are
    computed from the indexed ones. *)

(** ** 上界与有限结构

    对偶作用于整个族及其见证。二元运算由指标族运算算出，故显式进行转换。 *)

Section FamilyJoins.
Context {S : SetC} `{!HasOrder S} `{!HasAJoin S}.

Definition ajoin {I : Type} (f : I → S) : S
  := @ameet S DualOrder dualAMeet I f.

Definition ajoin_universal {I : Type} (f : I → S)
  : is_ajoin f (ajoin f)
  := @ameet_universal S DualOrder dualAMeet I f.

Definition leq_ajoin {I : Type} (f : I → S) (i : I)
  : f i ≤ ajoin f
  := fst (ajoin_universal f) i.

Definition ajoin_leq {I : Type} (f : I → S) (z : S)
  : (∀ i, f i ≤ z) → ajoin f ≤ z
  := snd (ajoin_universal f) z.

Definition HasJoinOfAJoin : HasJoin S
  := {|dualMeet := @HasMeetOfAMeet S DualOrder dualAMeet|}.

Definition HasBottomOfAJoin : HasBottom S
  := {|dualTop := @HasTopOfAMeet S DualOrder dualAMeet|}.

Context `{!IsPreorder S} `{!IsPoset S}.

Global Instance ajoin_proper {I : Type}
  : Proper (pointwise_relation I [≈S] ==> [≈S]) (@ajoin I)
  := @ameet_proper S DualOrder dualAMeet DualIsPreorder DualIsPoset I.

End FamilyJoins.

(** Keep the index universe of the supplied families even though these
    particular applications need only two small indexing types. *)

(** 虽然这里仅用到两个小指标类型，转换仍保留给定族的指标宇宙。 *)

Definition CompleteMeetSemilatticeToMeetSemilattice@{u e r i}
    (P : CompleteMeetSemilattice@{u e r i}) : MeetSemilattice
  := MeetSemilatticeOfPoset P HasMeetOfAMeet.

Definition CompleteJoinSemilatticeToJoinSemilattice@{u e r i}
    (P : CompleteJoinSemilattice@{u e r i}) : JoinSemilattice
  := JoinSemilatticeOfPoset P HasJoinOfAJoin.

Definition CompleteLatticeToLattice@{u e r i}
    (P : CompleteLattice@{u e r i}) : Lattice
  := LatticeOfMeetSemilattice (CompleteMeetSemilatticeToMeetSemilattice P)
       (HasJoinOfAJoin (S := P)).

Definition CompleteLatticeToBoundedLattice@{u e r i}
    (P : CompleteLattice@{u e r i})
  : BoundedLattice
  := BoundedLatticeOfLatticeWithTop
       (LatticeWithTopOfLattice (CompleteLatticeToLattice P)
         (HasTopOfAMeet (S := P)))
       (HasBottomOfAJoin (S := P)).

(** ** Least Fixed Points

    The indexing universe must contain the pairs of an element and
    a pre-fixed-point witness. No bound on the equality universe is
    needed. Only this particular family of meets is used. *)

(** ** 最小不动点

    指标宇宙须容纳元素与前不动点见证组成的对。相等宇宙不受限制。
    这里只使用这个族的下确界。 *)

Section LeastFixedPoint.
Universes u e r i.
Constraint u <= i, r <= i.
Context {P : Poset@{u e r}} `{!HasAMeet@{u e r i} P} (f : P → P).

Definition least_fixed_point : P
  := ameet (λ a : ∃ x, f x ≤ x, a.1).

Definition least_fixed_point_leq (x : P) (h : f x ≤ x)
  : least_fixed_point ≤ x
  := ameet_leq (λ a : ∃ y, f y ≤ y, a.1)
       (existT (λ y, f y ≤ y) x h).

Context (H : is_monotone P P f).

(** The image of the meet is a lower bound, hence itself pre-fixed. *)

(** 下确界的像仍为下界，从而本身也是前不动点。 *)

Definition least_fixed_point_prefixed
  : f least_fixed_point ≤ least_fixed_point.
Proof.
  apply leq_ameet. intros [x h].
  transitivity (f x); [apply H, least_fixed_point_leq, h | exact h].
Defined.

Lemma least_fixed_point_eq
  : f least_fixed_point ≈S least_fixed_point.
Proof.
  apply leq_antisym; [exact least_fixed_point_prefixed |].
  apply least_fixed_point_leq, H, least_fixed_point_prefixed.
Qed.

End LeastFixedPoint.

(** ** Greatest Fixed Points

    Apply the same construction to the reversed order. The index now
    carries a post-fixed-point witness. *)

(** ** 最大不动点

    在反序中应用同一构造。此时指标携带后不动点见证。 *)

Section GreatestFixedPoint.
Context {P : Poset} `{!HasAJoin P} (f : P → P).

Definition greatest_fixed_point : P
  := @least_fixed_point (DualPoset P) dualAMeet f.

Definition leq_greatest_fixed_point (x : P) (h : x ≤ f x)
  : x ≤ greatest_fixed_point
  := @least_fixed_point_leq (DualPoset P) dualAMeet f x h.

Lemma greatest_fixed_point_eq (H : is_monotone P P f)
  : f greatest_fixed_point ≈S greatest_fixed_point.
Proof.
  exact (@least_fixed_point_eq (DualPoset P) dualAMeet f (λ x y, H y x)).
Qed.

End GreatestFixedPoint.
