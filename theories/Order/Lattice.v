From Cats Require Export
  Order.Core.

Local Open Scope order_scope.

(** * Finite Bounds and Lattices *)

(** * 有限界与格 *)

(** ** Reversing Comparisons

    Keep the setoid and reverse only the arguments of its relation.
    The reverse order is selected explicitly. *)

(** ** 反转比较

    保留广集，只反转关系的两个参数。反序由使用者显式选定。 *)

Section Duality.
Context {S : SetC} `{!HasOrder S}.

Definition DualOrder : HasOrder S
  := {|leq x y := y ≤ x|}.

Context `{!IsPreorder S}.

Program Definition DualIsPreorder : @IsPreorder S DualOrder
  :=
  {|leq_of_equiv := _
  ; leq_trans := _
  |}.
Next Obligation. apply leq_of_equiv. symmetry. assumption. Defined.
Next Obligation. apply (leq_trans z y x); assumption. Defined.

Program Definition DualIsPoset `{!IsPoset S}
  : @IsPoset S DualOrder DualIsPreorder
  := {|leq_antisym := _|}.
Next Obligation. apply leq_antisym; assumption. Qed.

End Duality.

Definition DualPreorder (P : Preorder) : Preorder
  := MakePreorder P DualOrder DualIsPreorder.

Definition DualPoset (P : Poset) : Poset
  := MakePoset P DualOrder DualIsPreorder DualIsPoset.

(** ** Candidates and Chosen Operations

    A meet records both projections and a way to combine lower bounds.
    Joins and bottom elements use the same data in the reverse order. *)

(** ** 候选与选定运算

    下确界给出两个投影和合成下界的方法。上确界和最小元在反序中
    复用同样的数据。 *)

Section Candidates.
Context {S : SetC} `{!HasOrder S}.

Definition is_meet (x y m : S)
  := (m ≤ x ∧ m ≤ y) ∧ (∀ z, z ≤ x → z ≤ y → z ≤ m).

Definition is_top (t : S) := ∀ x, x ≤ t.

End Candidates.

Definition is_join {S : SetC} `{!HasOrder S} (x y j : S)
  := @is_meet S DualOrder x y j.

Definition is_bottom {S : SetC} `{!HasOrder S} (b : S)
  := @is_top S DualOrder b.

Minks.Mixin HasMeet (S : SetC)
  extends HasOrder S
  :=
  { meet : S → S → S
  ; meet_universal (x y : S) : is_meet x y (meet x y)
  }.
Arguments meet {_ _ _} _ _.

Infix "⊓" := meet
  (at level 40, left associativity)
  : order_scope.

Minks.Mixin HasJoin (S : SetC)
  extends HasOrder S
  :=
  { dualMeet : @HasMeet S DualOrder
  }.

Definition join {S : SetC} `{!HasOrder S} `{!HasJoin S}
  : S → S → S
  := @meet S DualOrder dualMeet.

Infix "⊔" := join
  (at level 41, right associativity)
  : order_scope.

Minks.Mixin HasTop (S : SetC)
  extends HasOrder S
  :=
  { top : S
  ; leq_top : is_top top
  }.
Arguments top {_ _ _}.
Arguments leq_top {_ _ _} _.

Minks.Mixin HasBottom (S : SetC)
  extends HasOrder S
  :=
  { dualTop : @HasTop S DualOrder
  }.

Definition bottom {S : SetC} `{!HasOrder S} `{!HasBottom S}
  : S := @top S DualOrder dualTop.

Notation "'⊤'" := top
  (at level 0)
  : order_scope.

Notation "'⊥'" := bottom
  (at level 0)
  : order_scope.

(** Choose an upper bound operation directly from its universal law. *)

(** 由泛性质直接选取上界运算。 *)

Definition JoinOfUniversal {S : SetC} `{!HasOrder S}
    (j : S → S → S) (H : ∀ x y, is_join x y (j x y))
  : HasJoin S
  := {|dualMeet := @Build_HasMeet S DualOrder j H|}.

Definition BottomOfLeast {S : SetC} `{!HasOrder S}
    (b : S) (H : is_bottom b)
  : HasBottom S
  := {|dualTop := @Build_HasTop S DualOrder b H|}.

(** Both semilattices share the selected partial order. Bounds can be
    chosen independently of each other. *)

(** 两个半格共享选定的偏序。最大元和最小元可以独立选取。 *)

Minks.Struct MeetSemilattice
  extends Poset
  with  hasMeet as hasMeet : HasMeet.

Minks.Struct JoinSemilattice
  extends Poset
  with  hasJoin as hasJoin : HasJoin.

Minks.Struct Lattice
  extends MeetSemilattice, JoinSemilattice
  exports HasLattice [Poset].

Minks.Struct LatticeWithTop
  extends Lattice
  with  hasTop as hasTop : HasTop.

Minks.Struct LatticeWithBottom
  extends Lattice
  with  hasBottom as hasBottom : HasBottom.

Minks.Struct BoundedLattice
  extends LatticeWithTop, LatticeWithBottom.

(** ** Lower Bounds

    Projection and pairing use only the relation. Order laws give
    monotonicity, and antisymmetry turns mutual bounds into equations. *)

(** ** 下界

    投影和配对只用关系。序律给出单调性，反对称性把双向界转为等式。 *)

Section Meets.
Context {S : SetC} `{!HasOrder S} `{!HasMeet S}.

Definition meet_leq_l (x y : S) : x ⊓ y ≤ x
  := fst (fst (meet_universal x y)).

Definition meet_leq_r (x y : S) : x ⊓ y ≤ y
  := snd (fst (meet_universal x y)).

Definition leq_meet {x y z : S} : z ≤ x → z ≤ y → z ≤ x ⊓ y
  := snd (meet_universal x y) z.

Context `{!IsPreorder S}.

Definition meet_monotone {x x' y y' : S}
    (h : x ≤ x') (k : y ≤ y')
  : x ⊓ y ≤ x' ⊓ y'
  := leq_meet (transitivity (meet_leq_l x y) h)
       (transitivity (meet_leq_r x y) k).

Context `{!IsPoset S}.

Global Instance meet_proper
  : Proper ([≈S] ==> [≈S] ==> [≈S]) (@meet S _ _).
Proof.
  intros x x' e y y' f. apply leq_antisym; apply meet_monotone;
    apply leq_of_equiv; [exact e | exact f | symmetry; exact e |
      symmetry; exact f].
Qed.

Lemma meet_comm (x y : S) : x ⊓ y ≈S y ⊓ x.
Proof.
  apply leq_antisym; (apply leq_meet; [apply meet_leq_r | apply meet_leq_l]).
Qed.

Lemma meet_idem (x : S) : x ⊓ x ≈S x.
Proof.
  apply leq_antisym; [apply meet_leq_l | apply leq_meet; reflexivity].
Qed.

Lemma meet_assoc (x y z : S) : x ⊓ y ⊓ z ≈S x ⊓ (y ⊓ z).
Proof.
  apply leq_antisym; apply leq_meet.
  - transitivity (x ⊓ y); apply meet_leq_l.
  - apply leq_meet; [| apply meet_leq_r].
    transitivity (x ⊓ y); [apply meet_leq_l | apply meet_leq_r].
  - apply leq_meet; [apply meet_leq_l |].
    transitivity (y ⊓ z); [apply meet_leq_r | apply meet_leq_l].
  - transitivity (y ⊓ z); apply meet_leq_r.
Qed.

Lemma meet_top `{!HasTop S} (x : S) : x ⊓ ⊤ ≈S x.
Proof.
  apply leq_antisym; [apply meet_leq_l |].
  apply leq_meet; [reflexivity | apply leq_top].
Qed.

End Meets.

(** ** Upper Bounds by Duality

    Read the lower-bound laws in the opposite order. *)

(** ** 对偶得到的上界

    在反序中读取下界定律。 *)

Section Joins.
Context {S : SetC} `{!HasOrder S}.

Definition bottom_leq `{!HasBottom S} : is_bottom (⊥ : S)
  := @leq_top S DualOrder dualTop.

Context `{!HasJoin S}.

Definition join_universal (x y : S) : is_join x y (x ⊔ y)
  := @meet_universal S DualOrder dualMeet x y.

Definition leq_join_l (x y : S) : x ≤ x ⊔ y
  := @meet_leq_l S DualOrder dualMeet x y.

Definition leq_join_r (x y : S) : y ≤ x ⊔ y
  := @meet_leq_r S DualOrder dualMeet x y.

Definition join_leq {x y z : S} : x ≤ z → y ≤ z → x ⊔ y ≤ z
  := @leq_meet S DualOrder dualMeet x y z.

Context `{!IsPreorder S}.

Definition join_monotone {x x' y y' : S}
    (h : x ≤ x') (k : y ≤ y')
  : x ⊔ y ≤ x' ⊔ y'
  := @meet_monotone S DualOrder dualMeet DualIsPreorder x' x y' y h k.

Context `{!IsPoset S}.

Global Instance join_proper
  : Proper ([≈S] ==> [≈S] ==> [≈S]) (@join S _ _)
  := @meet_proper S DualOrder dualMeet DualIsPreorder DualIsPoset.

Lemma join_comm (x y : S) : x ⊔ y ≈S y ⊔ x.
Proof.
  exact (@meet_comm S DualOrder dualMeet DualIsPreorder DualIsPoset x y).
Qed.

Lemma join_idem (x : S) : x ⊔ x ≈S x.
Proof.
  exact (@meet_idem S DualOrder dualMeet DualIsPreorder DualIsPoset x).
Qed.

Lemma join_assoc (x y z : S) : (x ⊔ y) ⊔ z ≈S x ⊔ y ⊔ z.
Proof.
  exact (@meet_assoc S DualOrder dualMeet DualIsPreorder
    DualIsPoset x y z).
Qed.

Lemma join_bottom `{!HasBottom S} (x : S) : x ⊔ ⊥ ≈S x.
Proof.
  exact (@meet_top S DualOrder dualMeet DualIsPreorder
    DualIsPoset dualTop x).
Qed.

End Joins.

(** ** Absorption and Distributivity

    The two operations use one order. Absorption follows from their
    universal properties. One distributive law implies its dual. *)

(** ** 吸收律与分配律

    两个运算共享同一序。吸收律来自泛性质，一个分配律蕴含其对偶。 *)

Minks.Mixin IsDistributiveLattice (S : SetC)
  extends HasMeet S, HasJoin S
  :=
  { meet_join_distr (x y z : S)
      : x ⊓ (y ⊔ z) ≈S (x ⊓ y) ⊔ (x ⊓ z)
  }.

Minks.Struct DistributiveLattice
  extends Lattice
  with  isDistributiveLattice as isDistributiveLattice
          : IsDistributiveLattice.

Minks.Struct BoundedDistributiveLattice
  extends BoundedLattice, DistributiveLattice.

Section Absorption.
Context {S : SetC} `{!HasOrder S} `{!IsPreorder S} `{!IsPoset S}
    `{!HasMeet S} `{!HasJoin S}.

Lemma meet_join_absorb (x y : S) : x ⊓ (x ⊔ y) ≈S x.
Proof.
  apply leq_antisym; [apply meet_leq_l |].
  apply leq_meet; [reflexivity | apply leq_join_l].
Qed.

Lemma join_meet_absorb (x y : S) : x ⊔ (x ⊓ y) ≈S x.
Proof.
  apply leq_antisym; [| apply leq_join_l].
  apply join_leq; [reflexivity | apply meet_leq_l].
Qed.

Lemma join_meet_distr `{!IsDistributiveLattice S} (x y z : S)
  : x ⊔ (y ⊓ z) ≈S (x ⊔ y) ⊓ (x ⊔ z).
Proof.
  rewrite meet_join_distr, (meet_comm (x ⊔ y) x), meet_join_absorb.
  rewrite (meet_comm (x ⊔ y) z), meet_join_distr.
  rewrite <- join_assoc, (meet_comm z x), join_meet_absorb.
  rewrite (meet_comm z y). reflexivity.
Qed.

End Absorption.
