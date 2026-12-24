From Cats Require Export
  Algebra.Ring.Category
  Algebra.Group.Zero.

#[local]
Open Scope ring_scope.

(** * The Zero Ring

    Both operations on the singleton agree. The multiplicative
    monoid gives the unique incoming map. It preserves sums. *)

(** * 零环

    单点集上的两种运算相同。
    乘法幺半群给出唯一的入箭头，它也保持加法。 *)

#[program]
Definition ZeroRing
  : Ring
  := RingOfMonoid TrivialMonoid
    (AbGroup_hasMagma TrivialAbGroup)
    (AbGroup_isSemigroup TrivialAbGroup)
    (AbGroup_hasUnit TrivialAbGroup)
    (AbGroup_hasInv TrivialAbGroup)
    (AbGroup_isCommMagma TrivialAbGroup) _.
Next Obligation. constructor; intros; exact tt. Qed.

Definition ZeroRing_terminal
  : @is_terminal RingCat ZeroRing.
Proof.
  intro R.
  unshelve eexists (@RingMapOfMonoidMap R ZeroRing
    (snd TrivialMonoid_zero R).1 _).
  - constructor. intros. exact tt.
  - split; [exact I |]. intros f _ x. exact tt.
Defined.

#[global]
Instance RingCat_HasTerminal
  : HasTerminal RingCat
  := Build_HasTerminal RingCat ZeroRing ZeroRing_terminal.

(** A unital map out of the zero ring forces the target to
    collapse, since it preserves both zero and one. *)

(** 零环出发的保幺同态同时保持零和一，
    所以目标环的每个元素都等于零。 *)

Lemma ZeroRing_map_trivial {R : Ring}
    (f : RingMap ZeroRing R) (x : R)
  : x ≈S 0.
Proof.
  assert (E : (1 : R) ≈S 0).
  { transitivity (f tt).
    - symmetry. exact (@map_unit ZeroRing R f _).
    - exact (map_zero f). }
  rewrite <- (unit_r x), E. apply mul_zero_r.
Qed.
