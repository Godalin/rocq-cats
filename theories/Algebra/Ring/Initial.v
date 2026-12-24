From Stdlib Require Import ZArith.ZArith.
From Cats Require Export
  Data.Integer.Ring
  Algebra.Ring.Category
  Cat.Terminal.

#[local]
Open Scope ring_scope.

(** * The Initial Ring

    The unique arrow into any ring is the integer cast.
    Equality of arrows compares their values pointwise. *)

(** * 始环

    到任意环的唯一箭头是整数的典范映射。
    箭头的相等逐点比较映射的取值。 *)

(** ** The Canonical Map into a Ring

    In any unital ring, start at zero and add one or its
    opposite according to the sign of the integer. *)

(** ** 到环的典范映射

    对任意有幺环，从零出发，按整数的符号反复加一或负一。 *)

Section IntegerMap.
Universes u p l.
Context (R : Ring@{u p l}).
Let A := AbGroupOfHasAbGroup R.

Definition integer_cast (z : Z)
  : R
  := match z with
     | Z0 => 0
     | Zpos p => Nat.iter (Pos.to_nat p) (λ x : R, x + 1) 0
     | Zneg p =>
         Nat.iter (Pos.to_nat p) (λ x : R, x + (- (1 : R))) 0
     end.

Local Lemma integer_cast_nat (n : nat)
  : integer_cast (Z.of_nat n)
    = Nat.iter n (λ x : R, x + 1) 0.
Proof.
  destruct n; [reflexivity |].
  cbn [Z.of_nat integer_cast].
  rewrite SuccNat2Pos.id_succ. reflexivity.
Qed.

Local Lemma integer_cast_neg_nat (n : nat)
  : integer_cast (Z.opp (Z.of_nat n))
    = Nat.iter n (λ x : R, x + (- (1 : R))) 0.
Proof.
  destruct n; [reflexivity |].
  cbn [Z.of_nat Z.opp integer_cast].
  rewrite SuccNat2Pos.id_succ. reflexivity.
Qed.

Lemma integer_cast_succ (z : Z)
  : integer_cast (Z.succ z) ≈S integer_cast z + 1.
Proof.
  induction z using integer_cases.
  - rewrite <- Nat2Z.inj_succ, !integer_cast_nat. reflexivity.
  - destruct n as [|n].
    + reflexivity.
    + replace (Z.succ (- Z.of_nat (S n)))%Z with (- Z.of_nat n)%Z
        by now rewrite Nat2Z.inj_succ, Z.opp_succ, Z.succ_pred.
      rewrite !integer_cast_neg_nat.
      cbn [Nat.iter nat_rect].
      rewrite assoc, inv_l, unit_r. reflexivity.
Qed.

Lemma integer_cast_one
  : integer_cast 1%Z ≈S 1.
Proof. apply unit_l. Qed.

Lemma integer_cast_add (x y : Z)
  : integer_cast (x + y)%Z ≈S integer_cast x + integer_cast y.
Proof.
  refine (integer_step_unique (G := A)
    (λ z, integer_cast (x + z)%Z)
    (λ z, integer_cast x + integer_cast z) 1 _ _ _ y).
  - rewrite Z.add_0_r. symmetry. apply unit_r.
  - intro z. rewrite Z.add_succ_r. apply integer_cast_succ.
  - intro z. rewrite integer_cast_succ. symmetry. apply assoc.
Qed.

Lemma integer_cast_mul (x y : Z)
  : integer_cast (x * y)%Z ≈S integer_cast x ⋅ integer_cast y.
Proof.
  refine (integer_step_unique (G := A)
    (λ z, integer_cast (z * y)%Z)
    (λ z, integer_cast z ⋅ integer_cast y) (integer_cast y)
    _ _ _ x).
  - symmetry. apply mul_zero_l.
  - intro z. rewrite Z.mul_succ_l. apply integer_cast_add.
  - intro z. rewrite integer_cast_succ, mul_add_r, unit_l.
    reflexivity.
Qed.

(** The unique unital ring map sends [z] to [z] copies of one,
    with the additive sign of [z]. *)

(** 唯一的保幺环同态将 [z] 映到按其符号取的单位元整数倍。 *)

#[program]
Definition IntegerRing_map
  : RingMap IntegerRing@{u p l} R
  := MakeRingMap
    (MakeFunS_resp {|resp_func := integer_cast|})
    {|map_bop := integer_cast_mul|}
    {|map_unit := integer_cast_one|}
    {|map_bop := integer_cast_add|}.
Next Obligation. intros x y E. subst. reflexivity. Qed.

Lemma IntegerRing_map_unique (f : RingMap IntegerRing@{u p l} R)
    (z : Z)
  : f z ≈S IntegerRing_map z.
Proof.
  refine (integer_step_unique (G := A)
    f integer_cast 1 _ _ integer_cast_succ z).
  - exact (map_zero f).
  - intro n. rewrite <- Z.add_1_r.
    change (f ((n : IntegerRing@{u p l}) + 1) ≈S f n + 1).
    rewrite map_add. apply bop_proper; [reflexivity |].
    exact (map_unit (f := f)).
Qed.

End IntegerMap.

(** ** The Universal Property *)

(** ** 泛性质 *)

Definition IntegerRing_initial
  : @is_initial RingCat IntegerRing.
Proof.
  intro R. exists (IntegerRing_map R).
  split; [exact I |]. intros f _.
  exact (IntegerRing_map_unique R f).
Defined.

(** Select the integer ring and keep its arrows computational. *)

(** 选定整数环，并保留始箭头的计算行为。 *)

#[global]
Instance RingCat_HasInitial
  : HasInitial RingCat
  :=
  {|hasOpTerminal :=
    {|Term := IntegerRing
    ; terminal_universal := IntegerRing_initial
    |}
  |}.
