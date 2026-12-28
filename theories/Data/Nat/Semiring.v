From Stdlib Require Import
  Arith.PeanoNat.
From Cats Require Import
  Algebra.Monoid.Morphism
  Algebra.Ring.Core
  Data.Nat.Core.

(** * The Natural Number Semiring

    Addition and multiplication share [NatS]. The zero laws are
    arithmetic facts here, as additive cancellation by negatives
    is unavailable. *)

(** * 自然数半环

    加法和乘法共享 [NatS]。自然数没有加法逆元，
    零的吸收律直接取自算术。 *)

Program Definition NatAddition : CommMonoid
  := MakeCommMonoid NatS
    {|bop := Nat.add|}
    {|assoc := _|}
    {|bop_unit := 0%nat
    ; isUnit :=
        {|unit_l := Nat.add_0_l
        ; unit_r := Nat.add_0_r
        |}
    |}
    {|comm := Nat.add_comm|}.
Next Obligation. symmetry. apply Nat.add_assoc. Qed.

Program Definition NatMultiplication : Monoid
  := MakeMonoid NatS
    {|bop := Nat.mul|}
    {|assoc := _|}
    {|bop_unit := 1%nat
    ; isUnit :=
        {|unit_l := Nat.mul_1_l
        ; unit_r := Nat.mul_1_r
        |}
    |}.
Next Obligation. symmetry. apply Nat.mul_assoc. Qed.

(** The two monoids determine the selected semiring operations. *)

(** 两个幺半群确定选定的半环运算。 *)

Program Definition NatSemiring : Semiring
  := SemiringOfMonoid NatMultiplication
    (CommMonoid_hasMagma NatAddition)
    (CommMonoid_isSemigroup NatAddition)
    (CommMonoid_hasUnit NatAddition)
    (CommMonoid_isCommMagma NatAddition)
    {|mul_add_l := Nat.mul_add_distr_l
    ; mul_add_r := Nat.mul_add_distr_r
    |}
    {|mul_zero_l := Nat.mul_0_l
    ; mul_zero_r := Nat.mul_0_r
    |}.

Program Definition NatCommSemiring : CommSemiring
  := CommSemiringOfSemiring NatSemiring {|comm := Nat.mul_comm|}.

#[local]
Open Scope algebra_scope.

(** ** Powers as a Monoid Map

    Sending one to [a] extends uniquely along addition. *)

(** ** 幂作为幺半群同态

    把一送到 [a]，可按加法唯一延拓为幺半群同态。 *)

Section Powers.
Context {M : Monoid} (a : M).

Fixpoint power (n : nat)
  : M
  := match n with
     | O => 1
     | S k => a ⋅ power k
     end.

Lemma power_add (i j : nat)
  : power (i + j) ≈S power i ⋅ power j.
Proof.
  induction i as [|i ih].
  - symmetry. apply unit_l.
  - cbn [Nat.add power]. rewrite ih, assoc. reflexivity.
Qed.

#[program]
Definition PowersMap
  : MonoidMap NatAddition M
  := MakeMonoidMap (MakeFunS_resp {|resp_func := power|})
    {|map_bop := power_add|} {|map_unit := reflexivity _|}.

Lemma PowersMap_one
  : PowersMap 1%nat ≈S a.
Proof. apply unit_r. Qed.

Lemma PowersMap_unique (f : MonoidMap NatAddition M)
    (e : f 1%nat ≈S a)
  : f ≈f PowersMap.
Proof.
  intro n. change (f n ≈S power n).
  induction n as [|n ih].
  - exact (map_unit (f := f)).
  - transitivity (f 1%nat ⋅ f n).
    + exact (map_bop (f := f) 1%nat n).
    + apply bop_proper; assumption.
Qed.

End Powers.

(** In a commutative monoid, powers distribute over products.
    Iteration of powers only uses associativity and the unit. *)

(** 交换幺半群中，乘积的幂等于幂的乘积。
    幂的迭代只用结合律和单位元。 *)

Lemma power_mul {M : CommMonoid} (a b : M) (n : nat)
  : power (a ⋅ b) n ≈S power a n ⋅ power b n.
Proof.
  induction n as [|n ih].
  - symmetry. apply unit_l.
  - cbn [power]. rewrite ih.
    exact (interchange (M := M) a b (power a n) (power b n)).
Qed.

Lemma power_power {M : Monoid} (a : M) (n m : nat)
  : power (power a n) m ≈S power a (m * n).
Proof.
  induction m as [|m ih].
  - reflexivity.
  - cbn [power Nat.mul]. rewrite ih. symmetry. apply power_add.
Qed.

#[global]
Instance power_proper (M : Monoid)
  : Proper ([≈S] ==> eq ==> [≈S]) (@power M).
Proof.
  intros a b e n m k. subst m.
  induction n as [|n ih]; [reflexivity|].
  cbn [power]. apply bop_proper; assumption.
Qed.
