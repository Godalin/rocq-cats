From Stdlib Require Import ZArith.ZArith.
From Cats Require Export Algebra.Group.Abelian.
From Cats Require Import Algebra.Group.Equation.

#[local]
Open Scope Z_scope.

(** * The Additive Group of Integers *)

(** * 整数加法群 *)

#[program]
Definition IntegerS@{u p}
  : SetC@{u p}
  := MakeSetC Z
    {|set_equiv := @eq Z
    ; set_equivalence := ltac:(split; red; intros; congruence)
    |}.

#[program]
Definition IntegerAddition@{u p l}
  : AbGroup@{u p l}
  := MakeAbGroup IntegerS
    {|bop := Z.add|}
    {|assoc := _|}
    {|bop_unit := 0
    ; isUnit :=
      {|unit_l := Z.add_0_l
      ; unit_r := Z.add_0_r
      |}
    |}
    {|inv := Z.opp
    ; isInv :=
      {|inv_l := Z.add_opp_diag_l
      ; inv_r := Z.add_opp_diag_r
      |}
    |}
    {|comm := Z.add_comm|}.
Next Obligation. intros x y E a b H. subst. reflexivity. Qed.
Next Obligation. symmetry. apply Z.add_assoc. Qed.

(** Split an integer into a natural number or its opposite.
    Both branches may return Type-valued witnesses. *)

(** 把整数分成自然数和自然数的相反数两种情形。
    两个分支都可以返回 Type 值见证。 *)

Definition integer_cases (P : Z → Type)
    (pos : ∀ n, P (Z.of_nat n))
    (neg : ∀ n, P (- Z.of_nat n)) (z : Z)
  : P z.
Proof.
  destruct z as [|p|p].
  - exact (pos O).
  - rewrite <- (positive_nat_Z p). apply pos.
  - change (P (- Z.pos p)).
    rewrite <- (positive_nat_Z p). apply neg.
Defined.

(** A reversible successor step propagates a witness from zero
    to every integer, including the negative half-line. *)

(** 可逆的后继步骤把零处的见证传到所有整数，包括负半轴。 *)

Definition integer_induction (P : Z → Type) (base : P 0)
    (step : ∀ z, P z ↔ P (Z.succ z)) (z : Z)
  : P z.
Proof.
  induction z using integer_cases.
  - induction n; [exact base |].
    rewrite Nat2Z.inj_succ. apply (fst (step _)). assumption.
  - induction n; [exact base |].
    apply (snd (step _)).
    rewrite Nat2Z.inj_succ, Z.opp_succ, Z.succ_pred.
    assumption.
Defined.

(** ** Integer Recursion in a Group

    Fix a group and multiply on the right by the same element
    at each step. *)

(** ** 群中的整数递推

    固定一个群，每一步都在右边乘以同一个元素。 *)

Section IntegerRecursion.
#[local]
Open Scope algebra_scope.
Context {G : Group}.

(** Two maps with the same increment agree everywhere as soon
    as they agree at zero. Cancellation gives the backward step. *)

(** 增量相同的两个映射只要在零处相等便处处相等。
    消去律给出反向步骤。 *)

Lemma integer_step_unique (f g : Z → G) (a : G)
    (E : f 0%Z ≈S g 0%Z)
    (F : ∀ z, f (Z.succ z) ≈S f z ⋅ a)
    (H : ∀ z, g (Z.succ z) ≈S g z ⋅ a) (z : Z)
  : f z ≈S g z.
Proof.
  refine (integer_induction (λ n, f n ≈S g n) E _ z).
  intro n.
  rewrite F, H. split.
  - intro K. rewrite K. reflexivity.
  - apply cancel_r.
Qed.

End IntegerRecursion.
