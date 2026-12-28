From Stdlib Require Import ZArith.ZArith.
From Cats.Data.Integer Require Export Ring.
From Cats.Topology Require Export Spectrum.
From Cats.Set.Closure Require Import Core.

#[local]
Open Scope Z_scope.

(** * The Spectrum of the Integers

    The zero ideal is prime. Decide whether the first factor
    vanishes before using the zero-product law, so the choice
    of a factor is available as data. *)

(** * 整数环的素谱

    零理想是素理想。先判定第一个因子是否为零，再用零乘积律，
    从而能给出具体的因子选择。 *)

Definition IntegerGeneric
  : Spectrum IntegerCommRing.
Proof.
  refine (PrimeIdealOfIdeal IntegerCommRing
    (ZeroIdeal IntegerCommRing) _).
  constructor.
  - intro h. discriminate.
  - intros x y e. change (x * y = 0) in e.
    destruct (Z.eq_dec x 0) as [h|h].
    + left. exact h.
    + right. change (y = 0).
      destruct (proj1 (Z.mul_eq_0 x y) e); [contradiction|assumption].
Defined.

(** Even integers form the ideal at two. Parity of a product
    determines which factor to return. *)

(** 偶数构成素数二对应的理想。用乘积的奇偶性选出偶因子。 *)

Definition EvenIdeal
  : Ideal IntegerCommRing.
Proof.
  refine (MakeIdeal IntegerCommRing (λ a, Z.even a = true) _ _).
  - constructor.
    + intros x y e. change (x = y) in e. rewrite e. reflexivity.
    + reflexivity.
    + intros x y p q. change (Z.even (x + y) = true).
      rewrite Z.even_add, p, q. reflexivity.
    + intros x p. change (Z.even (- x) = true).
      rewrite Z.even_opp. exact p.
  - constructor.
    + intros a x p. change (Z.even (a * x) = true).
      rewrite Z.even_mul, p. apply Bool.orb_true_r.
    + intros a x p. change (Z.even (x * a) = true).
      rewrite Z.even_mul, p. reflexivity.
Defined.

Definition IntegerAtTwo
  : Spectrum IntegerCommRing.
Proof.
  refine (PrimeIdealOfIdeal IntegerCommRing EvenIdeal _).
  constructor.
  - intro h. discriminate.
  - intros x y h. change (Z.even (x * y) = true) in h.
    rewrite Z.even_mul in h. destruct (Z.even x) eqn:e.
    + left. exact e.
    + right. exact h.
Defined.

(** Every nonempty open contains the zero ideal. The basic
    open at two contains it but excludes the even ideal. *)

(** 每个非空开集都含零理想。由二定义的基本开集包含零理想，
    却不含偶数理想。 *)

Lemma IntegerGeneric_specializes (P : Spectrum IntegerCommRing)
  : specializes P IntegerGeneric.
Proof.
  apply Spectrum_inclusion. intros a h. change (a = 0) in h.
  rewrite h. exact (@subgroup_unit _ P _).
Qed.

Lemma IntegerAtTwo_separated
  : ¬ specializes IntegerGeneric IntegerAtTwo.
Proof.
  intro h.
  pose proof (fst (Spectrum_specialization _ _ _) h 2) as k.
  apply k.
  - intro e. discriminate.
  - reflexivity.
Qed.

(** The singleton consisting of the zero ideal is dense. *)

(** 零理想构成的单点集稠密。 *)

Lemma IntegerGeneric_dense (P : Spectrum IntegerCommRing)
  : @TopClos _ (Spectrum_HasBasis IntegerCommRing)
      (λ Q, Q ≈S IntegerGeneric) P.
Proof.
  exact (snd (@TopClos_point _ (Spectrum_HasBasis _)
    P IntegerGeneric) (IntegerGeneric_specializes P)).
Qed.
