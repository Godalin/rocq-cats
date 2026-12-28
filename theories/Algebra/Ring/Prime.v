From Cats.Algebra.Ring Require Export Ideal.
From Cats.Order Require Export Core.

#[local]
Open Scope ring_scope.

(** * Prime Ideals

    Primality supplies a choice of factor for each product
    in a proper ideal. Membership need not be decidable. *)

(** * 素理想

    对属于真理想的任意乘积，素性给出属于理想的一个因子。
    不要求隶属关系可判定。 *)

Minks.Mixin IsPrime (R : CommRing) (P : R → Type)
  :=
  { prime_excludes_one : ¬ P 1
  ; prime_factor (x y : R) : P (x ⋅ y) → P x ∨ P y
  }.

Minks.Struct PrimeIdeal (R : CommRing)
  extends Ideal R
  with  isPrime : IsPrime [R, member].

Arguments prime_factor {_ _ _} _ _ _.

(** ** Inclusion and Basic Opens

    Points are equal by mutual inclusion. Avoiding a product
    means avoiding both factors. *)

(** ** 包含序与基本开集

    互相包含的点相等。一个乘积不属于素理想，恰好等价于
    两个因子都不属于它。 *)

Section Primes.
Context (R : CommRing).

Definition PrimePoset
  : Poset.
Proof.
  refine (@PosetOfRelation (PrimeIdeal R)
    (λ P Q, ∀ a, P a → Q a) _).
  split.
  - exact (λ _ _ p, p).
  - exact (λ _ _ _ h k a p, k a (h a p)).
Defined.

Definition avoids (a : R) (P : PrimePoset)
  := ¬ P a.

Lemma avoids_one (P : PrimePoset)
  : avoids 1 P.
Proof. exact (@prime_excludes_one R P _). Qed.

Lemma avoids_mul (a b : R) (P : PrimePoset)
  : avoids (a ⋅ b) P ↔ avoids a P ∧ avoids b P.
Proof.
  split.
  - intro h. split.
    + exact (λ p, h (ideal_mul_r b a p)).
    + exact (λ p, h (ideal_mul_l a b p)).
  - intros [p q] h.
    destruct (@prime_factor R P _ a b h) as [x|y].
    + exact (p x).
    + exact (q y).
Qed.

End Primes.

Arguments avoids {_} _ _.
Arguments avoids_one {_} _.
Arguments avoids_mul {_} _ _ _.

(** The contraction of a prime ideal is prime. *)

(** 素理想沿环同态的原像仍为素理想。 *)

Definition ContractPrime {R S : CommRing}
    (f : RingMap R S) (P : PrimePoset S)
  : PrimePoset R.
Proof.
  refine (PrimeIdealOfIdeal R (PreimageIdeal f P) _).
  constructor.
  - intro h. apply (avoids_one P).
    exact (fst (ideal_proper S P _ _ (map_unit (f := f))) h).
  - intros a b. change (P (f (a ⋅ b)) → P (f a) ∨ P (f b)).
    intro h. apply (@prime_factor S P _).
    exact (fst (ideal_proper S P _ _ (map_bop (f := f) a b)) h).
Defined.

(** Contraction preserves inclusion and hence mutual inclusion. *)

(** 收缩保持包含关系，从而保持互相包含。 *)

Lemma ContractPrime_monotone {R S : CommRing} (f : RingMap R S)
  : is_monotone (PrimePoset S) (PrimePoset R) (ContractPrime f).
Proof. exact (λ _ _ h a, h (f a)). Qed.

#[global]
Instance ContractPrime_proper {R S : CommRing} (f : RingMap R S)
  : Proper ([≈S] ==> [≈S]) (ContractPrime f).
Proof.
  intros P Q e.
  exact (ContractPrime_monotone f P Q (fst e),
    ContractPrime_monotone f Q P (snd e)).
Qed.
