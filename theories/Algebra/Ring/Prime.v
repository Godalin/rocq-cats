From Cats.Algebra.Ring Require Export Ideal.
From Cats.Order Require Export Predicate.
From Cats.Set.Closure Require Import Core.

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
  : Poset
  := PredicateFamilyPoset (λ P : PrimeIdeal R, P : R → Type).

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

(** * Prime Ideals above an Ideal

    Restrict the inclusion order to primes containing [I].
    Equality ignores the witness of containment. *)

(** * 包含指定理想的素理想

    把包含序限制到含有 [I] 的素理想上。
    相等关系忽略包含关系的见证。 *)

Section Above.
Context {R : CommRing} (I : Ideal R).

Definition vanishing (P : PrimePoset R)
  := ∀ a, I a → P a.

Definition PrimesAbove
  : Poset
  := SubsetPoset (PrimePoset R) vanishing.

End Above.

(** ** The Hull and Kernel Correspondence

    An ideal determines the primes containing it. A family of
    primes determines their intersection. Use the opposite
    order on families to obtain a Galois connection.

    Membership in the intersection quantifies over all points.
    Its witness universe can be larger than that of the primes
    being intersected. No resizing is assumed. *)

(** ** 零点集与消失理想的对应

    理想确定包含它的素理想族，素理想族确定其交。
    对点集的包含序取对偶，得到伽罗瓦连接。

    交的隶属条件量化所有点，因此它的见证宇宙可以高于被交的
    素理想的隶属宇宙。这里不假设宇宙缩放。 *)

Section HullKernel.
Context (R : CommRing).
Let A := RingIdealPoset R.
Let X := PrimePoset R.
Let B := PredicatePoset X.

Definition VanishingIdeal (U : B)
  : A.
Proof.
  refine (MakeIdeal R (λ a, ∀ P : X, U P → P a) _ _).
  - constructor.
    + intros x y e. split; intros h P p.
      * exact (fst (ideal_proper _ P x y e) (h P p)).
      * exact (snd (ideal_proper _ P x y e) (h P p)).
    + exact (λ P _, @subgroup_unit _ P _).
    + intros x y h k P p. exact (subgroup_bop x y (h P p) (k P p)).
    + intros x h P p. exact (subgroup_inv x (h P p)).
  - constructor.
    + intros a x h P p. exact (ideal_mul_l a x (h P p)).
    + intros a x h P p. exact (ideal_mul_r a x (h P p)).
Defined.

Definition vanishing_galois
  : @is_galois A (DualPoset B) (λ I, vanishing (R := R) I)
      VanishingIdeal.
Proof.
  intros I U. split.
  - exact (λ h a i P p, h P p a i).
  - exact (λ h P p a i, h a i P p).
Defined.

(** The ideal closure intersects the primes above an ideal.
    The point closure keeps the common vanishing conditions. *)

(** 理想的闭包取所有包含它的素理想之交。
    点集的闭包保留所有共同的消失条件。 *)

Definition PrimeClos
  : Clos (@leq A _)
  := GaloisClos vanishing_galois.

Definition VanishingClos
  : Clos (@leq B _)
  := GaloisClos (dual_galois vanishing_galois).

Lemma PrimeClos_iff (I : A) (a : R)
  : PrimeClos I a ↔ (∀ P : X, vanishing I P → P a).
Proof. reflexivity. Qed.

Lemma VanishingClos_iff (U : B) (P : X)
  : VanishingClos U P ↔ vanishing (VanishingIdeal U) P.
Proof. reflexivity. Qed.

Lemma vanishing_closed (I : A)
  : is_closed VanishingClos (vanishing I).
Proof. exact (galois_closed_l vanishing_galois I). Qed.

Lemma VanishingIdeal_closed (U : B)
  : is_closed PrimeClos (VanishingIdeal U).
Proof. exact (galois_closed_r vanishing_galois U). Qed.

(** Closed ideals and vanishing loci correspond in reverse
    inclusion order. *)

(** 闭理想与零点集按相反的包含序一一对应。 *)

Definition vanishing_fixed_iso
  : ClosedPoset (P := A) PrimeClos
      ≅[PosetCat] DualPoset (ClosedPoset (P := B) VanishingClos)
  := galois_fixed_iso (P := A) (Q := DualPoset B) vanishing_galois.

Lemma PrimeClos_square (I : A) (a : R)
    (h : PrimeClos I (a ⋅ a))
  : PrimeClos I a.
Proof.
  intros P p. destruct (@prime_factor R P _ a a (h P p));
    assumption.
Qed.

Lemma PrimeClos_vanishing (I : A)
  : (vanishing (PrimeClos I) : B) ≈S vanishing I.
Proof.
  split.
  - exact (vanishing_closed I).
  - exact (closure_inflate VanishingClos (vanishing I)).
Qed.

Lemma VanishingClos_ideal (U : B)
  : VanishingIdeal (VanishingClos U) ≈S VanishingIdeal U.
Proof.
  split.
  - exact (VanishingIdeal_closed U).
  - exact (closure_inflate PrimeClos (VanishingIdeal U)).
Qed.

End HullKernel.
