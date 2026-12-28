From Cats.Algebra.Ring Require Export Quotient Radical.
From Cats.Topology Require Export Spectrum Lift.
From Cats.Set.Closure Require Import Core.

(** * Maps out of a Subspace of a Spectrum

    A map on points is continuous if each membership test in
    the target reduces to one membership test in the source.
    For quotients use representatives, for fractions numerators. *)

(** * 从素谱的子空间出发的映射

    若目标的每个隶属条件都能化为源中的一个隶属条件，
    则点之间的映射连续。商环取代表元，局部化取分子。 *)

Section Descent.
Universes v e m o.
Constraint v <= m, m < o.
Context {R S : CommRing} (U : Spectrum R → Type).
Let X : TopSpace@{v e m o} := Subspace (X := Spectrum R) U.
Let Y : TopSpace@{v e m o} := Spectrum S.
Context (n : S → R) (g : X → Y)
  (h : ∀ P a, g P a ↔ P.1 (n a)).

Definition SpectrumOfTests
  : ContMap X Y.
Proof.
  unshelve refine (MakeContMap
    (MakeFunS_resp {|resp_func := g; resp_proper := _|}) _).
  - intros P Q E. split; intros a p.
    + exact (snd (h Q a) (fst E _ (fst (h P a) p))).
    + exact (snd (h P a) (snd E _ (fst (h Q a) p))).
  - apply (@continuous_of_basis _ _ (Spectrum_HasBasis S)).
    intro a.
    refine (open_ext _ (open_preimage
      (f := subspace_inclusion (X := Spectrum R) U)
      (@openness _ (Distinguished R (n a)) _))).
    intro P. split.
    + exact (λ q p, q (fst (h P a) p)).
    + exact (λ q p, q (snd (h P a) p)).
Defined.

End Descent.

(** * The Spectrum of a Quotient

    The order correspondence and the homeomorphism use the
    same points and membership witnesses. A basic open on the
    quotient pulls back from any representative of its index.
    We take opens large enough to index the covering union. *)

(** * 商环的素谱

    序同构与同胚使用相同的点和隶属见证。
    商环上的基本开集由其指标的任意代表元所定义的开集拉回。
    选取足够大的开集隶属宇宙以容纳覆盖的指标。 *)

Section QuotientSpectrum.
Universes v e m o.
Constraint v <= m, m < o.
Context {R : CommRing} (I : Ideal R).
Let Q := QuotientCommRing I.
Let Y : TopSpace@{v e m o} := Spectrum Q.

Definition VanishingSpace
  : TopSpace@{v e m o}
  := Subspace (X := Spectrum R) (vanishing I).

Definition SpectrumLift
  : ContMap Y VanishingSpace
  := subspace_lift (vanishing I)
    (SpectrumMap (R := R) (S := Q) (QuotientRingMap I))
    (PreimageIdeal_contains I).

Definition SpectrumDescent
  : ContMap VanishingSpace Y
  := SpectrumOfTests (S := Q) (vanishing I) (λ x, x)
    (DescendPrime I) (λ _ _, reflexivity _).

Lemma SpectrumLift_inclusion (P : Y)
  : subspace_inclusion (X := Spectrum R) (vanishing I)
      (SpectrumLift P)
    ≈S SpectrumMap (R := R) (S := Q) (QuotientRingMap I) P.
Proof. reflexivity. Qed.

Definition QuotientCommRing_spectrum_iso
  : Y ≅[TopCat] VanishingSpace.
Proof.
  exists SpectrumLift, SpectrumDescent.
  split; intro P; split; exact (λ _ p, p).
Defined.

End QuotientSpectrum.

(** ** Closedness of the Vanishing Locus

    A point outside the locus can be exhibited by an element
    of the ideal which it avoids. This positive condition is
    open. Its negation gives membership in the locus whenever
    membership in the prime is stable. *)

(** ** 零点集的闭性

    给出一个属于理想却不属于该点的元素，就能见证该点在零点集
    之外。这个正条件是开条件。若该素理想的隶属关系稳定，
    则否定此条件就能推出该点属于零点集。 *)

Section Vanishing.
Context {R : CommRing} (I : Ideal R).
Let X := Spectrum R.

Definition outside (P : X)
  := ∃ a : R, I a ∧ avoids a P.

Lemma outside_open
  : is_open X outside.
Proof.
  intros P [a [h p]]. exists a.
  exact (p, λ Q q, (a; (h, q))).
Qed.

Lemma vanishing_not_outside (P : X)
  : vanishing I P → ¬ outside P.
Proof. intros h [a [i k]]. exact (k (h a i)). Qed.

Lemma vanishing_iff (P : X) (s : stable_prime R P)
  : vanishing I P ↔ ¬ outside P.
Proof.
  split; [apply vanishing_not_outside|].
  intros h a p. apply s. intro k. apply h.
  exists a. exact (p, k).
Qed.

Lemma vanishing_top_closed (s : ∀ P : X, stable_prime R P)
  : is_closed (@TopClos X (Spectrum_HasBasis R)) (vanishing I).
Proof.
  intros P h. apply (snd (vanishing_iff P (s P))). intro k.
  destruct (fst (@TopClos_iff X (Spectrum_HasBasis R)
    (vanishing I) P) h
    (MakeOpenSet X outside {|openness := outside_open|}) k)
    as [Q [a b]].
  exact (vanishing_not_outside Q b a).
Qed.

End Vanishing.

(** ** Comparing the Two Closures

    Positive topological closure meets every basic neighborhood.
    Under stable prime membership it satisfies all common
    equations. For the converse one needs a witness when an
    equation fails on the family. *)

(** ** 比较两种闭包

    正拓扑闭包要求每个基本邻域都与原点集相交。
    素理想的隶属关系稳定时，其中的点满足所有共同的方程。
    反向推导需要在方程不恒成立时给出反例见证。 *)

Section Comparison.
Context (R : CommRing).
Let X := Spectrum R.
Let B := PredicatePoset X.
Let T := @TopClos X (Spectrum_HasBasis R).

Lemma top_to_vanishing (U : B) (P : X)
    (s : stable_prime R P)
  : T U P → VanishingClos R U P.
Proof.
  intros h a k. apply s. intro p.
  destruct (h a p) as [Q [q u]]. exact (q (k Q u)).
Qed.

Lemma vanishing_to_top (U : B)
    (w : ∀ a, (¬ VanishingIdeal R U a) →
      ∃ Q : X, U Q ∧ avoids a Q)
    (P : X)
  : VanishingClos R U P → T U P.
Proof.
  intros h a p.
  destruct (w a (λ k, p (h a k))) as [Q [u q]].
  exists Q. exact (q, u).
Qed.

Lemma VanishingClos_top (U : B)
    (s : ∀ P : X, stable_prime R P)
    (w : ∀ a, (¬ VanishingIdeal R U a) →
      ∃ Q : X, U Q ∧ avoids a Q)
  : (VanishingClos R U : B) ≈S T U.
Proof.
  split.
  - exact (vanishing_to_top U w).
  - exact (λ P, top_to_vanishing U P (s P)).
Qed.

End Comparison.

(** ** Principal Loci

    To contain a principal ideal is to contain its generator.
    The positive open outside it is precisely the corresponding
    basic open. *)

(** ** 主理想的零点集

    包含主理想等价于包含其生成元。其外部的正开集恰为
    对应的基本开集。 *)

Section PrincipalLoci.
Context {R : CommRing} (a : R) (P : Spectrum R).

Lemma PrincipalRingIdeal_vanishing
  : vanishing (PrincipalRingIdeal a) P ↔ P a.
Proof. exact (PrincipalRingIdeal_leq a P). Qed.

Lemma PrincipalRingIdeal_outside
  : outside (PrincipalRingIdeal a) P ↔ Distinguished R a P.
Proof.
  split.
  - intros [x [p q]] h. exact (q
      (snd PrincipalRingIdeal_vanishing h x p)).
  - intro q. exists a. split; [|exact q].
    exists 1%ring. apply unit_r.
Qed.

End PrincipalLoci.

(** ** Changing a Defining Ideal

    Quotients with the same vanishing locus have homeomorphic
    spectra. In particular, taking the radical leaves the
    spectrum unchanged. *)

(** ** 更换定义理想

    零点集相同的两个理想给出素谱同胚的商环。
    特别地，把理想换成它的根不改变商环的素谱。 *)

Definition QuotientSpectrum_iso {R : CommRing} (I J : Ideal R)
    (e : ∀ P : Spectrum R, vanishing I P ↔ vanishing J P)
  : Spectrum (QuotientCommRing I)
    ≅[TopCat] Spectrum (QuotientCommRing J)
  := iso_trans (QuotientCommRing_spectrum_iso I)
    (iso_trans (Subspace_iso (X := Spectrum R) e)
      (iso_symm (QuotientCommRing_spectrum_iso J))).

Definition Radical_spectrum_iso {R : CommRing} (I : Ideal R)
  : Spectrum (QuotientCommRing (Radical (R := R) I))
    ≅[TopCat] Spectrum (QuotientCommRing I)
  := QuotientSpectrum_iso _ I (Radical_vanishing I).
