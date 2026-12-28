From Cats.Algebra.Ring Require Export Localization.
From Cats.Topology Require Export Vanishing.

(** * Spectra of Localizations

    The inverse image of a basic open under extension of
    primes is the basic open of its numerator, restricted
    to the primes avoiding every denominator. *)

(** * 局部化的素谱

    沿素理想扩张映射拉回基本开集，得到由分子定义的基本开集
    在避开所有分母的素理想子空间上的限制。 *)

Section LocalizationSpectrum.
Universes v e m o.
Constraint v <= m, m < o.
Context {R : CommRing} {M : Monoid} (d : MonoidMap M R).
Let L := Localization d.
Let Y : TopSpace@{v e m o} := Spectrum L.
Context (U : Spectrum R → Type) (eU : ∀ P, avoids_all d P ↔ U P).
Let X : TopSpace@{v e m o} := Subspace (X := Spectrum R) U.

Definition Localization_subspace_iso
  : Y ≅[TopCat] X.
Proof.
  exists (subspace_lift U (SpectrumMap (R := R) (S := L)
    (LocalizationMap d))
      (λ Q, fst (eU _) (LocalizationMap_avoids d Q))),
    (SpectrumOfTests (S := L) U fst
      (λ P, LocalizePrime d (P.1; snd (eU P.1) P.2))
      (λ _ _, reflexivity _)).
  split.
  - exact (LocalizePrime_restrict d).
  - intro P. split; exact (λ _ p, p).
Defined.

End LocalizationSpectrum.

Definition Localization_spectrum_iso {R : CommRing} {M : Monoid}
    (d : MonoidMap M R)
  : Spectrum (Localization d)
    ≅[TopCat] Subspace (X := Spectrum R) (avoids_all d)
  := Localization_subspace_iso d (avoids_all d)
    (λ _, reflexivity _).

Definition LocalizeAt_spectrum_iso {R : CommRing} (a : R)
  : Spectrum (LocalizeAt a)
    ≅[TopCat] Subspace (X := Spectrum R) (Distinguished R a)
  := Localization_subspace_iso (PowersMap a)
    (Distinguished R a) (avoids_powers a).

(** ** A Basic Open inside a Vanishing Locus

    First quotient by the ideal and then invert the image of
    the chosen element. The composite contraction identifies
    the resulting spectrum with the intersection in [Spec R]. *)

(** ** 零点集中的基本开集

    先对理想取商，再使指定元素的像可逆。复合收缩把所得素谱
    与原素谱中零点集和基本开集的交等同起来。 *)

Section LocallyClosed.
Universes v e m o.
Constraint v <= m, m < o.
Context {R : CommRing} (I : Ideal R) (a : R).
Let Q := QuotientCommRing I.
Let b : Q := QuotientRingMap I a.
Let d := PowersMap b.
Let L := LocalizeAt b.
Let Y : TopSpace@{v e m o} := Spectrum L.

Definition VanishingOpen
  : TopSpace@{v e m o}
  := Subspace (X := Spectrum R)
    (λ P, vanishing I P ∧ avoids a P).

Definition LocalizedQuotient_spectrum_iso
  : Y ≅[TopCat] VanishingOpen.
Proof.
  pose (p := SpectrumMap (R := R) (S := Q) (QuotientRingMap I)).
  pose (j := SpectrumMap (R := Q) (S := L) (LocalizationMap d)).
  assert (lands : ∀ P : Y, vanishing I (p (j P))
    ∧ avoids a (p (j P))).
  { intro P. split.
    - exact (PreimageIdeal_contains I (j P)).
    - exact (fst (avoids_powers b (j P))
        (LocalizationMap_avoids d P)). }
  pose (q := λ P : VanishingOpen,
    DescendPrime I (P.1; fst P.2)).
  exists (subspace_lift _ (@comp TopCat _ _ _ p j) lands),
    (SpectrumOfTests (R := R) (S := L) _ fst
      (λ P : VanishingOpen, LocalizePrime d
        (q P; snd (avoids_powers b (q P)) (snd P.2)))
      (λ _ _, reflexivity _)).
  split.
  - exact (LocalizePrime_restrict d).
  - intro P. split; exact (λ _ h, h).
Defined.

(** A power of [a] in [I] rules out every point of the
    intersection. No prime existence principle is needed. *)

(** 若 [a] 的某个幂属于 [I]，交中便没有点。
    这里无须素理想存在性原理。 *)

Lemma VanishingOpen_empty (h : Radical (R := R) I a)
  : ¬ VanishingOpen.
Proof.
  intro P. apply (snd P.2).
  exact (snd (Radical_vanishing I P.1) (fst P.2) a h).
Qed.

End LocallyClosed.
