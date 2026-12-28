From Cats.Algebra.Ring Require Export Category Prime.
From Cats.Topology Require Export Basis.
From Cats.Order Require Import Divisibility Semilattice.

#[local]
Open Scope algebra_scope.

#[local]
Open Scope ring_scope.

#[local]
Open Scope order_scope.

(** * The Zariski Spectrum

    Points are prime ideals ordered by inclusion. The basic
    open indexed by [a] consists of the primes avoiding [a].
    The unit covers every point and multiplication computes
    binary intersections. *)

(** * Zariski 素谱

    点是按包含关系排序的素理想。由 [a] 定义的基本开集由
    不包含 [a] 的素理想组成。幺元给出全空间，乘法给出二元交。 *)

Section Zariski.
Context (R : CommRing).

Definition avoids_transport (a : R) (P Q : PrimePoset R)
    (e : P ≈S Q)
  : avoids a P → avoids a Q
  := λ p q, p (snd e a q).

Definition avoids_cover (P : PrimePoset R)
  : ∃ a, avoids a P.
Proof. exists (1 : R). exact (avoids_one P). Defined.

Definition avoids_inter (a b : R) (P : PrimePoset R)
    (p : avoids a P) (q : avoids b P)
  : ∃ c, avoids c P ∧ entails (PrimePoset R) (avoids c)
      (λ Q, avoids a Q ∧ avoids b Q).
Proof.
  exists (a ⋅ b). split.
  - exact (snd (avoids_mul a b P) (p, q)).
  - exact (λ Q, fst (avoids_mul a b Q)).
Defined.

Definition Spectrum
  : TopSpace
  := BasisSpace (X := PrimePoset R) avoids
    avoids_transport avoids_cover avoids_inter.

Definition Spectrum_HasBasis
  : HasBasis Spectrum
  := BasisSpace_HasBasis avoids avoids_transport
    avoids_cover avoids_inter.

Definition Distinguished (a : R)
  : OpenFrame Spectrum
  := @basic Spectrum Spectrum_HasBasis a.

(** Multiplication on the ring side computes meet in the
    frame of opens. Divisibility therefore reverses inclusion. *)

(** 环中的乘法给出开集框架中的交。因此整除关系反转为包含关系。 *)

#[global]
Instance Distinguished_proper
  : Proper ([≈S] ==> [≈S]) Distinguished.
Proof.
  intros a b e. split; intros P h p.
  - exact (h (snd (ideal_proper _ P _ _ e) p)).
  - exact (h (fst (ideal_proper _ P _ _ e) p)).
Qed.

Lemma Distinguished_mul (a b : R)
  : Distinguished (a ⋅ b) ≈S Distinguished a ⊓ Distinguished b.
Proof.
  split; intro P.
  - exact (fst (avoids_mul a b P)).
  - exact (snd (avoids_mul a b P)).
Qed.

Lemma Distinguished_one
  : Distinguished 1 ≈S ⊤.
Proof. split; [exact (λ _ _, tt) | exact (λ P _, avoids_one P)]. Qed.

(** The assignment to basic opens is a monoid map from
    multiplication to intersection. *)

(** 把元素送到基本开集，得到从乘法到交运算的幺半群同态。 *)

Definition DistinguishedMap
  : MonoidMap R (MeetMonoid (OpenFrame Spectrum))
  := @MonoidMapOfMeet R (OpenFrame Spectrum) _
    (MakeFunS_resp
      {|resp_func := Distinguished
      ; resp_proper := Distinguished_proper
      |})
    Distinguished_mul Distinguished_one.

Lemma Distinguished_divides (a b : R) (h : a ∣ b)
  : Distinguished b ≤ Distinguished a.
Proof.
  destruct h as [c e]. rewrite <- e, Distinguished_mul.
  intros P k. exact (fst k).
Qed.

#[local]
Existing Instance HasBottomOfAJoin.

Lemma Distinguished_zero
  : Distinguished 0 ≈S ⊥.
Proof.
  apply leq_antisym; [|apply bottom_leq].
  intros P h. destruct (h (@subgroup_unit _ P _)).
Qed.

(** Specialization compares nonmembership tests. With our
    convention [P ≤ Q], every open containing [P] contains [Q].
    Inclusion of prime ideals therefore acts in reverse. *)

(** 特化关系比较非隶属测试。按本库的约定，[P ≤ Q] 表示
    含 [P] 的开集都含 [Q]。因此理想的包含关系方向相反。 *)

Lemma Spectrum_specialization (P Q : Spectrum)
  : specializes P Q ↔ (∀ a, avoids a P → avoids a Q).
Proof.
  exact (@basis_specialization Spectrum Spectrum_HasBasis P Q).
Qed.

Lemma Spectrum_inclusion (P Q : Spectrum)
    (h : (Q : PrimePoset R) ≤ P)
  : specializes P Q.
Proof.
  apply (snd (Spectrum_specialization P Q)).
  exact (λ a p q, p (h a q)).
Qed.

(** The converse recovers membership up to double negation.
    Only the larger ideal needs stable membership to remove it. *)

(** 反向推理得到双重否定下的隶属关系。只需较大理想的
    隶属关系稳定，即可消去这个双重否定。 *)

Definition stable_prime (P : Spectrum)
  := ∀ a, (¬ ¬ P a) → P a.

Lemma Spectrum_reverse_inclusion (P Q : Spectrum)
    (k : stable_prime P)
  : specializes P Q ↔ ((Q : PrimePoset R) ≤ P).
Proof.
  split; [|apply Spectrum_inclusion].
  intros h a q. apply k. intro p.
  exact (fst (Spectrum_specialization P Q) h a p q).
Qed.

Lemma Spectrum_t0 (k : ∀ P, stable_prime P)
  : is_t0 Spectrum.
Proof.
  intros P Q h. split.
  - apply (fst (Spectrum_reverse_inclusion Q P (k Q))).
    exact (λ U u, snd (h U u)).
  - apply (fst (Spectrum_reverse_inclusion P Q (k P))).
    exact (λ U u, fst (h U u)).
Qed.

End Zariski.

(** ** Contravariance

    Pulling back a basic open along contraction replaces its
    defining element by its image under the ring map. *)

(** ** 反变性

    沿素理想的收缩映射拉回基本开集，只需将定义开集的元素
    换成它在环同态下的像。 *)

Definition SpectrumMap {R S : CommRing} (f : RingMap R S)
  : ContMap (Spectrum S) (Spectrum R).
Proof.
  refine (MakeContMap
    (MakeFunS_resp {|resp_func := ContractPrime f
                    ; resp_proper := ContractPrime_proper f|}) _).
  constructor. intros U h P u.
  destruct (h (ContractPrime f P) u) as [a [b k]].
  exists (f a). exact (b, λ Q, k (ContractPrime f Q)).
Defined.

Lemma SpectrumMap_preimage {R S : CommRing} (f : RingMap R S)
    (a : R)
  : OpenPreimage (SpectrumMap f) (Distinguished R a)
    ≈S Distinguished S (f a).
Proof. split; exact (λ _ h, h). Qed.

#[program]
Definition SpectrumF
  : Fct CommRingCat^op TopCat
  := MakeFct
    {|fobj := Spectrum
    ; fmap _ _ := SpectrumMap
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g e P. split; intro a.
  - exact (fst (ideal_proper _ P _ _ (e a))).
  - exact (snd (ideal_proper _ P _ _ (e a))).
Qed.
Next Obligation. intro P. split; exact (λ _ h, h). Qed.
Next Obligation. intro P. split; exact (λ _ h, h). Qed.
