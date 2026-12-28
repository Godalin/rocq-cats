From Cats Require Export
  Algebra.Ring.Subring
  Algebra.Ring.Prime
  Algebra.Ring.Category
  Algebra.Group.Quotient.

#[local]
Open Scope ring_scope.

(** * Quotients by Two-Sided Ideals

    The additive quotient already supplies the cosets and their
    addition. Stability under left and right multiplication makes
    the product independent of both representatives. *)

(** * 环对双边理想的商

    加法商群已经给出陪集及其加法。理想对左乘与右乘封闭，
    保证乘积与两个代表元的选取无关。 *)

Section QuotientByIdeal.
Universes w p k.
Context {R : Ring} (I : Ideal R).
Let N := AbNormalSubgroup I.
Let Q : Group@{w p k} := QuotientGroup N.

Lemma ideal_coset_mul_l (a x y : R) (E : same_coset I x y)
  : same_coset I (a ⋅ x) (a ⋅ y).
Proof.
  change (I (- (a ⋅ x) + a ⋅ y)).
  rewrite <- mul_neg, <- mul_add_l.
  apply ideal_mul_l. exact E.
Qed.

Lemma ideal_coset_mul_r (a x y : R) (E : same_coset I x y)
  : same_coset I (x ⋅ a) (y ⋅ a).
Proof.
  change (I (- (x ⋅ a) + y ⋅ a)).
  rewrite <- neg_mul, <- mul_add_r.
  apply ideal_mul_r. exact E.
Qed.

#[program]
Definition QuotientRing
  : Ring@{w p k}
  := MakeRing Q
    {|bop (x y : R) := x ⋅ y
    ; bop_proper := _
    |}
    {|assoc := _|}
    {|bop_unit := (1 : R)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    (Group_hasMagma Q) (Group_isSemigroup Q)
    (Group_hasUnit Q) (Group_hasInv Q)
    {|comm := _|}
    {|mul_add_l := _
    ; mul_add_r := _
    |}.
Next Obligation.
  intros x y E a b F. transitivity (y ⋅ a).
  - apply ideal_coset_mul_r. exact E.
  - apply ideal_coset_mul_l. exact F.
Qed.
Next Obligation. apply (coset_of_equiv I). apply assoc. Qed.
Next Obligation. apply (coset_of_equiv I). apply unit_l. Qed.
Next Obligation. apply (coset_of_equiv I). apply unit_r. Qed.
Next Obligation. apply (coset_of_equiv I). apply comm. Qed.
Next Obligation. apply (coset_of_equiv I). apply mul_add_l. Qed.
Next Obligation. apply (coset_of_equiv I). apply mul_add_r. Qed.

(** The underlying additive homomorphism is the group projection. *)

(** 底层加法同态就是加法群的商映射。 *)

#[program]
Definition QuotientRingMap
  : RingMap R QuotientRing
  := let q := QuotientMap N in
     MakeRingMap q {|map_bop := _|} {|map_unit := _|}
       {|map_bop := map_bop (f := q)|}.
Next Obligation. apply (coset_of_equiv I). reflexivity. Qed.
Next Obligation. apply (coset_of_equiv I). reflexivity. Qed.

(** The kernel of the projection recovers the ideal. *)

(** 商映射的核恰为原理想。 *)

Lemma QuotientRingMap_kernel (x : R)
  : ker[QuotientRingMap] x ↔ I x.
Proof. exact (quotient_map_kernel N x). Qed.

End QuotientByIdeal.

Infix "⧸"
  := (@QuotientRing)
  (at level 40, left associativity)
  : ring_scope.

(** ** Ideals above the Kernel

    A larger ideal descends without changing its membership
    witnesses. Only respect for equality needs a new proof. *)

(** ** 包含核的理想

    较大的理想下降到商环时，隶属见证保持不变。
    只有保相等性需要重新证明。 *)

Section QuotientIdeals.
Context {R : Ring} (I : Ideal R).

Definition QuotientIdeal (J : Ideal R) (h : ∀ x, I x → J x)
  : Ideal (R ⧸ I).
Proof.
  refine (MakeIdeal (R ⧸ I) J _ _).
  - constructor.
    + exact (subgroup_coset I J h).
    + exact (@subgroup_unit _ J _).
    + exact (@subgroup_bop _ J _).
    + exact (@subgroup_inv _ J _).
  - constructor.
    + exact (@ideal_mul_l _ J _).
    + exact (@ideal_mul_r _ J _).
Defined.

Lemma PreimageIdeal_contains (J : Ideal (R ⧸ I)) (x : R)
    (h : I x)
  : PreimageIdeal (QuotientRingMap I) J x.
Proof.
  pose proof (snd (QuotientRingMap_kernel I x) h) as e.
  exact (snd (ideal_proper _ J _ _ e) (@subgroup_unit _ J _)).
Qed.

End QuotientIdeals.

(** A quotient of a commutative ring inherits commutativity. *)

(** 交换环的商环继承交换律。 *)

Definition QuotientCommRing {R : CommRing} (I : Ideal R)
  : CommRing.
Proof.
  refine (CommRingOfRing (R ⧸ I) _).
  constructor. intros x y. apply (coset_of_equiv I).
  exact (@comm _ _ (CommRing_isMulComm R) x y).
Defined.

(** ** Prime Correspondence for a Quotient *)

(** ** 商环的素理想对应 *)

(** Pullback along the quotient map lands above the kernel.
    In reverse, primality descends on the same representatives. *)

(** 沿商映射拉回得到包含核的素理想。反向下降时，
    用同一组代表元即可得到素性。 *)

Section PrimeCorrespondence.
Context {R : CommRing} (I : Ideal R).

Definition LiftPrime (P : PrimePoset (QuotientCommRing I))
  : PrimesAbove I
  := (ContractPrime (R := R) (S := QuotientCommRing I)
        (QuotientRingMap I) P; PreimageIdeal_contains I P).

Definition DescendPrime (P : PrimesAbove I)
  : PrimePoset (QuotientCommRing I).
Proof.
  refine (PrimeIdealOfIdeal _ (QuotientIdeal I P.1 P.2) _).
  constructor.
  - exact (avoids_one P.1).
  - exact (@prime_factor R P.1 _).
Defined.

Lemma LiftPrime_monotone
  : is_monotone (PrimePoset (QuotientCommRing I)) (PrimesAbove I)
      LiftPrime.
Proof. exact (λ _ _ p, p). Qed.

Lemma DescendPrime_monotone
  : is_monotone (PrimesAbove I) (PrimePoset (QuotientCommRing I))
      DescendPrime.
Proof. exact (λ _ _ p, p). Qed.

Definition QuotientCommRing_prime_iso
  : PrimePoset (QuotientCommRing I) ≅[PosetCat] PrimesAbove I.
Proof.
  exists (monotone_resp LiftPrime_monotone; LiftPrime_monotone),
    (monotone_resp DescendPrime_monotone; DescendPrime_monotone).
  split; intro P; split; exact (λ _ p, p).
Defined.

End PrimeCorrespondence.

(** ** The Universal Property

    If a homomorphism kills the ideal, its additive factor through
    the quotient preserves multiplication and the unit as well. *)

(** ** 商环的泛性质

    若同态将理想映到零，它在加法商群上诱导的同态
    也保持乘法和幺元。 *)

Section Descent.
Universes w p k.
Context {R S : Ring} (I : Ideal R) (f : RingMap R S)
  (kills : ∀ x : R, I x → f x ≈S 0).
Let Q : Ring@{w p k} := R ⧸ I.
Let N := AbNormalSubgroup I.

#[program]
Definition QuotientRingLift
  : RingMap Q S
  := let g := QuotientLift N (ring_add_map f) kills in
     MakeRingMap g {|map_bop := _|} {|map_unit := _|}
       {|map_bop := map_bop (f := g)|}.
Next Obligation. exact (map_bop (f := f) x y). Qed.
Next Obligation. exact (map_unit (f := f)). Qed.

Lemma QuotientRingLift_comm
  : QuotientRingLift ∘r QuotientRingMap I ≈f f.
Proof. exact (quotient_lift_comm N (ring_add_map f) kills). Qed.

Lemma QuotientRingLift_unique (h : RingMap Q S)
    (E : h ∘r QuotientRingMap I ≈f f)
  : h ≈f QuotientRingLift.
Proof.
  exact (quotient_lift_unique N (ring_add_map f) kills
    (ring_add_map h) E).
Qed.

End Descent.

(** * The First Isomorphism Theorem for Rings

    The map into the image descends through the kernel. Its inverse
    and both inverse laws come from the additive group isomorphism. *)

(** * 环的第一同构定理

    到像的映射经由核的商环分解。逆映射和两条逆律
    来自加法群的第一同构定理。 *)

Section FirstIso.
Universes w p k.
Context {R S : Ring} (f : RingMap R S).
Let Q : Ring@{w p k} := R ⧸ ker[f].
Let I : Ring@{w p k} := im[f].
Let e := GroupFirstIso (ring_add_map f).

(** A coset represented by [x] maps to [f x] with witness [x]. *)

(** 以 [x] 为代表元的陪集映到 [f x]，以 [x] 为原像见证。 *)

Definition QuotientRingToImage
  : RingMap Q I
  := QuotientRingLift ker[f] (RingToImage f) (λ _ h, h).

(** The inverse takes the coset of the retained preimage. *)

(** 逆映射取所保留原像的陪集。 *)

#[program]
Definition ImageRingToQuotient
  : RingMap I Q
  := MakeRingMap e.2.1 {|map_bop := _|} {|map_unit := _|}
    {|map_bop := map_bop (f := e.2.1)|}.
Next Obligation.
  apply (coset_of_equiv ker[f]). reflexivity.
Qed.
Next Obligation.
  apply (coset_of_equiv ker[f]). reflexivity.
Qed.

(** The quotient by the kernel is isomorphic to the image. *)

(** 原环对核的商环与像环同构。 *)

Definition RingFirstIso
  : R ⧸ ker[f] ≅[RingCat] im[f]
  := (QuotientRingToImage; (ImageRingToQuotient; e.2.2)).

(** The quotient, the isomorphism and the inclusion factor [f]. *)

(** 商映射、同构与包含映射给出 [f] 的分解。 *)

Lemma RingFirstIso_factorization
  : SubringInclusion (ImageSubring f)
    ∘r (RingFirstIso.1 ∘r QuotientRingMap ker[f]) ≈f f.
Proof. intro x. reflexivity. Qed.

End FirstIso.
