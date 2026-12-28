From Cats Require Export
  Algebra.Group.Subgroup
  Algebra.Group.Category.

#[local]
Open Scope algebra_scope.

(** * Left Cosets

    Keep the representatives of the original group. The new
    equality says that two representatives determine the same
    left coset. Normality is only needed for multiplication. *)

(** * 左陪集

    保留原群中的代表元。新的相等关系表示两个代表元确定同一
    左陪集。直到定义陪集的乘法才需要正规性。 *)

Section LeftCosets.
Universes u e l v p.
Context {G : Group@{u e l}} (H : Subgroup G).

Definition same_coset (x y : G)
  := H (x⁻¹ ⋅ y).

#[global]
Instance same_coset_equivalence
  : @Equivalence@{v p} G same_coset.
Proof.
  split; unfold same_coset.
  - intro x. rewrite inv_l. apply subgroup_unit.
  - intros x y h.
    pose proof (subgroup_inv _ h) as k.
    rewrite inv_bop, inv_inv in k. exact k.
  - intros x y z h k.
    pose proof (subgroup_bop _ _ h k) as t.
    rewrite assoc, <- (assoc y), inv_r, unit_l in t. exact t.
Qed.

(** A subgroup containing [H] is a union of left cosets of [H]. *)

(** 包含 [H] 的子群是 [H] 的若干左陪集之并。 *)

Lemma subgroup_coset (K : Subgroup G) (h : ∀ x, H x → K x)
  : Proper (same_coset ==> iffT) K.
Proof.
  assert (t : ∀ x y, same_coset x y → K x → K y).
  { intros x y e p. unfold same_coset in e.
    pose proof (subgroup_bop _ _ p (h _ e)) as q.
    rewrite <- assoc, inv_r, unit_l in q. exact q. }
  intros x y e. exact (t x y e, t y x (symmetry e)).
Qed.

(** Allow the representatives to live in a larger ambient set.
    In the first isomorphism theorem this bound also accommodates
    image elements with their preimage witnesses. *)

(** 允许将代表元放在更大的载体宇宙中。第一同构定理使用这个
    共同上界来容纳带原像见证的像中元素。 *)

Definition CosetS
  : SetC@{v p}
  := MakeSetC@{v p} G
    {|set_equiv := same_coset
    ; set_equivalence := same_coset_equivalence
    |}.

Lemma coset_of_equiv (x y : G) (E : x ≈S y)
  : same_coset x y.
Proof.
  unfold same_coset. rewrite E, inv_l. apply subgroup_unit.
Qed.

(** Left translation preserves left cosets for any subgroup. *)

(** 对任意子群，左平移都保持左陪集相等。 *)

Lemma coset_mul_l (a x y : G) (E : same_coset x y)
  : same_coset (a ⋅ x) (a ⋅ y).
Proof.
  unfold same_coset.
  rewrite (inv_bop a x), assoc, <- (assoc a⁻¹), inv_l, unit_l.
  exact E.
Qed.

End LeftCosets.

(** * The Quotient Group

    Right translation conjugates the difference of representatives.
    Normality therefore makes multiplication well defined in both
    arguments. The inverse laws descend from the original group. *)

(** * 商群

    右平移对代表元之间的差施以共轭。正规性因此保证乘法对
    两个参数都良定义。逆律继承自原群。 *)

Section Quotient.
Universes u e l v p k.
Context {G : Group@{u e l}} (N : NormalSubgroup G).

Lemma coset_mul_r (a x y : G) (E : same_coset N x y)
  : same_coset N (x ⋅ a) (y ⋅ a).
Proof.
  unfold same_coset in *.
  rewrite (inv_bop x a), assoc, <- (assoc x⁻¹), <- assoc.
  apply normal_conj. exact E.
Qed.

#[program]
Definition QuotientGroup
  : Group@{v p k}
  := MakeGroup (CosetS N)
    {|bop (x y : G) := x ⋅ y
    ; bop_proper := _
    |}
    {|assoc := _|}
    {|bop_unit := (1 : G)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    {|inv (x : G) := x⁻¹
    ; isInv :=
      {|inv_l := _
      ; inv_r := _
      |}
    |}.
Next Obligation.
  intros x y E a b F. transitivity (y ⋅ a).
  - apply coset_mul_r. exact E.
  - apply coset_mul_l. exact F.
Qed.
Next Obligation. apply coset_of_equiv. apply assoc. Qed.
Next Obligation. apply coset_of_equiv. apply unit_l. Qed.
Next Obligation. apply coset_of_equiv. apply unit_r. Qed.
Next Obligation. apply coset_of_equiv. apply inv_l. Qed.
Next Obligation. apply coset_of_equiv. apply inv_r. Qed.

(** The projection leaves the representative unchanged. *)

(** 商映射保留代表元。 *)

#[program]
Definition QuotientMap
  : MonoidMap G QuotientGroup
  := MakeMonoidMap
    (MakeFunS_resp {|resp_func x := x|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. intros x y E. apply coset_of_equiv. exact E. Qed.
Next Obligation. apply coset_of_equiv. reflexivity. Qed.
Next Obligation. apply coset_of_equiv. reflexivity. Qed.

(** The normal subgroup is exactly the kernel of the projection. *)

(** 给定的正规子群恰是商映射的核。 *)

Lemma quotient_map_kernel (x : G)
  : QuotientMap x ≈S 1 ↔ N x.
Proof.
  change (N (x⁻¹ ⋅ 1) ↔ N x). rewrite unit_r. split.
  - intro h. pose proof (subgroup_inv _ h) as k.
    rewrite inv_inv in k. exact k.
  - apply subgroup_inv.
Qed.

End Quotient.

Infix "⧸"
  := (@QuotientGroup)
  (at level 40, left associativity)
  : algebra_scope.

(** ** The Universal Property

    A homomorphism out of the original group descends uniquely
    when it sends the normal subgroup to the unit. *)

(** ** 商群的泛性质

    从原群出发的同态若将正规子群送到幺元，
    则唯一地经由商群分解。 *)

Section Descent.
Universes w q k.
Context {G H : Group} (N : NormalSubgroup G)
  (f : MonoidMap G H) (kills : ∀ x, N x → f x ≈S 1).
Let Q : Group@{w q k} := G ⧸ N.

#[program]
Definition QuotientLift
  : MonoidMap Q H
  := MakeMonoidMap
    (MakeFunS_resp {|resp_func x := f x|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation.
  intros x y E. apply (kernel_equiv f x y).
  apply kills. exact E.
Qed.
Next Obligation. exact (map_bop (f := f) x y). Qed.
Next Obligation. exact (map_unit (f := f)). Qed.

Lemma quotient_lift_comm
  : QuotientLift ∘r QuotientMap N ≈f f.
Proof. intro x. reflexivity. Qed.

Lemma quotient_lift_unique (g : MonoidMap Q H)
    (E : g ∘r QuotientMap N ≈f f)
  : g ≈f QuotientLift.
Proof. intro x. exact (E x). Qed.

End Descent.

(** * The First Isomorphism Theorem

    The map to the image descends through the kernel. In the
    other direction, take the coset of the preimage stored by
    an image element. Any two such choices give the same coset
    by [kernel_equiv]. No choice of representatives is required. *)

(** * 群的第一同构定理

    到像的映射经由核的商群分解。反向映射取像中元素所携带的
    原像的陪集。由 [kernel_equiv]，同一元素的任意两个原像
    确定相同的陪集，无需另选代表元。 *)

Section FirstIso.
Universes w p k.
Context {G H : Group} (f : MonoidMap G H).
Let Q : Group@{w p k} := G ⧸ ker[f].
Let I : Group@{w p k} := im[f].

Definition QuotientToImage
  : MonoidMap Q I
  := QuotientLift ker[f] (ToImage f) (λ _ h, h).

(** The inverse reads the stored preimage. Its value in the
    quotient is independent of the witness. *)

(** 逆映射读取所存的原像。它在商群中的值与见证选择无关。 *)

#[program]
Definition ImageToQuotient
  : MonoidMap I Q
  := MakeMonoidMap
    (MakeFunS_resp {|resp_func y := y.2.1|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation.
  intros y z E. apply (kernel_equiv f y.2.1 z.2.1).
  transitivity y.1. exact y.2.2.
  transitivity z.1. exact E. symmetry. exact z.2.2.
Qed.
Next Obligation.
  apply (coset_of_equiv ker[f]). reflexivity.
Qed.
Next Obligation.
  apply (coset_of_equiv ker[f]). reflexivity.
Qed.

(** The quotient by the kernel is isomorphic to the image in
    [GroupCat]. *)

(** 原群对核的商群与像在 [GroupCat] 中同构。 *)

#[program]
Definition GroupFirstIso
  : G ⧸ ker[f] ≅[GroupCat] im[f]
  := (QuotientToImage; (ImageToQuotient; (_, _))).
Next Obligation.
  intro x. apply (coset_of_equiv ker[f]). reflexivity.
Qed.
Next Obligation. intro y. exact y.2.2. Qed.

(** Composing the quotient map, the isomorphism and the subgroup
    inclusion recovers the given homomorphism pointwise. *)

(** 商映射、同构和子群包含映射依次复合，逐点恢复原同态。 *)

Lemma GroupFirstIso_factorization
  : SubgroupInclusion (ImageSubgroup f)
    ∘r (GroupFirstIso.1 ∘r QuotientMap ker[f]) ≈f f.
Proof. intro x. reflexivity. Qed.

End FirstIso.
