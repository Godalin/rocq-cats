From Cats Require Export
  Algebra.Group.Subgroup
  Algebra.Ring.Morphism.
From Cats.Order Require Import Predicate Divisibility.
From Cats Require Import
  Algebra.Ring.Division.

#[local]
Open Scope ring_scope.

(** * Two-Sided Ideals

    Membership is a Type-valued predicate on a rng. It respects
    the specified equality and is closed under addition, negation
    and multiplication on either side by any element of the rng. *)

(** * 双边理想

    无幺环上的理想由保持指定相等的 Type 值隶属谓词给出。
    理想对加法、取负以及环中任意元素的左右乘法封闭。 *)

(** The additive subgroup already supplies zero, addition,
    negation and respect for equality. Only stability under
    multiplication on both sides is new. *)

(** 加法子群已提供零元、加法与取负的封闭性以及保相等性。
    只需再要求对左右乘法封闭。 *)

Minks.Mixin IsMulStable (R : Rng) (P : R → Type)
  :=
  { ideal_mul_l (a x : R) : P x → P (a ⋅ x)
  ; ideal_mul_r (a x : R) : P x → P (x ⋅ a)
  }.

(** Fix a rng and take its additive group as the common base
    for ideals and the zero ideal. *)

(** 固定一个无幺环，在它的加法群上定义理想与零理想。 *)

Section Ideals.
Context (R : Rng).
Let A := AbGroupOfHasAbGroup R.

Minks.Struct Ideal
  extends Subgroup A
  with  isMulStable : IsMulStable [R, member]
  exports IsIdeal [member].

(** Rewriting in a predicate on [R] uses the additive subgroup
    selected by [IsIdeal]. *)

(** 在 [R] 上的谓词中改写时，使用 [IsIdeal] 选定的加法子群。 *)

#[export]
Instance ideal_proper (P : R → Type) `{!IsIdeal P}
  : Proper ([≈S] ==> iffT) P
  := subgroup_proper (G := A).

(** The zero ideal is the trivial additive subgroup. *)

(** 零理想是加法群的平凡子群。 *)

#[program]
Definition ZeroIdeal
  : Ideal
  := IdealOfSubgroup (UnitSubgroup _)
    {|ideal_mul_l := _
    ; ideal_mul_r := _
    |}.
Next Obligation. rewrite X. apply mul_zero_r. Qed.
Next Obligation. rewrite X. apply mul_zero_l. Qed.

End Ideals.

(** Inclusion orders ideals by their membership predicates. *)

(** 按隶属谓词的包含关系对理想排序。 *)

Definition RingIdealPoset (R : Rng)
  : Poset
  := PredicateFamilyPoset (λ J : Ideal R, J : R → Type).

(** An ideal containing one contains every element. *)

(** 包含幺元的理想包含所有元素。 *)

Lemma ideal_of_one {R : Ring} (I : R → Type) `{!IsIdeal R I}
    (h : I 1) (x : R)
  : I x.
Proof.
  pose proof (ideal_mul_l x 1 h) as H.
  rewrite unit_r in H. exact H.
Qed.

(** In a division ring a single nonzero member suffices.
    This implication does not require decidable equality. *)

(** 在除环中，只要理想含有一个非零元，它就包含所有元素。
    这一推论无需相等可判定。 *)

Lemma ideal_of_nonzero {D : DivRing} (I : D → Type) `{!IsIdeal D I}
    (x : D) (hx : nonzero x) (h : I x) (y : D)
  : I y.
Proof.
  apply (ideal_of_one I). rewrite <- (mul_recip_r x hx).
  apply ideal_mul_r. exact h.
Qed.

(** ** Inverse Images and Kernels

    Pull an ideal back along a ring homomorphism. Taking the
    zero ideal in the target gives its kernel. *)

(** ** 原像与核

    沿环同态取理想的原像。取目标环的零理想就得到同态的核。 *)

Section InverseImages.
Context {R S : Ring} (f : RingMap R S).

(** An element belongs to the preimage by a witness for its image. *)

(** 元素的像属于给定理想的见证，就是该元素属于原像的见证。 *)

#[program]
Definition PreimageIdeal (I : Ideal S)
  : Ideal R
  := IdealOfSubgroup R (PreimageSubgroup (ring_add_map f) I)
    {|ideal_mul_l := _
    ; ideal_mul_r := _
    |}.
Next Obligation.
  rewrite (map_bop (f := f)). apply ideal_mul_l. assumption.
Qed.
Next Obligation.
  rewrite (map_bop (f := f)). apply ideal_mul_r. assumption.
Qed.

(** [KernelIdeal x] reduces to [f x ≈S 0]. *)

(** [KernelIdeal x] 直接归约为 [f x ≈S 0]。 *)

Definition KernelIdeal
  : Ideal R
  := PreimageIdeal (ZeroIdeal S).

(** Two elements have the same image exactly when their
    difference belongs to the kernel. *)

(** 两元素的像相等当且仅当它们的差属于核。 *)

Lemma kernel_difference (x y : R)
  : KernelIdeal (x + - y) ↔ f x ≈S f y.
Proof.
  change (f (x + - y) ≈S 0 ↔ f x ≈S f y).
  rewrite (map_add f), (map_neg f). split.
  - intro H. apply (cancel_r (- (f y))).
    rewrite H, inv_r. reflexivity.
  - intro H. rewrite H. apply inv_r.
Qed.

(** Injectivity means reflection of the specified equality.
    The kernel always contains zero, so only one inclusion
    needs to be checked. *)

(** 单射反映指定的相等。核总是包含零，故只需检查一个方向
    的包含关系。 *)

Theorem RingMap_injective_iff_trivial_kernel
  : (∀ x y : R, f x ≈S f y → x ≈S y)
    ↔ (∀ x : R, KernelIdeal x → x ≈S 0).
Proof.
  split.
  - intros H x h. apply H.
    transitivity (0 : S).
    + exact h.
    + symmetry. apply map_zero.
  - intros H x y E. apply (cancel_r (- y)).
    rewrite inv_r. apply H. apply kernel_difference. exact E.
Qed.

End InverseImages.

Notation "'ker[' f ']'"
  := (KernelIdeal f)
  (at level 0, format "ker[ f ]")
  : ring_scope.

#[local]
Open Scope algebra_scope.
#[local]
Open Scope ring_scope.
#[local]
Open Scope order_scope.

(** ** Principal Ideals and Divisibility

    Membership stores a right factor. Inclusion of principal
    ideals reverses the divisibility preorder. *)

(** ** 主理想与整除

    隶属见证保存右因子。主理想的包含序与整除预序方向相反。 *)

Section PrincipalIdeals.
Context {R : CommRing}.

Definition PrincipalRingIdeal (a : R)
  : Ideal R.
Proof.
  refine (MakeIdeal R (λ x : R, a ∣ x) _ _).
  - constructor.
    + intros x y e. split; intros [b h]; exists b.
      * transitivity x; assumption.
      * transitivity y; [exact h|symmetry; exact e].
    + exists 0. apply mul_zero_r.
    + intros x y [b h] [c k]. exists (b + c).
      rewrite mul_add_l, h, k. reflexivity.
    + intros x [b h]. exists (- b).
      rewrite (mul_neg a b), h. reflexivity.
  - constructor.
    + intros b x [c h]. exists (b ⋅ c).
      rewrite comm_l, h. reflexivity.
    + intros b x [c h]. exists (c ⋅ b).
      rewrite <- assoc, h. reflexivity.
Defined.

Lemma PrincipalRingIdeal_leq (a : R) (I : RingIdealPoset R)
  : (PrincipalRingIdeal a : RingIdealPoset R) ≤ I ↔ I a.
Proof.
  split.
  - intro h. apply (h a). exists 1. apply unit_r.
  - intros p x [b e].
    apply (fst (ideal_proper R I _ _ e)).
    exact (ideal_mul_r b a p).
Qed.

Lemma PrincipalRingIdeal_order (a b : R)
  : a ∣ b ↔ ((PrincipalRingIdeal b : RingIdealPoset R)
    ≤ PrincipalRingIdeal a).
Proof.
  symmetry. exact (PrincipalRingIdeal_leq b (PrincipalRingIdeal a)).
Qed.

End PrincipalIdeals.
