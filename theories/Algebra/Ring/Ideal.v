From Cats Require Export
  Algebra.Ring.Morphism.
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

Minks.Mixin IsIdeal (R : Rng) (P : R → Type)
  :=
  { ideal_proper :: Proper ([≈S] ==> iffT) P
  ; ideal_zero : P 0
  ; ideal_add (x y : R) : P x → P y → P (x + y)
  ; ideal_neg (x : R) : P x → P (- x)
  ; ideal_mul_l (a x : R) : P x → P (a ⋅ x)
  ; ideal_mul_r (a x : R) : P x → P (x ⋅ a)
  }.

Minks.Struct Ideal (R : Rng)
  over  member : (R → Type)
  with  isIdeal : IsIdeal [R, member].

(** The zero ideal retains witnesses of equality to zero. *)

(** 零理想保留元素与零相等的见证。 *)

#[program]
Definition ZeroIdeal (R : Rng)
  : Ideal R
  := MakeIdeal R (λ x, x ≈S 0)
    {|ideal_proper := _
    ; ideal_zero := _
    ; ideal_add := _
    ; ideal_neg := _
    ; ideal_mul_l := _
    ; ideal_mul_r := _
    |}.
Next Obligation. intros x y E. rewrite E. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. rewrite X, X0. apply unit_l. Qed.
Next Obligation.
  rewrite X. symmetry. apply inv_unique. apply unit_l.
Qed.
Next Obligation. rewrite X. apply mul_zero_r. Qed.
Next Obligation. rewrite X. apply mul_zero_l. Qed.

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

Lemma ideal_of_nonzero {D : DivRing} (I : D → Type)
    `{!IsIdeal D I}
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
  := MakeIdeal R (λ x, I (f x))
    {|ideal_proper := _
    ; ideal_zero := _
    ; ideal_add := _
    ; ideal_neg := _
    ; ideal_mul_l := _
    ; ideal_mul_r := _
    |}.
Next Obligation. intros x y E. rewrite E. reflexivity. Qed.
Next Obligation. rewrite (map_zero f). apply ideal_zero. Qed.
Next Obligation.
  rewrite (map_add f). apply ideal_add; assumption.
Qed.
Next Obligation.
  rewrite (map_neg f). apply ideal_neg. assumption.
Qed.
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
