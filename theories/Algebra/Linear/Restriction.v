From Cats Require Export
  Algebra.Linear.Presentation.

#[local]
Open Scope ring_scope.
#[local]
Open Scope additive_scope.
#[local]
Open Scope linear_scope.

(** * Restriction of Scalars

    Along a ring map [f] from [R] to [S], an [S]-module becomes
    an [R]-module by letting [a] act as [f a]. The additive group
    of vectors stays fixed. On representations this is just
    precomposition with [RingMapF f]. *)

(** * 限制标量

    沿环同态 [f : RingMap R S]，让 [a] 通过 [f a] 作用，
    就把 [S] 上的模变成 [R] 上的模。向量的加法群保持不变。
    在表示的视角下，这就是与 [RingMapF f] 预复合。 *)

Section ScalarRestriction.
Context {R S : Ring} (f : RingMap R S).

Definition RestrictScalars (V : LModule S)
  : LModule R
  := ModuleOfRepresentation
      (MakeAdditiveFct _ _ (ModuleActionF V ∘F RingMapF f) _).

(** An [S]-linear map already commutes with every [f a]. *)

(** [S] 线性映射已经与每个 [f a] 的作用交换。 *)

#[program]
Definition RestrictLinear {V W : LModule S} (g : LinearMap V W)
  : LinearMap (RestrictScalars V) (RestrictScalars W)
  := LinearMapOfMagmaMap g {|map_scale := _|}.
Next Obligation. exact (map_scale (f := g) (f a) x). Qed.

(** Restriction preserves the underlying maps and their pointwise
    addition, so the functor is faithful and additive. *)

(** 限制标量保留底层映射及其逐点加法，因此所得函子忠实且加性。 *)

#[program]
Definition RestrictScalarsF
  : Fct (ModuleCat S) (ModuleCat R)
  := MakeFct
    {|fobj := RestrictScalars
    ; fmap _ _ := RestrictLinear
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros g h E x. apply E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

#[global]
Instance RestrictScalarsF_IsAdditiveF
  : IsAdditiveF RestrictScalarsF.
Proof. constructor. intros V W g h x. reflexivity. Qed.

Lemma RestrictScalarsF_faithful
  : is_faithful RestrictScalarsF.
Proof. intros V W g h E. exact E. Qed.

(** The ring map itself is linear from the regular [R]-module
    to the regular [S]-module with scalars restricted along [f]. *)

(** 限制正则 [S] 模的标量后，环同态 [f] 本身就是从正则 [R] 模
    到这个模的线性映射。 *)

#[program]
Definition RingMapLinear
  : LinearMap (RegularModule R) (RestrictScalars (RegularModule S))
  := LinearMapOfMagmaMap (ring_add_map f) {|map_scale := _|}.
Next Obligation. exact (map_bop (f := f) a x). Qed.

End ScalarRestriction.

(** ** Scalars with the Same Image

    If the kernel of [f] acts by zero, scalars with equal images
    act alike. Apply the kernel condition to their difference. *)

(** ** 像相同的标量

    若 [f] 的核作用为零，则像相同的两个标量作用相同。
    只需对它们的差应用核条件。 *)

Section KernelAction.
Context {R S : Ring} (f : RingMap R S).

Definition kernel_acts_trivially (V : LModule R)
  := ∀ a : R, f a ≈S 0%ring → ∀ x : V, a • x ≈S 0.

Lemma scale_eq_of_kernel {V : LModule R}
    (H : kernel_acts_trivially V) {a b : R}
    (E : f a ≈S f b) (x : V)
  : a • x ≈S b • x.
Proof.
  apply (cancel_r (- (b • x))).
  rewrite inv_r, <- (scale_neg_l b x).
  rewrite <- (scale_add a (- b)%ring x).
  apply H. rewrite map_add, map_neg, E. apply inv_r.
Qed.

(** The kernel acts by zero on every restricted module and
    on every module isomorphic to one. *)

(** 核在每个限制标量得到的模上作用为零，
    因而在与之同构的模上也如此。 *)

Lemma RestrictScalars_kernel_acts_trivially (W : LModule S)
  : kernel_acts_trivially (RestrictScalars f W).
Proof.
  intros a E x. change (f a • (x : W) ≈S 0).
  rewrite E. apply scale_zero_l.
Qed.

Lemma kernel_of_restriction {V : LModule R} {W : LModule S}
    (i : V ≅[ModuleCat R] RestrictScalars f W)
  : kernel_acts_trivially V.
Proof.
  intros a E x. transitivity (i.2.1 (i.1 (a • x))).
  - symmetry. exact (fst i.2.2 (a • x)).
  - rewrite (map_scale (f := i.1) a x).
    rewrite (RestrictScalars_kernel_acts_trivially W a E (i.1 x)).
    apply linear_map_zero.
Qed.

End KernelAction.

(** ** Descent along a Surjective Ring Map

    For each scalar in [S], choose a preimage in [R]. Any map
    linear over [R] between restricted modules commutes with
    this preimage, hence with the original scalar. *)

(** ** 沿满射环同态下降

    为 [S] 中每个标量选取一个 [R] 中的原像。
    限制标量后的模之间的 [R] 线性映射与原像的作用交换，
    因此也与原标量的作用交换。 *)

Section ScalarDescent.
Context {R S : Ring} (f : RingMap R S).
Context (onto : ∀ b : S, ∃ a : R, f a ≈S b).

#[program]
Definition LiftRestrictedLinear {V W : LModule S}
    (g : LinearMap (RestrictScalars f V) (RestrictScalars f W))
  : LinearMap V W
  := LinearMapOfMagmaMap g {|map_scale := _|}.
Next Obligation.
  destruct (onto a) as [b E]. rewrite <- E.
  exact (map_scale (f := g) b x).
Qed.

Definition RestrictScalarsF_fully_faithful
  : is_fully_faithful (RestrictScalarsF f).
Proof.
  split.
  - intros V W g. exists (LiftRestrictedLinear g).
    intro x. reflexivity.
  - apply RestrictScalarsF_faithful.
Defined.

(** Let a scalar act through its chosen preimage. The choice
    need not preserve equality or the ring operations. Only
    the images of the representatives matter for the action. *)

(** 让标量通过选定的原像作用。选取原像无需保持相等或环运算，
    因为作用只取决于代表元的像。 *)

Context (V : LModule R) (H : kernel_acts_trivially f V).

#[program]
Definition DescendScalars
  : LModule S
  := MakeLModule S V
    {|scale b x := (onto b).1 • x
    ; scale_proper := _
    ; scale_one := _
    ; scale_mul := _
    ; scale_add := _
    ; scale_sum := _
    |}.
Next Obligation.
  intros a b E x y K.
  transitivity ((onto b).1 • x).
  - apply (scale_eq_of_kernel f H).
    rewrite (onto a).2, (onto b).2. exact E.
  - apply scale_proper; [reflexivity|exact K].
Qed.
Next Obligation.
  transitivity ((1 : R) • x).
  - apply (scale_eq_of_kernel f H). rewrite (onto _).2.
    symmetry. exact (map_unit (f := f)).
  - apply scale_one.
Qed.
Next Obligation.
  rewrite <- scale_mul. apply (scale_eq_of_kernel f H).
  rewrite (onto _).2, (map_bop (f := f)).
  rewrite (onto a).2, (onto b).2. reflexivity.
Qed.
Next Obligation.
  rewrite <- (scale_add (onto a).1 (onto b).1 x).
  apply (scale_eq_of_kernel f H).
  rewrite (onto _).2, map_add.
  rewrite (onto a).2, (onto b).2. reflexivity.
Qed.
Next Obligation. apply scale_sum. Qed.

(** Restricting back recovers the original action up to the
    specified equality. Both comparison maps are the identity. *)

(** 再限制标量后，数乘在指定相等下恢复原作用。
    两个方向的比较映射在向量上都是恒等映射。 *)

Lemma DescendScalars_scale (a : R) (x : V)
  : f a • (x : DescendScalars) ≈S a • x.
Proof. apply (scale_eq_of_kernel f H). exact (onto (f a)).2. Qed.

#[program]
Definition restrict_descend_iso
  : V ≅[ModuleCat R] RestrictScalars f DescendScalars
  := (LinearMapOfMagmaMap id_resp {|map_scale := _|};
      (LinearMapOfMagmaMap id_resp {|map_scale := _|}; (_, _))).
Next Obligation. symmetry. apply DescendScalars_scale. Qed.
Next Obligation. apply DescendScalars_scale. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

End ScalarDescent.

(** The essential image consists exactly of modules annihilated
    by the kernel. The forward direction constructs the module
    over [S] and an isomorphism acting identically on vectors. *)

(** 本质像恰好由核作用为零的模组成。正向构造给出 [S] 上的模，
    以及在向量上为恒等映射的同构。 *)

Definition RestrictScalarsF_essential_image
    {R S : Ring} (f : RingMap R S)
    (onto : ∀ b : S, ∃ a : R, f a ≈S b)
    (V : LModule R)
  : kernel_acts_trivially f V
    ↔ ∃ W : LModule S, V ≅[ModuleCat R] RestrictScalars f W.
Proof.
  split.
  - intro H. exists (DescendScalars f onto V H).
    apply restrict_descend_iso.
  - intros [W i]. exact (kernel_of_restriction f i).
Defined.
