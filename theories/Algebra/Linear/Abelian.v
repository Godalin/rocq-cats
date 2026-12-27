From Cats Require Export
  Algebra.Group.AbelianCategory
  Algebra.Linear.Product.

#[local]
Open Scope additive_scope.
#[local]
Open Scope linear_scope.

(** * Modules Form an Abelian Category

    Reuse the kernels and quotients of the additive groups.
    The only new data are the scalar actions. *)

(** * 模构成阿贝尔范畴

    复用加法群的核与商，只需补上数乘作用。 *)

Section LinearKernels.
Context {R : Ring} {V W : LModule R} (f : LinearMap V W).
Let u := linear_add_map f.

(** The kernel is closed under scalar multiplication. *)

(** 核对数乘封闭。 *)

#[program]
Definition ModuleKernel
  : LModule R
  := MakeLModule R (AbKernel u)
    {|scale a x := (a • x.1; _)
    ; scale_proper := _
    ; scale_one := _
    ; scale_mul := _
    ; scale_add := _
    ; scale_sum := _
    |}.
Next Obligation.
  change (f (a • x.1) ≈S 0).
  assert (E : f x.1 ≈S 0) by exact x.2.
  rewrite (map_scale (f := f)), E. apply scale_zero_r.
Qed.
Next Obligation.
  intros a b E x y H. apply scale_proper; assumption.
Qed.
Next Obligation. apply scale_one. Qed.
Next Obligation. apply scale_mul. Qed.
Next Obligation. apply scale_add. Qed.
Next Obligation. apply scale_sum. Qed.

#[program]
Definition ModuleKernelInclusion
  : LinearMap ModuleKernel V
  := LinearMapOfMagmaMap (AbKernelInclusion u) {|map_scale := _|}.
Next Obligation. reflexivity. Qed.

#[program]
Definition ModuleKernelLift {T : LModule R} (g : LinearMap T V)
    (E : ∀ x, f (g x) ≈S 0)
  : LinearMap T ModuleKernel
  := LinearMapOfMagmaMap (AbKernelLift u (linear_add_map g) E)
    {|map_scale := _|}.
Next Obligation. apply map_scale. Qed.

(** Scalar multiplication respects the quotient by the image.
    A witness for the difference scales to a new witness. *)

(** 数乘尊重模去像的商相等。对差的原像见证作数乘，
    即得到新的见证。 *)

#[program]
Definition ModuleCokernel
  : LModule R
  := MakeLModule R (AbCokernel u)
    {|scale a x := a • (x : W)
    ; scale_proper := _
    ; scale_one := _
    ; scale_mul := _
    ; scale_add := _
    ; scale_sum := _
    |}.
Next Obligation.
  intros a b E x y [v H].
  exists (a • v).
  change (f (a • v) ≈S - (a • (x : W)) + (b • (y : W))).
  change (f v ≈S - (x : W) + (y : W)) in H.
  rewrite (map_scale (f := f)), H, scale_sum, scale_neg_r, E.
  reflexivity.
Qed.
Next Obligation.
  apply (coset_of_equiv (AbImageNormal u)). apply scale_one.
Qed.
Next Obligation.
  apply (coset_of_equiv (AbImageNormal u)). apply scale_mul.
Qed.
Next Obligation.
  apply (coset_of_equiv (AbImageNormal u)). apply scale_add.
Qed.
Next Obligation.
  apply (coset_of_equiv (AbImageNormal u)). apply scale_sum.
Qed.

#[program]
Definition ModuleCokernelProjection
  : LinearMap W ModuleCokernel
  := LinearMapOfMagmaMap (AbCokernelProjection u) {|map_scale := _|}.
Next Obligation.
  apply (coset_of_equiv (AbImageNormal u)). reflexivity.
Qed.

#[program]
Definition ModuleCokernelDesc {T : LModule R} (g : LinearMap W T)
    (E : ∀ x, g (f x) ≈S 0)
  : LinearMap ModuleCokernel T
  := LinearMapOfMagmaMap (AbCokernelDesc u (linear_add_map g) E)
    {|map_scale := _|}.
Next Obligation. apply map_scale. Qed.

End LinearKernels.

(** ** Universal Properties over a Fixed Ring

    The lifted maps compute on the same representatives as
    the corresponding abelian group maps. *)

(** ** 固定环上的泛性质

    提升后的映射作用于代表元的方式与相应的阿贝尔群同态相同。 *)

Section ModuleKernels.
Context (R : Ring).

#[global, program]
Instance ModuleCat_HasKernel
  : HasKernel (ModuleCat R)
  :=
  {|Ker _ _ := ModuleKernel
  ; kerι _ _ := ModuleKernelInclusion
  |}.
Next Obligation.
  split.
  - intro x. exact x.2.
  - intros T g E. exists (ModuleKernelLift f g E).
    split; [intro x; reflexivity | intros h H; exact H].
Defined.

#[global, program]
Instance ModuleCat_HasCokernel
  : HasCokernel (ModuleCat R)
  :=
  {|hasOpKernel :=
    {|Ker _ _ := ModuleCokernel
    ; kerι _ _ := ModuleCokernelProjection
    |}
  |}.
Next Obligation.
  split.
  - exact (AbCokernelProjection_zero (linear_add_map f)).
  - intros T g E.
    assert (H : ∀ x, g (f x) ≈S 0).
    { intro x. transitivity (g 0). exact (E x). apply map_unit. }
    exists (ModuleCokernelDesc f g H).
    split; [intro x; reflexivity | intros h L; exact L].
Defined.

End ModuleKernels.

(** ** Inverses of Linear Maps

    An inverse on the underlying setoids preserves sums and
    scalar multiplication by cancellation. *)

(** ** 线性映射的逆

    底层广集上的逆映射由消去律保持加法和数乘。 *)

Section LinearInverse.
Context {R : Ring} {V W : LModule R} (f : LinearMap V W)
  (g : W → V) (P : Proper ([≈S] ==> [≈S]) g)
  (L : ∀ x, g (f x) ≈S x) (H : ∀ y, f (g y) ≈S y).

Lemma linear_inv_cancel (x y : V) (E : f x ≈S f y)
  : x ≈S y.
Proof.
  rewrite <- (L x), <- (L y). apply P. exact E.
Qed.

#[program]
Definition LinearInv
  : LinearMap W V
  := MakeLinearMap
    (MakeFunS_resp {|resp_func := g; resp_proper := P|})
    {|map_bop := _|} {|map_scale := _|}.
Next Obligation.
  apply linear_inv_cancel.
  rewrite (linear_map_add f), !H. reflexivity.
Qed.
Next Obligation.
  apply linear_inv_cancel.
  rewrite (map_scale (f := f)), !H. reflexivity.
Qed.

Definition linear_iso
  : is_iso (C := ModuleCat R) f.
Proof. exists LinearInv. split; assumption. Defined.

End LinearInverse.

(** Use the inverse on abelian groups. The two lifts may carry
    different witnesses of membership in the image, so compare
    representatives after applying the original map. *)

(** 复用阿贝尔群上的逆函数。两次提升可能携带不同的像成员见证，
    故将代表元送入原映射后再比较。 *)

Definition LinearComparisonIso {R : Ring} {V W : LModule R}
    (f : LinearMap V W)
  : is_iso (coim_to_im (C := ModuleCat R) f).
Proof.
  pose (i := AbComparisonIso (linear_add_map f)).
  refine (linear_iso (coim_to_im (C := ModuleCat R) f)
    (λ x, i.1 x) _ _ _).
  - intros x y E. exact (func_proper i.1 x y E).
  - intro x. apply (coim_equiv (linear_add_map f)).
    exact (image_repr_spec (linear_add_map f)
      (coim_to_im (C := ModuleCat R) f x)).
  - intro x. exact (snd i.2 x).
Defined.

#[global]
Instance ModuleCat_IsAbelian (R : Ring)
  : IsAbelian (ModuleCat R)
  := {|coim_to_im_iso _ _ := LinearComparisonIso|}.

(** No commutativity of the scalar ring is required. *)

(** 标量环无需满足交换律。 *)

Definition ModuleAbelianCat (R : Ring)
  : AbelianCat
  := AbelianCatOfHasAbelian (ModuleCat R) _.
