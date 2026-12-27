From Cats Require Export
  Cat.Abelian
  Algebra.Group.Product
  Algebra.Group.Quotient.

#[local]
Open Scope additive_scope.

(** * Kernels and Cokernels of Abelian Groups

    Membership in a kernel carries an equality witness.
    Equality modulo an image carries a preimage witness.
    Use a common bound for elements and equality in the model. *)

(** * 阿贝尔群的核与余核

    核的成员携带等式见证，模去像后的相等携带原像见证。
    在这个模型中对元素和相等使用共同的宇宙上界。 *)

Section GroupKernels.
Context {A B : AbGroup} (f : MonoidMap A B).

#[program]
Definition AbKernel
  : AbGroup
  := AbGroupOfGroup (GroupOfSubgroup (KernelSubgroup f))
    {|comm := _|}.
Next Obligation. apply comm. Qed.

Definition AbKernelInclusion
  : MonoidMap AbKernel A
  := SubgroupInclusion (KernelSubgroup f).

#[program]
Definition AbKernelLift {T : AbGroup} (g : MonoidMap T A)
    (E : ∀ x, f (g x) ≈S 0)
  : MonoidMap T AbKernel
  := MakeMonoidMap
    (MakeFunS_resp {|resp_func x := (g x; E x)|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. intros x y H. apply func_proper. exact H. Qed.
Next Obligation. apply map_bop. Qed.
Next Obligation. apply map_unit. Qed.

(** Quotient by the image, which is automatically normal. *)

(** 商去像子群。由交换性，该子群自动正规。 *)

Definition AbImageNormal
  : NormalSubgroup B
  := AbNormalSubgroup (ImageSubgroup f).

#[program]
Definition AbCokernel
  : AbGroup
  := AbGroupOfGroup (B ⧸ AbImageNormal)%alg {|comm := _|}.
Next Obligation.
  apply (coset_of_equiv AbImageNormal). apply comm.
Qed.

Definition AbCokernelProjection
  : MonoidMap B AbCokernel
  := QuotientMap AbImageNormal.

Lemma AbCokernelProjection_zero (x : A)
  : AbCokernelProjection (f x) ≈S 0.
Proof.
  apply (snd (quotient_map_kernel AbImageNormal (f x))).
  exists x. reflexivity.
Qed.

Definition AbCokernelDesc {T : AbGroup} (g : MonoidMap B T)
    (E : ∀ x, g (f x) ≈S 0)
  : MonoidMap AbCokernel T.
Proof.
  refine (QuotientLift AbImageNormal g _).
  intros y [x h]. rewrite <- h. apply E.
Defined.

End GroupKernels.

(** The inclusion forgets the proof. The projection keeps
    the representative. Both uniqueness laws are pointwise. *)

(** 包含映射遗忘证明，商投影保留代表元。
    两种唯一性均逐点成立。 *)

#[global, program]
Instance AbGroupCat_HasKernel
  : HasKernel AbGroupCat
  :=
  {|Ker _ _ := AbKernel
  ; kerι _ _ := AbKernelInclusion
  |}.
Next Obligation.
  split.
  - intro x. exact x.2.
  - intros T g E. exists (AbKernelLift f g E).
    split; [intro x; reflexivity | intros h H; exact H].
Defined.

#[global, program]
Instance AbGroupCat_HasCokernel
  : HasCokernel AbGroupCat
  :=
  {|hasOpKernel :=
    {|Ker _ _ := AbCokernel
    ; kerι _ _ := AbCokernelProjection
    |}
  |}.
Next Obligation.
  split.
  - exact (AbCokernelProjection_zero f).
  - intros T g E.
    assert (H : ∀ x, g (f x) ≈S 0).
    { intro x. transitivity (g 0). exact (E x). apply map_unit. }
    exists (AbCokernelDesc f g H).
    split; [intro x; reflexivity | intros h L; exact L].
Defined.

(** ** The First Isomorphism Theorem in the Category

    The image consists of elements equal to zero modulo the range.
    For [y] the quotient equality supplies a preimage of
    [- y + 0]. Negate that preimage to recover a representative.
    No choice of a section of the quotient is needed. *)

(** ** 范畴中的第一同构定理

    像由模去值域后等于零的元素组成。对 [y]，商相等给出
    [- y + 0] 的原像。取该原像的相反数就得到所需的代表元，
    无需为商投影选择截面。 *)

Section ComparisonInverse.
Context {A B : AbGroup} (f : MonoidMap A B).

Let I := Im (C := AbGroupCat) f.
Let Q := Coim (C := AbGroupCat) f.

Lemma coim_equiv (x y : A) (E : f x ≈S f y)
  : (x : Q) ≈S y.
Proof.
  exists (- x + y; snd (kernel_equiv f x y) E).
  reflexivity.
Qed.

Definition image_repr (y : I)
  : A
  := - (y.2.1).

Lemma image_repr_spec (y : I)
  : f (image_repr y) ≈S y.1.
Proof.
  unfold image_repr. rewrite (group_map_inv f).
  transitivity (- (- y.1 + 0)).
  - apply inv_proper. exact y.2.2.
  - rewrite unit_r. apply inv_inv.
Qed.

#[program]
Definition AbImageToCoim
  : MonoidMap I Q
  := MakeMonoidMap
    (MakeFunS_resp {|resp_func := image_repr|})
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation.
  intros y z E. apply coim_equiv. rewrite !image_repr_spec. exact E.
Qed.
Next Obligation.
  apply coim_equiv.
  rewrite (map_bop (f := f)), !image_repr_spec. reflexivity.
Qed.
Next Obligation.
  apply coim_equiv.
  rewrite image_repr_spec. symmetry. apply map_unit.
Qed.

Definition AbComparisonIso
  : is_iso (coim_to_im (C := AbGroupCat) f).
Proof.
  exists AbImageToCoim. split.
  - intro x. apply coim_equiv. apply image_repr_spec.
  - intro y. apply image_repr_spec.
Defined.

End ComparisonInverse.

#[global]
Instance AbGroupCat_IsAbelian
  : IsAbelian AbGroupCat
  := {|coim_to_im_iso _ _ := AbComparisonIso|}.

(** The abelian structure uses the product and zero group
    already selected on the additive category. *)

(** 阿贝尔结构沿用加性范畴中已选定的积和零群。 *)

Definition AbGroupAbelianCat
  : AbelianCat
  := AbelianCatOfHasAbelian AbGroupCat _.
