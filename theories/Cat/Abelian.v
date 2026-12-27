From Cats Require Export Cat.Kernel.

From Cats Require Import
  Cat.Isomorphism
  Cat.EqualizerMorphism
  Cat.RegularEpi
  Cat.RegularFactorization.

(** * The Coimage and Image

    Factor an arrow first through the cokernel of its kernel,
    then through the kernel of its cokernel. *)

(** * 余像与像

    先经核的余核分解，再经余核的核分解。 *)

Minks.Struct PreabelianCat
  extends AdditiveCat
  with  hasKernel : HasKernel,
        hasCokernel : HasCokernel
  exports HasPreabelian [category].

(** ** The Canonical Comparison

    Its two outer maps are epic and monic respectively, so the
    factorization determines the comparison uniquely. *)

(** ** 典范比较态射

    外侧的两条态射分别为满态射与单态射，
    因而分解式唯一确定比较态射。 *)

Section Comparison.
Context {C : Cat} `{!HasPreadditive C}
  `{!HasKernel C} `{!HasCokernel C}
  {X Y : C} (f : Hom X Y).

Definition Coim
  : C
  := Coker (kerι f).

Definition Im
  : C
  := Ker (cokerπ f).

Definition coimπ
  : Hom X Coim
  := cokerπ (kerι f).

Definition imι
  : Hom Im Y
  := kerι (cokerπ f).

Definition coim_desc
  : Hom Coim Y
  := coker_desc f (kernel_zero kernel_universal).

Lemma coim_desc_β
  : coim_desc ∘ coimπ ≈ f.
Proof. apply coker_desc_β. Qed.

Lemma coim_desc_zero
  : cokerπ f ∘ coim_desc ≈ 0ₕ.
Proof.
  apply (coker_ext (f := kerι f)).
  rewrite comp_assoc, coim_desc_β, hom_zero_comp.
  apply cokernel_zero.
Qed.

Definition coim_to_im
  : Hom Coim Im
  := ker_lift coim_desc coim_desc_zero.

Lemma coim_to_im_factor
  : (imι ∘ coim_to_im) ∘ coimπ ≈ f.
Proof.
  transitivity (coim_desc ∘ coimπ).
  - apply comp_proper; [apply ker_lift_β | reflexivity].
  - apply coim_desc_β.
Qed.

Lemma coim_to_im_unique (m : Hom Coim Im)
    (E : (imι ∘ m) ∘ coimπ ≈ f)
  : m ≈ coim_to_im.
Proof.
  apply (ker_ext (f := cokerπ f)).
  apply (coker_ext (f := kerι f)).
  transitivity f. exact E. symmetry. apply coim_to_im_factor.
Qed.

End Comparison.

(** An abelian category has an invertible comparison for every
    arrow. Its inverse is part of the computational data. *)

(** 阿贝尔范畴中每条态射的典范比较态射均可逆，
    逆映射是可计算的数据。 *)

Minks.Mixin IsAbelian (C : Cat)
  extends HasPreadditive C, HasKernel C, HasCokernel C
  :=
  { coim_to_im_iso {X Y : C} (f : Hom X Y)
      : is_iso (coim_to_im f)
  }.

Minks.Struct AbelianCat
  extends PreabelianCat
  with  isAbelian : IsAbelian
  exports HasAbelian [category].

Arguments coim_to_im_iso {_ _ _ _ _ _ _ _} _.

(** ** Exactness at the Middle Object

    The inclusion of the image must itself be a kernel of the
    next arrow. This compares subobjects, not just their domains. *)

(** ** 在中间对象处正合

    像的包含态射本身应当是后一态射的核。
    此条件比较子对象，同时考虑它们的包含态射。 *)

Section Exactness.
Context {C : Cat} `{!HasPreadditive C}
  `{!HasKernel C} `{!HasCokernel C}
  {X Y Z : C} (f : Hom X Y) (g : Hom Y Z).

Definition is_exact
  := is_kernel g (imι f).

Lemma image_zero
  : cokerπ f ∘ imι f ≈ 0ₕ.
Proof. exact (kernel_zero kernel_universal). Qed.

(** The first equation puts the image inside the kernel.
    The second gives the reverse containment. *)

(** 第一式给出像包含于核，第二式给出反向包含。 *)

Theorem exact_iff
  : is_exact ↔ (g ∘ f ≈ 0ₕ ∧ cokerπ f ∘ kerι g ≈ 0ₕ).
Proof.
  split.
  - intro H. split.
    + rewrite <- (coim_to_im_factor f), <- !comp_assoc.
      rewrite (kernel_zero H), !hom_zero_comp. reflexivity.
    + destruct (kernel_factor H (kerι g)
        (kernel_zero kernel_universal)) as [t E].
      rewrite <- (this E), <- comp_assoc.
      rewrite image_zero. apply hom_zero_comp.
  - intros [L R].
    unfold is_exact. split.
    + rewrite <- (coker_desc_β g L), comp_assoc.
      rewrite image_zero.
      rewrite comp_hom_zero, hom_zero_comp. reflexivity.
    + intros T t H.
      apply (kernel_factor (kernel_universal (f := cokerπ f))).
      assert (E : g ∘ t ≈ 0ₕ).
      { rewrite H. apply hom_zero_comp. }
      rewrite <- (ker_lift_β t E), <- comp_assoc, R.
      apply hom_zero_comp.
Defined.

(** Exactness gives an isomorphism commuting with both inclusions. *)

(** 正合性给出与两个包含态射交换的同构。 *)

Definition ExactIso (E : is_exact)
  : Im f ≅ Ker g
  := KernelIso E kernel_universal.

Lemma ExactIso_comm (E : is_exact)
  : kerι g ∘ (ExactIso E).1 ≈ imι f.
Proof. apply KernelIso_comm. Qed.

End Exactness.

(** Every map is exact with its kernel on the left and its
    cokernel on the right, even before assuming abelianness. *)

(** 任何态射与左侧的核、右侧的余核分别构成正合对，
    无需假设范畴为阿贝尔范畴。 *)

Section ExactPairs.
Context {C : Cat} `{!HasPreadditive C}
  `{!HasKernel C} `{!HasCokernel C} {X Y : C} (f : Hom X Y).

Definition kernel_exact
  : is_exact (kerι f) f.
Proof.
  apply (snd (exact_iff _ _)). split.
  - exact (kernel_zero kernel_universal).
  - apply cokernel_zero.
Defined.

Definition cokernel_exact
  : is_exact f (cokerπ f)
  := kernel_universal.

End ExactPairs.

(** ** Images as Regular Factorizations

    Transport the coimage projection along the comparison
    isomorphism. The resulting regular epi and kernel inclusion
    give an image in the general subobject sense. *)

(** ** 像与正规分解

    沿比较同构传递余像投影，由此得到的正规满态射与核包含态射
    给出一般子对象意义下的像。 *)

Section AbelianImages.
Context {C : Cat} `{!HasPreadditive C}
  `{!HasKernel C} `{!HasCokernel C} `{!IsAbelian C}
  {X Y : C} (f : Hom X Y).

Definition CoimIso
  : Coim f ≅ Im f
  := (coim_to_im f; coim_to_im_iso f).

Definition im_factor
  : Hom X (Im f)
  := coim_to_im f ∘ coimπ f.

Definition im_factor_cokernel
  : is_cokernel (kerι f) im_factor.
Proof.
  split.
  - change (im_factor ∘ kerι f ≈ im_factor ∘ 0ₕ).
    unfold im_factor. rewrite !comp_assoc.
    apply comp_l. exact (fst (cokernel_universal (f := kerι f))).
  - intros T t E.
    pose (u := snd (cokernel_universal (f := kerι f)) T t E).
    pose (w := (u.1 : @Hom C (Coim f) T)).
    exists (w ∘ CoimIso.2.1).
    pose (U := iso_precomp_universal CoimIso w).
    split.
    + change ((w ∘ CoimIso.2.1) ∘ (CoimIso.1 ∘ coimπ f) ≈ t).
      rewrite <- comp_assoc, (this U). exact (this u.2).
    + intros h H. apply (that U). apply (that u.2).
      change (((h : @Hom C (Im f) T) ∘ CoimIso.1) ∘ coimπ f ≈ t).
      rewrite comp_assoc. exact H.
Defined.

Definition im_factor_regular
  : is_regular_epi im_factor
  := (Ker f; (kerι f; (0ₕ; im_factor_cokernel))).

End AbelianImages.

(** Keep the chosen regular factorization explicit. *)

(** 显式启用这组选定的正规分解。 *)

#[program]
Definition Abelian_HasRegularFactorization {C : Cat}
    `{!HasHomAddition C} `{!IsBilinear C}
    `{!HasKernel C} `{!HasCokernel C} `{!IsAbelian C}
  : HasRegularFactorization C
  :=
  {|regular_factorization X Y f :=
    (Im f; (im_factor f;
      (EqualizerMono (kernel_universal (f := cokerπ f));
        (_, im_factor_regular f))))
  |}.
Next Obligation.
  change (imι f ∘ (coim_to_im f ∘ coimπ f) ≈ f).
  rewrite <- comp_assoc. apply coim_to_im_factor.
Qed.
