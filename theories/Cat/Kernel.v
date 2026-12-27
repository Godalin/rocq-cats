From Cats Require Export
  Cat.Additive
  Cat.Equalizer
  Cat.Coequalizer.
From Cats Require Import
  Algebra.Group.Equation
  Cat.Isomorphism.

(** * Kernels and Cokernels

    Take the equalizer with the additive zero. No zero object
    needs to be selected. *)

(** * 核与余核

    取给定态射与加法零态射的等化子，无需选定零对象。 *)

Definition is_kernel {C : Cat} `{!HasHomAddition C}
    {X Y K : C} (f : Hom X Y) (k : Hom K X)
  := is_equalizer f 0ₕ K k.

Minks.Mixin HasKernel (C : Cat)
  extends HasHomAddition C
  :=
  { Ker {X Y : C} : Hom X Y → C
  ; kerι {X Y : C} (f : Hom X Y) : Hom (Ker f) X
  ; kernel_universal {X Y : C} {f : Hom X Y}
      : is_kernel f (kerι f)
  }.

Arguments Ker {_ _ _ _ _} _.
Arguments kerι {_ _ _ _ _} _.
Arguments kernel_universal {_ _ _ _ _ _}.

(** ** Factoring through a Kernel

    Bilinearity reduces the equalizing condition to vanishing. *)

(** ** 经核分解

    由双线性，等化条件化为复合等于零。 *)

Section KernelMaps.
Context {C : Cat} `{!HasPreadditive C} {X Y : C} {f : Hom X Y}.

Lemma kernel_zero {K : C} {k : Hom K X} (H : is_kernel f k)
  : f ∘ k ≈ 0ₕ.
Proof. rewrite (fst H). apply hom_zero_comp. Qed.

Definition kernel_factor {K T : C} {k : Hom K X}
    (H : is_kernel f k) (g : Hom T X) (E : f ∘ g ≈ 0ₕ)
  : ∃ h, is_unique (λ h, k ∘ h ≈ g) h.
Proof.
  apply (snd H T g). rewrite E, hom_zero_comp. reflexivity.
Defined.

Context `{!HasKernel C}.

Definition ker_lift {T : C} (g : Hom T X) (E : f ∘ g ≈ 0ₕ)
  : Hom T (Ker f)
  := (kernel_factor kernel_universal g E).1.

Lemma ker_lift_β {T : C} (g : Hom T X) (E : f ∘ g ≈ 0ₕ)
  : kerι f ∘ ker_lift g E ≈ g.
Proof. exact (this (kernel_factor kernel_universal g E).2). Qed.

Lemma ker_ext {T : C} (u v : Hom T (Ker f))
    (E : kerι f ∘ u ≈ kerι f ∘ v)
  : u ≈ v.
Proof. exact (equalizer_hom_ext kernel_universal u v E). Qed.

End KernelMaps.

(** A cokernel is a kernel in the opposite category. *)

(** 余核就是反范畴中的核。 *)

Definition is_cokernel {C : Cat} `{!HasHomAddition C}
    {X Y Q : C} (f : Hom X Y) (q : Hom Y Q)
  := is_kernel (C := C^op) f q.

Minks.Mixin HasCokernel (C : Cat)
  extends HasHomAddition C
  :=
  { hasOpKernel :: HasKernel (C^op)
  }.

(** ** Dual Factorization

    The opposite inclusion and lift are the projection and
    descent map in the original category. *)

(** ** 对偶分解

    反范畴中的包含与提升即原范畴中的投影与下降映射。 *)

Section CokernelMaps.
Context {C : Cat} `{!HasHomAddition C} `{!HasCokernel C}
  {X Y : C}.

Definition Coker (f : Hom X Y)
  : C
  := Ker (C := C^op) f.

Definition cokerπ (f : Hom X Y)
  : Hom Y (Coker f)
  := kerι (C := C^op) f.

Context {f : Hom X Y}.

Definition cokernel_universal
  : is_cokernel f (cokerπ f)
  := kernel_universal (C := C^op).

Context `{!IsBilinear C}.

Lemma cokernel_zero
  : cokerπ f ∘ f ≈ 0ₕ.
Proof. exact (kernel_zero (C := C^op) cokernel_universal). Qed.

Definition coker_desc {T : C} (g : Hom Y T) (E : g ∘ f ≈ 0ₕ)
  : Hom (Coker f) T
  := ker_lift (C := C^op) (f := f) g E.

Lemma coker_desc_β {T : C} (g : Hom Y T) (E : g ∘ f ≈ 0ₕ)
  : coker_desc g E ∘ cokerπ f ≈ g.
Proof. exact (ker_lift_β (C := C^op) (f := f) g E). Qed.

Lemma coker_ext {T : C} (u v : Hom (Coker f) T)
    (E : u ∘ cokerπ f ≈ v ∘ cokerπ f)
  : u ≈ v.
Proof. exact (ker_ext (C := C^op) (f := f) u v E). Qed.

End CokernelMaps.

(** ** Equalizers by Subtraction

    A cone equalizes two arrows exactly when their difference
    kills it. Both universal properties use the same map. *)

(** ** 用减法构造等化子

    一个锥等化两条态射，当且仅当与它们的差复合为零。
    两个泛性质使用同一个中介态射。 *)

#[local]
Open Scope additive_scope.

Definition hom_diff {C : Cat} `{!HasHomAddition C}
    {X Y : C} (f g : Hom X Y)
  : Hom X Y
  := f +ₕ (- (g : HomGroup X Y)).

(** Bilinearity allows subtraction before or after composition. *)

(** 由双线性，可以在复合之前或之后作差。 *)

Section Differences.
Context {C : Cat} `{!HasPreadditive C} {X Y : C}
  (f g : Hom X Y).

Lemma hom_diff_equalizes {T : C} (t : Hom T X)
  : hom_diff f g ∘ t ≈ 0ₕ ∘ t ↔ f ∘ t ≈ g ∘ t.
Proof.
  unfold hom_diff. rewrite comp_add_r, hom_zero_comp.
  pose proof (@additive_neg (HomGroup X Y) (HomGroup T Y)
    t^* _ g) as E.
  change ((- (g : HomGroup X Y)) ∘ t
    ≈ - ((g ∘ t) : HomGroup T Y)) in E.
  rewrite E.
  pose proof (inv_r ((g ∘ t) : HomGroup T Y)) as R.
  split.
  - intro H. apply (cancel_r (- ((g ∘ t) : HomGroup T Y))).
    transitivity (@hom_zero C _ T Y).
    + exact H.
    + symmetry. exact R.
  - intro H. rewrite H. exact R.
Qed.

Definition kernel_is_equalizer {K : C} {k : Hom K X}
    (H : is_kernel (hom_diff f g) k)
  : is_equalizer f g K k.
Proof.
  split.
  - exact (fst (hom_diff_equalizes k) (fst H)).
  - intros T t E. exact (snd H T t (snd (hom_diff_equalizes t) E)).
Defined.

End Differences.

(** Both conversions are explicit to avoid circular search. *)

(** 两种转换均显式使用，以免实例搜索循环。 *)

Definition Kernel_HasEqualizer {C : Cat}
    `{!HasHomAddition C} `{!IsBilinear C} `{!HasKernel C}
  : HasEqualizer C.
Proof.
  refine
    {|EqObj _ _ f g := Ker (hom_diff f g)
    ; eqι _ _ f g := kerι (hom_diff f g)
    |}.
  intros X Y f g. exact (kernel_is_equalizer f g kernel_universal).
Defined.

Definition Equalizer_HasKernel {C : Cat}
    `{!HasHomAddition C} `{!HasEqualizer C}
  : HasKernel C
  :=
  {|Ker _ _ f := Eq[f,0ₕ]
  ; kerι _ _ f := ιeq[f,0ₕ]
  ; kernel_universal _ _ _ := equalizer_universal
  |}.

Definition Cokernel_HasCoequalizer {C : Cat}
    `{!HasHomAddition C} `{!IsBilinear C} `{!HasCokernel C}
  : HasCoequalizer C
  :=
  {|hasOpEqualizer :=
    @Kernel_HasEqualizer (C^op) _ (Op_IsBilinear C) _
  |}.

Definition Coequalizer_HasCokernel {C : Cat}
    `{!HasHomAddition C} `{!HasCoequalizer C}
  : HasCokernel C
  := {|hasOpKernel := Equalizer_HasKernel|}.

(** ** Uniqueness up to Isomorphism

    Factor both inclusions through each other. Kernel cancellation
    proves the inverse equations without comparing proof fields. *)

(** ** 同构意义下的唯一性

    两个包含态射相互分解，用核的消去律证明互逆，不比较证明字段。 *)

Section KernelComparison.
Context {C : Cat} `{!HasPreadditive C} {X Y K L : C}
  {f : Hom X Y} {k : Hom K X} {l : Hom L X}
  (H : is_kernel f k) (G : is_kernel f l).

Definition KernelIso
  : K ≅ L.
Proof.
  pose (u := kernel_factor G k (kernel_zero H)).
  pose (v := kernel_factor H l (kernel_zero G)).
  exists u.1, v.1. split.
  - apply (equalizer_hom_ext H).
    rewrite <- comp_assoc, (this v.2), (this u.2), comp_id_r.
    reflexivity.
  - apply (equalizer_hom_ext G).
    rewrite <- comp_assoc, (this u.2), (this v.2), comp_id_r.
    reflexivity.
Defined.

Lemma KernelIso_comm
  : l ∘ (KernelIso.1) ≈ k.
Proof. exact (this (kernel_factor G k (kernel_zero H)).2). Qed.

End KernelComparison.

Definition CokernelIso {C : Cat} `{!HasPreadditive C}
    {X Y K L : C} {f : Hom X Y} {k : Hom Y K} {l : Hom Y L}
    (H : is_cokernel f k) (G : is_cokernel f l)
  : K ≅ L
  := (KernelIso (C := C^op) G H)^opI.

(** A chosen equalizer and a chosen kernel of the difference
    agree up to an isomorphism over the source. *)

(** 选定的等化子与差的核在源对象上同构。 *)

Section EqualizerComparison.
Context {C : Cat} `{!HasPreadditive C} {X Y : C}
  (f g : Hom X Y).

Definition equalizer_is_kernel {K : C} {k : Hom K X}
    (H : is_equalizer f g K k)
  : is_kernel (hom_diff f g) k.
Proof.
  split.
  - exact (snd (hom_diff_equalizes f g k) (fst H)).
  - intros T t E.
    exact (snd H T t (fst (hom_diff_equalizes f g t) E)).
Defined.

Context `{!HasEqualizer C} `{!HasKernel C}.

Definition EqKernelIso
  : Eq[f,g] ≅ Ker (hom_diff f g)
  := KernelIso (equalizer_is_kernel equalizer_universal)
    kernel_universal.

Lemma EqKernelIso_comm
  : kerι (hom_diff f g) ∘ EqKernelIso.1 ≈ ιeq[f,g].
Proof. apply KernelIso_comm. Qed.

End EqualizerComparison.

(** The opposite comparison identifies the cokernel of the
    difference with the coequalizer. *)

(** 反范畴中的比较同构给出差的余核与余等化子之间的同构。 *)

Definition CokerCoeqIso {C : Cat} `{!HasPreadditive C}
    `{!HasCoequalizer C} `{!HasCokernel C}
    {X Y : C} (f g : Hom X Y)
  : Coker (hom_diff f g) ≅ Coeq[f,g]
  := (EqKernelIso (C := C^op) f g)^opI.
