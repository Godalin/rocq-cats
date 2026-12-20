From Cats Require Export
  Algebra.Linear.Additive
  Algebra.Ring.Preadditive.
From Cats Require Import
  Algebra.Monoid.Action.

(** * Modules as Additive Functors

    A scalar acts by an additive endomorphism. The other sum law
    makes the resulting functor additive on the hom-set of the
    one-object category of the ring. *)

(** * 作为加性函子的模

    每个标量作用为加法自同态。另一条分配律保证所得函子
    在环的单对象范畴的态射广集上保持加法。 *)

Section Representation.
Context {R : Ring}.

#[program]
Definition ModuleActionF
    (V : LeftModule R)
  : Fct (RingOneObj R) AbGroupCat
  := MakeFct
    {|fobj _ := V
    ; fmap _ _ a := AddMapOfSums (scale_additive (V := V) a)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros a b H x. apply scale_proper; [exact H|reflexivity].
Qed.
Next Obligation. intro x. apply scale_one. Qed.
Next Obligation. intro x. apply scale_mul. Qed.

#[global]
Instance ModuleActionF_IsAdditiveF
    (V : LeftModule R)
  : IsAdditiveF (ModuleActionF V).
Proof. constructor. intros X Y a b x. exact (scale_add a b x). Qed.

Definition ModuleRepresentation (V : LeftModule R)
  : AdditiveFct (RingOneObj R) AbGroupCat
  := MakeAdditiveFct _ _ (ModuleActionF V) _.

(** In reverse, evaluate at the sole object. Functoriality gives
    the action laws and each arrow already preserves sums. *)

(** 反向在唯一对象处求值。函子律给出作用律，每个态射已经保持和。 *)

#[program]
Definition ModuleOfRepresentation
    (F : AdditiveFct (RingOneObj R) AbGroupCat)
  : LeftModule R
  := MakeLeftModule R (F tt)
    {|scale a x := (act F a) x
    ; scale_proper := _
    ; scale_one := _
    ; scale_mul := _
    ; scale_add := _
    ; scale_sum := _
    |}.
Next Obligation.
  intros a b E x y H.
  transitivity ((act F a) y).
  - apply func_proper. exact H.
  - exact (act_proper F a b E y).
Qed.
Next Obligation. exact (act_unit F x). Qed.
Next Obligation. exact (act_mul F a b x). Qed.
Next Obligation.
  exact (fmap_add (IsAdditiveF := AdditiveFct_isAdditiveF _ _ F)
    (X := tt) (Y := tt) a b x).
Qed.
Next Obligation. exact (map_mul (f := act F a) x y). Qed.

(** ** Linearity and Naturality

    A linear map intertwines the actions, which is precisely the
    naturality square for each scalar. *)

(** ** 线性与自然性

    线性映射交织两个数乘作用，这正是每个标量对应的自然性方块。 *)

Definition LinearN {V W : LeftModule R}
    (f : LinearMap V W)
  : ModuleActionF V ⇒ ModuleActionF W
  := EquivariantN (F := ModuleActionF V) (G := ModuleActionF W)
       (f := linear_add_map f) (λ a x, map_scale (f := f) a x).

#[program]
Definition linear_of_nat
    {F G : AdditiveFct (RingOneObj R) AbGroupCat}
    (α : F ⇒ G)
  : LinearMap (ModuleOfRepresentation F) (ModuleOfRepresentation G)
  := @LinearMapOfMagmaMap R
      (ModuleOfRepresentation F) (ModuleOfRepresentation G) (α tt)
    {|map_scale := _|}.
Next Obligation. exact (nat_equivariant α a x). Qed.

End Representation.

(** ** Equivalence of Categories

    Use all natural transformations between the additive functors.
    The comparison components keep each vector unchanged. *)

(** ** 范畴等价

    使用加性函子之间的所有自然变换。比较分量保持每个向量不变。 *)

Section ModuleEquivalence.
Context (R : Ring).

Definition RepresentationCat
  := AdditiveFctCat (RingOneObj R) AbGroupCat.

#[program]
Definition ModuleRepresentationF
  : Fct (ModuleCat R) RepresentationCat
  := MakeFct
    {|fobj := ModuleRepresentation
    ; fmap _ _ := LinearN
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E [] x. apply E. Qed.
Next Obligation. intros [] x. reflexivity. Qed.
Next Obligation. intros [] x. reflexivity. Qed.

#[program]
Definition RepresentationModuleF
  : Fct RepresentationCat (ModuleCat R)
  := MakeFct
    {|fobj := ModuleOfRepresentation
    ; fmap _ _ := linear_of_nat
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros α β E. exact (E tt). Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

#[program]
Definition module_representation_iso
  : RepresentationModuleF ∘F ModuleRepresentationF ≅N IdF
  := (MakeNat
        {|nt V := @LinearMapOfMagmaMap R
            (ModuleOfRepresentation (ModuleRepresentation V)) V
            (MakeMagmaMap id_resp) {|map_scale := _|}|}
        {|nat_naturality := _|};
      λ V, (@LinearMapOfMagmaMap R V
        (ModuleOfRepresentation (ModuleRepresentation V))
        (MakeMagmaMap id_resp) {|map_scale := _|}; (_, _))).
Next Obligation. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

#[program]
Definition representation_module_iso
  : ModuleRepresentationF ∘F RepresentationModuleF
    ≅N IdF
  := (MakeNat
        {|nt F := EquivariantN
            (F := ModuleActionF (ModuleOfRepresentation F)) (G := F)
            (f := id[F tt]) _|}
        {|nat_naturality := _|};
      λ F, (EquivariantN
        (F := F) (G := ModuleActionF (ModuleOfRepresentation F))
        (f := id[F tt]) _; (_, _))).
Next Obligation. intros a x. reflexivity. Qed.
Next Obligation. intros [] x. reflexivity. Qed.
Next Obligation. intros a x. reflexivity. Qed.
Next Obligation. intros [] x. reflexivity. Qed.
Next Obligation. intros [] x. reflexivity. Qed.

Definition module_representation_equiv
  : ModuleCat R ≃C RepresentationCat
  := (ModuleRepresentationF; (RepresentationModuleF;
       (module_representation_iso, representation_module_iso))).

Lemma module_representation_triangle
    (V : LeftModule R)
  : fmap ModuleRepresentationF (module_representation_iso.1 V)
    ≈ representation_module_iso.1 (ModuleRepresentationF V).
Proof. intros [] x. reflexivity. Qed.

Lemma representation_module_triangle
    (F : RepresentationCat)
  : fmap RepresentationModuleF (representation_module_iso.1 F)
    ≈ module_representation_iso.1 (RepresentationModuleF F).
Proof. intro x. reflexivity. Qed.

End ModuleEquivalence.

(** ** Modules from Hom-Sets

    In a preadditive category, postcomposition makes the arrows
    into [Y] a left module over the endomorphism ring of [Y].
    Precomposition is linear for this action. *)

(** ** 从态射广集得到模

    在预加性范畴中，后复合使到 [Y] 的态射构成 [Y] 的自同态环上的左模。
    前复合对该作用是线性的。 *)

Section HomModules.
Context {C : Cat} `{!HasPreadditive C}.

#[program]
Definition HomModule (X Y : C)
  : LeftModule (EndRing C Y)
  := MakeLeftModule (EndRing C Y) (HomGroup X Y)
    {|scale g f := g ∘ f
    ; scale_proper := comp_proper
    ; scale_one := comp_id_l
    ; scale_mul := comp_assoc
    ; scale_add := comp_add_r
    ; scale_sum := comp_add_l
    |}.

#[program]
Definition hom_module_pre {W X Y : C}
    (f : Hom W X)
  : LinearMap (HomModule X Y) (HomModule W Y)
  := @MakeLinearMap (EndRing C Y) (HomModule X Y) (HomModule W Y)
      f^* (comp_r_additive f)
    {|map_scale := _|}.
Next Obligation. apply comp_assoc. Qed.

End HomModules.
