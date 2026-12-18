From Cats Require Export
  Algebra.Monoid.Morphism
  Algebra.Monoid.Commutative
  Algebra.Semigroup.Category.
From Cats Require Import
  Cat.Induced
  Cat.Natural
  Cat.Restricted
  Instance.Set.Core.

#[local]
Open Scope algebra_scope.

(** * Monoids and Single-Object Categories

    Multiplication [g ⋅ f] is categorical composition [g ∘ f]. The
    object type is literally [unit], viewed at any object level [o].
    The arrow and equality levels are those of the original setoid. *)

(** * 幺半群与单对象范畴

    乘法 [g ⋅ f] 解释为范畴复合 [g ∘ f]。对象类型确为 [unit]，可置于任意
    对象宇宙 [o]。态射及其相等沿用原广集的宇宙。 *)

#[program]
Definition MonoidOneObjCat@{u p l o}
    (M : Monoid@{u p l})
  : Cat@{o u p l l}
  := MakeCat unit
    {|CatHomSet _ _ := M
    ; cat_id _ := 1
    ; cat_comp _ _ _ g f := g ⋅ f
    ; cat_comp_proper _ _ _ := mul_proper
    ; cat_comp_id_r _ _ := mul_unit_r
    ; cat_comp_id_l _ _ := mul_unit_l
    ; cat_comp_assoc _ _ _ _ := mul_assoc
    |}.

(** Use the smallest object universe by default. Repeated occurrences
    of [B(M)] then share the native universe of [unit]. *)

(** 简写默认选最小对象宇宙，使各处 [B(M)] 共用 [unit] 的原生宇宙。 *)

Notation "'B(' M ')'"
  := (MonoidOneObjCat@{_ _ _ Set} M)
  (at level 0, format "B( M )")
  : cat_scope.

(** Identities extend the existing endomorphism semigroup to a monoid.
    This provides the reverse construction in particular for a specified
    singleton category, without storing composition a second time. *)

(** 恒等箭头将已有自态射半群扩展为幺半群；特别地，这给出指定单对象范畴的
    反向构造，不重复保存复合。 *)

#[global, program]
Instance EndMagma_HasUnit
    (C : Cat) (X : C)
  : HasUnit (EndMagma C X)
  :=
  {|mul_unit := id[X]
  ; isUnit :=
    {|mul_unit_l := comp_id_l
    ; mul_unit_r := comp_id_r
    |}
  |}.

(** The existing monoid presentation reuses the selected
    endomorphism semigroup and its identity extension without
    rebuilding composition. *)

(** 现有幺半群呈现复用选定自态射半群及恒等扩充，不重建复合。 *)

Definition EndMonoid (C : Cat) (X : C)
  : Monoid
  := MonoidOfSemigroup (EndSemigroup C X) _.

(** The inclusion of the endomorphism monoid sends its sole object
    to [X] and keeps each arrow unchanged. *)

(** 自态射幺半群的嵌入把唯一对象送到 [X]，保持各个态射不变。 *)

#[program]
Definition EndMonoidInclusionF
    (C : Cat) (X : C)
  : Fct (MonoidOneObjCat (EndMonoid C X)) C
  := MakeFct
    {|fobj _ := X
    ; fmap _ _ f := f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** * The Category of Monoids

    A morphism preserves multiplication and the unit.
    Forgetting the unit gives a semigroup homomorphism. *)

(** * 幺半群范畴

    态射保持乘法和单位元。忘掉单位元后得到半群同态。 *)

Definition MonoidCat
  : Cat
  := @RestrictedCat SetCat Monoid MonoidToSetC
      is_monoid_map is_monoid_map_id
      is_monoid_map_comp.

#[program]
Definition MonoidToSemigroupF
  : Fct MonoidCat SemigroupCat
  := MakeFct
    {|fobj := MonoidToSemigroup
    ; fmap _ _ := monoid_map_to_magma
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Lemma monoid_to_semigroup_faithful
  : is_faithful MonoidToSemigroupF.
Proof. intros X Y f g E. exact E. Qed.

Definition MonoidForgetF
  : Fct MonoidCat SetCat
  := MagmaForgetF ∘F SemigroupForgetF
      ∘F MonoidToSemigroupF.

Lemma monoid_forget_faithful
  : is_faithful MonoidForgetF.
Proof. intros X Y f g E. exact E. Qed.

(** ** Commutativity and Units

    Commutativity places no further condition on a homomorphism.
    Both inclusions therefore keep the original arrows. *)

(** ** 交换律与单位元

    交换律不对同态提出额外要求，两个嵌入函子都保留原来的箭头。 *)

Definition CommMagmaCat
  : Cat
  := @InducedCat MagmaCat CommMagma
      CommMagmaToMagma.

Definition CommMagmaForgetF
  : Fct CommMagmaCat MagmaCat
  := @InducedInclusionF MagmaCat CommMagma CommMagmaToMagma.

Definition comm_magma_forget_fully_faithful
  : is_fully_faithful CommMagmaForgetF
  := @induced_inclusion_fully_faithful
      MagmaCat CommMagma CommMagmaToMagma.

Definition CommMonoidCat
  : Cat
  := @InducedCat MonoidCat CommMonoid CommMonoidToMonoid.

Definition CommMonoidForgetF
  : Fct CommMonoidCat MonoidCat
  := @InducedInclusionF MonoidCat CommMonoid CommMonoidToMonoid.

Definition comm_monoid_forget_fully_faithful
  : is_fully_faithful CommMonoidForgetF
  := @induced_inclusion_fully_faithful
      MonoidCat CommMonoid CommMonoidToMonoid.

(** Forget the unit and associativity, retaining commutativity. *)

(** 忘掉单位元和结合律，保留交换律。 *)

#[program]
Definition CommMonoidToCommMagmaF
  : Fct CommMonoidCat CommMagmaCat
  := MakeFct
    {|fobj := CommMonoidToCommMagma
    ; fmap _ _ := monoid_map_to_magma
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Lemma comm_monoid_to_comm_magma_faithful
  : is_faithful CommMonoidToCommMagmaF.
Proof. intros X Y f g E. exact E. Qed.

(** Both routes retain the same multiplication and underlying map. *)

(** 两条路径保留相同的乘法和底层映射。 *)

#[program]
Definition comm_monoid_forget_iso
  : CommMagmaForgetF ∘F CommMonoidToCommMagmaF
    ≅N SemigroupForgetF ∘F MonoidToSemigroupF
      ∘F CommMonoidForgetF
  := (MakeNat {|nt X := id[_]|} {|nat_naturality := _|}; _).
Next Obligation. intro x. reflexivity. Qed.
Next Obligation.
  intro X. exists id[_]. split; intro x; reflexivity.
Defined.
