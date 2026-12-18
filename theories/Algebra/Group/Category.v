From Cats Require Export
  Algebra.Group.Morphism
  Algebra.Monoid.Category
  Cat.Groupoid.Core.
From Cats Require Import
  Cat.Induced
  Cat.Natural.

#[local]
Open Scope algebra_scope.

(** * Groups as Single-Object Groupoids

    The one-object category of a group uses its stored
    inverses, even when other choices are in scope. *)

(** * 群的单对象群胚解释

    群的单对象范畴使用群中选定的逆，
    即使上下文中存在其他选择也保留这份逆。 *)

#[global, program]
Instance MonoidOneObjCat_IsGpd
    (G : Group)
  : (MonoidOneObjCat G) ⦂ Gpd
  :=
  {|gpd_iso X Y (g : G) :=
      (g⁻¹; (mul_inv_l g, mul_inv_r g))
  |}.

(** Bundle the original one-object category and its inverses.
    Keep the specified equality and the original operation. *)

(** 将原单对象范畴与其群逆打包，保留指定广集相等，不另存运算。 *)

Definition GroupGpd (G : Group)
  : Gpd
  := MakeGpd B(G) _.

(** Endomorphisms at any specified object of a groupoid form a
    group. Project both laws directly so their
    chosen witnesses still compute. *)

(** 群胚任意指定对象处的自态射构成群。直接投影两条逆律，保留所选见证的
    计算行为。 *)

#[global, program]
Instance EndMonoid_HasInv
    (C : Cat) `{HC : !IsGpd C} (X : C)
  : HasInv (EndMonoid C X)
  :=
  {|inv f := gpd_inv f
  ; isInv :=
    {|mul_inv_l f := fst (gpd_iso f).2
    ; mul_inv_r f := snd (gpd_iso f).2
    |}
  |}.

(** The endomorphism group uses this exact monoid and extension. *)

(** 现有自态射群读取恰好该幺半群及扩充。 *)

Definition EndGroup (C : Cat) `{HC : !IsGpd C}
    (X : C)
  : Group
  := GroupOfMonoid (EndMonoid C X) _.

(** * The Category of Groups

    Monoid homomorphisms between groups preserve inverses.
    The forgetful functor keeps the entire hom-setoid. *)

(** * 群范畴

    群之间的幺半群同态自动保持逆，忘却函子保留整个态射广集。 *)

Definition GroupCat
  : Cat
  := @InducedCat MonoidCat Group GroupToMonoid.

Definition GroupForgetF
  : Fct GroupCat MonoidCat
  := @InducedInclusionF MonoidCat Group GroupToMonoid.

Definition group_forget_fully_faithful
  : is_fully_faithful GroupForgetF
  := @induced_inclusion_fully_faithful MonoidCat Group GroupToMonoid.

(** Forgetting the unit is also full on groups. Recover it by
    cancellation and keep the supplied map as the preimage. *)

(** 限制到群以后，忘掉单位元仍是满的。利用消去律恢复保幺性，
    原像沿用给定映射。 *)

Definition group_to_semigroup_fully_faithful
  : is_fully_faithful (MonoidToSemigroupF ∘F GroupForgetF).
Proof.
  split.
  - intros G H f.
    exists (f.1; (magma_map_unit f.2, f.2)). intro x. reflexivity.
  - intros G H f g E. exact E.
Defined.

(** ** Abelian Groups

    An abelian group has two forgetful functors. Forgetting
    commutativity or inverses leaves the same monoid homomorphisms. *)

(** ** 阿贝尔群

    阿贝尔群有两个忘却函子。无论忘掉交换律还是逆运算，
    保留的都是同一批幺半群同态。 *)

Definition AbGroupCat
  : Cat
  := @InducedCat GroupCat AbGroup AbGroupToGroup.

Definition AbGroupForgetF
  : Fct AbGroupCat GroupCat
  := @InducedInclusionF GroupCat AbGroup AbGroupToGroup.

Definition ab_group_forget_fully_faithful
  : is_fully_faithful AbGroupForgetF
  := @induced_inclusion_fully_faithful GroupCat AbGroup AbGroupToGroup.

#[program]
Definition AbGroupToCommMonoidF
  : Fct AbGroupCat CommMonoidCat
  := MakeFct
    {|fobj := AbGroupToCommMonoid
    ; fmap _ _ f := f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition ab_group_to_comm_monoid_fully_faithful
  : is_fully_faithful AbGroupToCommMonoidF.
Proof.
  split.
  - intros X Y f. exists f. intro x. reflexivity.
  - intros X Y f g E. exact E.
Defined.

(** Both routes to monoids have identity comparison components. *)

(** 到达幺半群的两条路径以恒等箭头为比较分量。 *)

#[program]
Definition ab_group_forget_iso
  : GroupForgetF ∘F AbGroupForgetF
    ≅N CommMonoidForgetF ∘F AbGroupToCommMonoidF
  := (MakeNat {|nt X := id[_]|} {|nat_naturality := _|}; _).
Next Obligation. intro x. reflexivity. Qed.
Next Obligation.
  intro X. exists id[_]. split; intro x; reflexivity.
Defined.
