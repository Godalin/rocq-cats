From Cats Require Export
  Algebra.Group.Morphism.
From Cats Require Import
  Algebra.Group.Equation.
From Cats.Set Require Import
  Subset.

#[local]
Open Scope algebra_scope.

(** * Subgroups and Normal Subgroups

    A subgroup is a predicate on a group. Membership respects
    the specified equality and may carry computational data. *)

(** * 子群与正规子群

    子群是群上的谓词。隶属见证可以携带数据，
    隶属关系须保持群的指定相等。 *)

Minks.Mixin IsSubgroup (G : Group) (P : G → Type)
  :=
  { subgroup_proper :: Proper ([≈S] ==> iffT) P
  ; subgroup_unit : P 1
  ; subgroup_bop (x y : G) : P x → P y → P (x ⋅ y)
  ; subgroup_inv (x : G) : P x → P (x⁻¹)
  }.

Minks.Struct Subgroup (G : Group)
  over  member : (G → Type)
  with  isSubgroup : IsSubgroup [G, member].

(** Normality closes this same subgroup under conjugation. *)

(** 正规性要求同一个子群在共轭下封闭。 *)

Minks.Mixin IsNormal (G : Group) (P : G → Type)
  extends IsSubgroup G P
  :=
  { normal_conj (a x : G) : P x → P (a⁻¹ ⋅ x ⋅ a)
  }.

Minks.Struct NormalSubgroup (G : Group)
  extends Subgroup G
  with  isNormal : IsNormal [G, member, isSubgroup].

(** ** The Underlying Group

    Restrict the operations to the subset. Equality ignores the
    witnesses, so the inclusion reflects equality by definition. *)

(** ** 子群的群结构

    将运算限制到子集。相等忽略隶属见证，
    因而包含映射按定义反映相等。 *)

Section Restriction.
Universes u e l v k.
Context {G : Group@{u e l}} (H : Subgroup G).

#[program]
Definition GroupOfSubgroup
  : Group@{v e k}
  := MakeGroup (SubsetS G H)
    {|bop x y := (x.1 ⋅ y.1; subgroup_bop x.1 y.1 x.2 y.2)
    ; bop_proper := _
    |}
    {|assoc := _|}
    {|bop_unit := (1; subgroup_unit)
    ; isUnit :=
      {|unit_l := _
      ; unit_r := _
      |}
    |}
    {|inv x := (x.1⁻¹; subgroup_inv x.1 x.2)
    ; isInv :=
      {|inv_l := _
      ; inv_r := _
      |}
    |}.
Next Obligation.
  intros x y E a b F. apply bop_proper; assumption.
Qed.
Next Obligation. apply assoc. Qed.
Next Obligation. apply unit_l. Qed.
Next Obligation. apply unit_r. Qed.
Next Obligation. apply inv_l. Qed.
Next Obligation. apply inv_r. Qed.

(** Forget the membership witness and retain the element. *)

(** 遗忘隶属见证，保留元素本身。 *)

#[program]
Definition SubgroupInclusion
  : MonoidMap GroupOfSubgroup G
  := MakeMonoidMap subset_inclusion_resp
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

End Restriction.

(** Conjugation in an abelian group fixes each element.
    Thus every subgroup is normal. *)

(** 阿贝尔群中的共轭固定每个元素，故任意子群都是正规子群。 *)

#[program]
Definition AbNormalSubgroup {A : AbGroup} (P : Subgroup A)
  : NormalSubgroup A
  := NormalSubgroupOfSubgroup A P {|normal_conj := _|}.
Next Obligation.
  rewrite comm, <- assoc, inv_r, unit_l. assumption.
Qed.

(** The trivial subgroup consists of elements equal to the unit. *)

(** 平凡子群由所有等于幺元的元素组成。 *)

#[program]
Definition UnitSubgroup (G : Group)
  : Subgroup G
  := MakeSubgroup G (λ x, x ≈S 1)
    {|subgroup_proper := _
    ; subgroup_unit := _
    ; subgroup_bop := _
    ; subgroup_inv := _
    |}.
Next Obligation. intros x y E. rewrite E. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. rewrite X, X0. apply unit_l. Qed.
Next Obligation. rewrite X. apply inv_unit. Qed.

(** ** Kernels and Images

    A group homomorphism uses the underlying monoid map.
    Preservation of inverses follows from its two laws. *)

(** ** 核与像

    群同态采用底层幺半群同态。由保乘法与保幺性可得保逆性。 *)

Section Homomorphism.
Context {G H : Group} (f : MonoidMap G H).

(** Pull back membership along a homomorphism. *)

(** 沿同态取子群的原像。 *)

#[program]
Definition PreimageSubgroup (P : Subgroup H)
  : Subgroup G
  := MakeSubgroup G (λ x, P (f x))
    {|subgroup_proper := _
    ; subgroup_unit := _
    ; subgroup_bop := _
    ; subgroup_inv := _
    |}.
Next Obligation. intros x y E. rewrite E. reflexivity. Qed.
Next Obligation.
  change (P (f 1)). rewrite (map_unit (f := f)).
  exact (subgroup_unit (P := P)).
Qed.
Next Obligation.
  change (P (f (x ⋅ y))).
  rewrite (map_bop (f := f)). exact (subgroup_bop _ _ X X0).
Qed.
Next Obligation.
  change (P (f (x⁻¹))).
  rewrite (group_map_inv f). exact (subgroup_inv _ X).
Qed.

(** The kernel is the preimage of the trivial subgroup.
    A conjugate of the unit is the unit. *)

(** 核是平凡子群的原像。幺元的共轭仍为幺元。 *)

#[program]
Definition KernelSubgroup
  : NormalSubgroup G
  := NormalSubgroupOfSubgroup G (PreimageSubgroup (UnitSubgroup H))
    {|normal_conj := _|}.
Next Obligation.
  rewrite !(map_bop (f := f)), X, unit_r, (group_map_inv f).
  apply inv_l.
Qed.

(** The kernel detects equality of images. *)

(** 用核判定两个元素的像是否相等。 *)

Lemma kernel_equiv (x y : G)
  : KernelSubgroup (x⁻¹ ⋅ y) ↔ f x ≈S f y.
Proof.
  change (f (x⁻¹ ⋅ y) ≈S 1 ↔ f x ≈S f y).
  rewrite (map_bop (f := f)), (group_map_inv f). split.
  - intro E. apply (cancel_l (f x)⁻¹).
    rewrite inv_l. symmetry. exact E.
  - intro E. rewrite E. apply inv_l.
Qed.

(** The image retains a preimage for each element. Its closure
    witnesses compute preimages of products and inverses. *)

(** 像为每个元素保留一个原像。封闭性见证计算乘积与逆的原像。 *)

#[program]
Definition ImageSubgroup
  : Subgroup H
  := MakeSubgroup H (λ y, ∃ x : G, f x ≈S y)
    {|subgroup_proper := _
    ; subgroup_unit := (1; map_unit (f := f))
    ; subgroup_bop x y u v := (u.1 ⋅ v.1; _)
    ; subgroup_inv x u := (u.1⁻¹; _)
    |}.
Next Obligation.
  intros y z E. split; intros [x h]; exists x.
  - transitivity y; assumption.
  - transitivity z. exact h. symmetry. exact E.
Defined.
Next Obligation.
  rewrite (map_bop (f := f)), u.2, v.2. reflexivity.
Qed.
Next Obligation.
  rewrite (group_map_inv f), u.2. reflexivity.
Qed.

(** The factor into the image stores its input as the preimage. *)

(** 到像的分解映射以输入自身作为原像。 *)

#[program]
Definition ToImage
  : MonoidMap G (GroupOfSubgroup ImageSubgroup)
  := MakeMonoidMap
    (subset_pair_resp (P := ImageSubgroup) f
      (λ x, (x; reflexivity (f x))))
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. exact (map_bop (f := f) x y). Qed.
Next Obligation. exact (map_unit (f := f)). Qed.

End Homomorphism.

(** [ker[f]] is a normal subgroup of the source. [im[f]] is the
    image as a group, with a preimage stored for each element. *)

(** [ker[f]] 是源群的正规子群。[im[f]] 是像群，
    其中每个元素都带有一个原像。 *)

Notation "'ker[' f ']'"
  := (KernelSubgroup f)
  (at level 0, format "ker[ f ]")
  : algebra_scope.
Notation "'im[' f ']'"
  := (GroupOfSubgroup (ImageSubgroup f))
  (at level 0, format "im[ f ]")
  : algebra_scope.
