From Cats Require Export
  Algebra.Group.Abelian
  Algebra.Monoid.Morphism.
From Cats Require Import
  Algebra.Group.Equation
  Cat.Induced
  Cat.Natural.

Local Open Scope algebra_scope.

(** * Homomorphisms of Setoid Groups

    A homomorphism of the underlying monoids sends a left inverse to
    a left inverse. Uniqueness in the target identifies it with the
    chosen inverse, using only the specified equality. *)

(** * 广集群的同态

    底层幺半群的同态把左逆送到左逆。目标群中逆的唯一性保证它与选定
    的逆按指定相等关系相等。 *)

Lemma group_map_inv {G H : Group} (f : MonoidMapS G H) (x : G)
  : f.1 (x⁻¹) ≈S (f.1 x)⁻¹.
Proof.
  apply inv_unique.
  rewrite <- (snd f.2), mul_inv_l. exact (fst f.2).
Qed.

(** Groups therefore inherit the entire hom-setoid of monoid maps. *)

(** 因此群可以直接沿用幺半群同态的整个 Hom 广集。 *)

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

Program Definition AbGroupToCommMonoidF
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

Program Definition ab_group_forget_iso
  : GroupForgetF ∘F AbGroupForgetF
    ≅N CommMonoidForgetF ∘F AbGroupToCommMonoidF
  := (MakeNat {|nt X := id[_]|} {|nat_naturality := _|}; _).
Next Obligation. intro x. reflexivity. Qed.
Next Obligation.
  intro X. exists id[_]. split; intro x; reflexivity.
Defined.
