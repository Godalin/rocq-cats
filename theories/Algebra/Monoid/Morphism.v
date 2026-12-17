From Cats Require Export
  Algebra.Monoid.Commutative
  Algebra.Semigroup.Morphism.
From Cats Require Import
  Cat.Induced
  Cat.Natural
  Cat.Restricted
  Instance.Set.Core.
From Cats.Set Require Import
  Subset.

Local Open Scope algebra_scope.

(** * Homomorphisms of Setoid Monoids

    Add preservation of the unit to the magma law. Keep both witnesses
    on the same setoid map so its first projection is still the map. *)

(** * 广集幺半群的同态

    在原群同态条件上增加保单位元条件。两个见证附在同一个广集映射上，
    第一投影仍直接给出映射。 *)

Definition is_monoid_map (M N : Monoid)
    (f : M →r N)
  := f 1 ≈S 1 ∧ is_magma_map M N f.

Global Instance is_monoid_map_proper
    (M N : Monoid)
  : Proper (carrier_equiv (M →S N) ==> iffT) (is_monoid_map M N).
Proof.
  intros f g E. split; intros [Hu Hm]; split.
  - rewrite <- (E 1). exact Hu.
  - exact (fst (is_magma_map_proper M N f g E) Hm).
  - rewrite (E 1). exact Hu.
  - exact (snd (is_magma_map_proper M N f g E) Hm).
Qed.

Definition MonoidMapS (M N : Monoid)
  : SetC
  := SubsetS (M →S N) (is_monoid_map M N).

Lemma is_monoid_map_id (M : Monoid)
  : is_monoid_map M M id_resp.
Proof. split; [reflexivity | apply is_magma_map_id]. Qed.

Lemma is_monoid_map_comp (M N P : Monoid)
    (g : N →r P) (f : M →r N)
    (Hg : is_monoid_map N P g)
    (Hf : is_monoid_map M N f)
  : is_monoid_map M P (g ∘r f).
Proof.
  split.
  - transitivity (g 1).
    + exact (func_proper g _ _ (fst Hf)).
    + exact (fst Hg).
  - exact (is_magma_map_comp M N P g f (snd Hg) (snd Hf)).
Qed.

Definition monoid_map_id (M : Monoid)
  : MonoidMapS M M
  := (id_resp; is_monoid_map_id M).

Definition MonoidCat
  : Cat
  := @RestrictedCat SetCat Monoid MonoidToSetC
       is_monoid_map is_monoid_map_id is_monoid_map_comp.

(** Forgetting the unit drops only its preservation witness.
    Forgetting multiplication as well recovers the setoid map. *)

(** 忘掉单位元只删除保单位元见证。再忘掉乘法便得到底层广集映射。 *)

Definition monoid_map_to_magma {M N : Monoid}
    (f : MonoidMapS M N)
  : MagmaMapS M N
  := (f.1; snd f.2).

Program Definition MonoidToSemigroupF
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
  := MagmaForgetF ∘F SemigroupForgetF ∘F MonoidToSemigroupF.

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
  := @InducedCat MagmaCat CommMagma CommMagmaToMagma.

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

Program Definition CommMonoidToCommMagmaF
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

Program Definition comm_monoid_forget_iso
  : CommMagmaForgetF ∘F CommMonoidToCommMagmaF
    ≅N SemigroupForgetF ∘F MonoidToSemigroupF ∘F CommMonoidForgetF
  := (MakeNat {|nt X := id[_]|} {|nat_naturality := _|}; _).
Next Obligation. intro x. reflexivity. Qed.
Next Obligation.
  intro X. exists id[_]. split; intro x; reflexivity.
Defined.
