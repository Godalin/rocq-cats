From Cats Require Export
  Cat.Functor.Core
  Cat.Core.
From Cats.Set Require Import
  Subset.

(** * Restricting Morphisms

    Select objects of a category and retain arrows with evidence
    of a property closed under identities and composition. The
    hom-setoid ignores this evidence. *)

(** * 限制态射

    选取范畴中的对象，保留带有性质见证的态射。
    该性质对恒等与复合封闭，态射广集相等忽略见证。 *)

Section Restriction.
Context {C : Cat} (O : Type) (j : O → C)
  (P : ∀ X Y, Hom (j X) (j Y) → Type)
  (Pid : ∀ X, P X X id[j X])
  (Pcomp : ∀ X Y Z g f, P Y Z g → P X Y f → P X Z (g ∘ f)).

Program Definition RestrictedCat
  : Cat
  := MakeCat O
    {|CatHomSet X Y := SubsetS (HomSet (j X) (j Y)) (P X Y)
    ; cat_id X := (id[j X]; Pid X)
    ; cat_comp X Y Z g f := (g.1 ∘ f.1; Pcomp X Y Z g.1 f.1 g.2 f.2)
    |}.
Next Obligation.
  intros g g' E f f' H. apply comp_proper; assumption.
Qed.
Next Obligation. apply comp_id_r. Qed.
Next Obligation. apply comp_id_l. Qed.
Next Obligation. apply comp_assoc. Qed.

(** The inclusion forgets precisely the evidence on arrows. *)

(** 嵌入函子只忘掉态射上的性质见证。 *)

Program Definition RestrictedInclusionF
  : Fct RestrictedCat C
  := MakeFct
    {|fobj := j
    ; fmap _ _ f := f.1
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros f g E. exact E. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** Equality in the restricted hom-set only compares underlying arrows. *)

(** 受限 Hom 广集的相等只比较底层箭头。 *)

Lemma restricted_inclusion_faithful : is_faithful RestrictedInclusionF.
Proof. intros X Y f g E. exact E. Qed.

End Restriction.
