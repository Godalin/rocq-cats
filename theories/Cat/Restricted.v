From Cats Require Export
  Cat.Functor.Core
  Cat.Core.
From Cats.Set Require Import
  Subset.

(** * Restricting Morphisms

    A map [j : O → C] selects the objects. An arrow from [X] to [Y]
    consists of an arrow [f] from [j X] to [j Y] and a witness of
    [P X Y f]. Identities and composition must preserve [P]. *)

(** * 限制态射

    映射 [j : O → C] 选取对象。从 [X] 到 [Y] 的态射由
    从 [j X] 到 [j Y] 的态射 [f] 和 [P X Y f] 的见证组成。
    性质 [P] 对恒等态射与复合封闭。 *)

Section Restriction.
Context {C : Cat} (O : Type) (j : O → C)
  (P : ∀ X Y, Hom (j X) (j Y) → Type)
  (Pid : ∀ X, P X X id[j X])
  (Pcomp : ∀ X Y Z g f,
    P Y Z g → P X Y f → P X Z (g ∘ f)).

#[program]
Definition RestrictedCat
  : Cat
  := MakeCat O
    {|CatHomSet X Y :=
      SubsetS (HomSet (j X) (j Y)) (P X Y)
    ; cat_id X := (id[j X]; Pid X)
    ; cat_comp X Y Z g f :=
      (g.1 ∘ f.1; Pcomp X Y Z g.1 f.1 g.2 f.2)
    |}.
Next Obligation.
  intros g g' E f f' H. apply comp_proper; assumption.
Qed.
Next Obligation. apply comp_id_r. Qed.
Next Obligation. apply comp_id_l. Qed.
Next Obligation. apply comp_assoc. Qed.

(** The inclusion forgets precisely the evidence on arrows. *)

(** 嵌入函子只忘掉态射上的性质见证。 *)

#[program]
Definition RestrictedInclusionF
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

(** The inclusion is faithful since equality ignores the witnesses. *)

(** 态射相等只比较底层箭头，因此嵌入函子忠实。 *)

Lemma restricted_inclusion_faithful
  : is_faithful RestrictedInclusionF.
Proof. intros X Y f g E. exact E. Qed.

End Restriction.
