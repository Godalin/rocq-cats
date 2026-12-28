From Cats.Logic.Kripke Require Export Morphism.
From Cats Require Export Cat.Restricted.
From Cats.Set.Category Require Export Core.

(** * The Category of Kripke Frames

    Bounded morphisms compose as respectful maps. Equality
    compares the images of worlds, ignoring the choices
    made when lifting successors. *)

(** * 克里普克框架范畴

    有界态射按保相等映射复合。相等只比较世界的像，
    无须比较提升后继时所作的选择。 *)

#[program]
Definition KripkeFrameRestriction
  : HomRestriction SetCat KripkeFrame KripkeFrameToSetC
  :=
  {|arrow := BoundedMorphism
  ; underlying := BoundedMorphismToFunS_resp
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition KripkeFrameCat
  : Cat
  := RestrictedCat KripkeFrameRestriction.

Definition KripkeFrameForgetF
  : Fct KripkeFrameCat SetCat
  := RestrictedInclusionF KripkeFrameRestriction.

#[global]
Instance bounded_morphism_proper (K L : KripkeFrame)
  : Proper (@HomEq KripkeFrameCat K L ==> [≈S])
      (BoundedMorphismToFunS_resp K L)
  := fmap_proper (IsFct := isFct KripkeFrameForgetF).
