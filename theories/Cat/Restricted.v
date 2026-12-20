From Cats Require Export
  Cat.Functor.Core
  Cat.Core.
From Cats.Set Require Import
  Induced.

(** * Restricting Morphisms

    For [j : O → C], choose a representation of the arrows
    between the images of objects. The underlying arrows need
    only preserve identities and composition up to hom equality.
    Pass this choice explicitly, since the same [j] may admit
    several restrictions. *)

(** * 限制态射

    给定 [j : O → C]，为对象的像之间的态射选取表示。
    底层箭头只需在 Hom 相等意义下保持恒等与复合。
    同一个 [j] 可以有多种限制，因此显式传入所选的限制。 *)

Record HomRestriction (C : Cat) (O : Type) (j : O → C)
  :=
  { arrow : O → O → Type
  ; underlying (X Y : O) : arrow X Y → Hom (j X) (j Y)
  ; lift_id (X : O) : arrow X X
  ; lift_comp (X Y Z : O)
    : arrow Y Z → arrow X Y → arrow X Z
  ; underlying_id (X : O)
    : underlying X X (lift_id X) ≈ id[j X]
  ; underlying_comp (X Y Z : O)
      (g : arrow Y Z) (f : arrow X Y)
    : underlying X Z (lift_comp X Y Z g f)
      ≈ underlying Y Z g ∘ underlying X Y f
  }.

Arguments arrow {_ _ _} _ _ _.
Arguments underlying {_ _ _} _ {_ _} _.
Arguments lift_id {_ _ _} _ _.
Arguments lift_comp {_ _ _} _ {_ _ _} _ _.
Arguments underlying_id {_ _ _} _ _.
Arguments underlying_comp {_ _ _} _ {_ _ _} _ _.

(** ** The Category of Represented Arrows

    Pull equality back along the projection. All category laws
    then follow from those in [C]. *)

(** ** 由态射表示构成的范畴

    沿投影拉回相等关系，全部范畴律即可由 [C] 的范畴律推出。 *)

Section Representation.
Context {C : Cat} {O : Type} {j : O → C}
  (R : HomRestriction C O j).

Definition ArrowS (X Y : O)
  : SetC
  := InducedS (HomSet (j X) (j Y)) (arrow R X Y)
      (@underlying _ _ _ R X Y).

#[program]
Definition RestrictedCat
  : Cat
  := MakeCat O
    {|CatHomSet := ArrowS
    ; cat_id := lift_id R
    ; cat_comp _ _ _ := lift_comp R
    |}.
Next Obligation.
  intros g g' E f f' H.
  rewrite !underlying_comp.
  apply comp_proper; assumption.
Qed.
Next Obligation.
  rewrite underlying_comp, underlying_id.
  apply comp_id_r.
Qed.
Next Obligation.
  rewrite underlying_comp, underlying_id.
  apply comp_id_l.
Qed.
Next Obligation.
  rewrite !underlying_comp.
  apply comp_assoc.
Qed.

(** Forget the representation and keep its underlying arrow. *)

(** 忘掉表示，只保留底层态射。 *)

#[program]
Definition RestrictedInclusionF
  : Fct RestrictedCat C
  := MakeFct
    {|fobj := j
    ; fmap _ _ := underlying R
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := underlying_id R
      ; fmap_comp _ _ _ := underlying_comp R
      |}
    |}.
Next Obligation. intros f g E. exact E. Qed.

Lemma restricted_inclusion_faithful
  : is_faithful RestrictedInclusionF.
Proof.
  intros X Y f g E. simpl in E.
  exact E.
Qed.

End Representation.

(** ** Restriction by a Predicate

    Store an arrow together with its witness of [P].
    Identity and composition use the two closure proofs. *)

(** ** 用谓词限制

    将态射与其满足 [P] 的见证一同保存。
    恒等和复合分别使用相应的封闭性证明。 *)

Section Predicate.
Context {C : Cat} (O : Type) (j : O → C)
  (P : ∀ X Y, Hom (j X) (j Y) → Type)
  (Pid : ∀ X, P X X id[j X])
  (Pcomp : ∀ X Y Z g f,
    P Y Z g → P X Y f → P X Z (g ∘ f)).

#[program]
Definition PredicateRestriction
  : HomRestriction C O j
  :=
  {|arrow X Y := ∃ f : Hom (j X) (j Y), P X Y f
  ; underlying _ _ f := f.1
  ; lift_id X := (id[j X]; Pid X)
  ; lift_comp X Y Z g f :=
    (g.1 ∘ f.1; Pcomp X Y Z g.1 f.1 g.2 f.2)
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

End Predicate.
