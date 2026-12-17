From Cats Require Export
  Cat.Functor.ObjectEquality.
From Cats Require Import
  Cat.CatCat.

(** * Thinness and Skeletality

    Thinness compares parallel arrows. Skeletality compares objects
    using a chosen equality. Each condition makes sense on its own. *)

(** * 薄性与骨架性

    薄性比较平行箭头。骨架性利用选定的相等比较对象。两个条件彼此独立。 *)

Minks.Mixin IsThin (C : Cat)
  :=
  { thin_eq {X Y : C} (f g : Hom X Y) : f ≈ g
  }.

Minks.Struct ThinCat
  over category : Cat
  with  isThin as isThin : IsThin.

(** Object equality already acts by isomorphisms. Skeletality
    supplies the converse relative to this same equality. *)

(** 对象相等已经给出同构。骨架性对同一份相等补上反方向。 *)

Minks.Mixin IsSkeletal (C : Cat)
  extends HasObEq C
  :=
  { ob_eq_of_iso {X Y : C} : X ≅ Y → X ≈₀ Y
  }.

Minks.Struct SkeletalCat
  extends EqCat
  with  isSkeletal as isSkeletal : IsSkeletal.

(** Both parents refer to one category and one hom family. *)

(** 两个父结构引用同一范畴和同一态射族。 *)

Minks.Struct SkeletalThinCat
  extends SkeletalCat, ThinCat.

(** Oppositely directed arrows in a thin category are mutually inverse. *)

(** 薄范畴中方向相反的两个箭头互逆。 *)

Definition thin_iso {C : Cat} `{!IsThin C} {X Y : C}
    (f : Hom X Y) (g : Hom Y X)
  : X ≅ Y.
Proof. exists f, g. split; apply thin_eq. Defined.

(** Specified object equality supplies a chosen isomorphism. *)

(** 指定对象相等给出选定同构。 *)

Definition iso_of_ob_eq {C : Cat} `{!HasObEq C} {X Y : C}
    (p : X ≈₀ Y) : X ≅ Y
  := (ob_eq_hom p; ob_eq_hom_iso p).

(** ** Functors into Skeletal Thin Categories

    A functor sends equality comparisons to isomorphisms. Skeletality
    recovers equality of the images. Thinness then gives preservation
    of the chosen comparison arrows. *)

(** ** 到骨架薄范畴的函子

    函子将相等的比较箭头映为同构。骨架性恢复像对象相等，薄性再给出
    选定比较箭头的保持性。 *)

Section FunctorsIntoSkeletal.
Context {C D : Cat} `{!HasObEq C} `{!HasObEq D} `{!IsSkeletal D}.

Definition skeletal_fobj_proper (F : Fct C D)
  : Proper (ObEq ==> ObEq) (fobj F).
Proof.
  intros X Y p. apply ob_eq_of_iso.
  exists (fmap F (ob_eq_hom p)). apply fct_is_iso. apply ob_eq_hom_iso.
Defined.

Context `{!IsThin D}.

Program Definition skeletal_thin_IsEqF (F : Fct C D) : IsEqF F
  := {|fobj_proper := skeletal_fobj_proper F|}.
Next Obligation. apply thin_eq. Qed.

End FunctorsIntoSkeletal.

(** ** Mapping into a Thin Category

    Any action on arrows with the right endpoints preserves the functor
    laws. Pointwise isomorphisms are automatically natural. *)

(** ** 映入薄范畴

    端点正确的任意箭头作用都满足函子定律。逐点同构自动满足自然性。 *)

Section ThinTarget.
Context {C D : Cat} `{!IsThin D}.

Program Definition ThinF (f : C → D)
    (m : ∀ X Y : C, Hom X Y → Hom (f X) (f Y))
  : Fct C D
  := MakeFct
    {|fobj := f
    ; fmap := m
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros g h E. apply thin_eq. Qed.
Next Obligation. apply thin_eq. Qed.
Next Obligation. apply thin_eq. Qed.

Context {F G : Fct C D}.

Program Definition ThinN (a : ∀ X, Hom (F X) (G X)) : F ⇒ G
  := MakeNat {|nt := a|} {|nat_naturality := _|}.
Next Obligation. apply thin_eq. Qed.

Definition thin_nat_iso (i : ∀ X, F X ≅ G X) : F ≅N G
  := (ThinN (λ X, (i X).1); λ X, (i X).2).

End ThinTarget.

(** Every functor between skeletal thin categories preserves the chosen
    comparisons, so the full hom-setoids of [CatCat] suffice. *)

(** 骨架薄范畴间任意函子均保持选定比较，因而可直接使用 [CatCat] 的
    完整态射广集。 *)

Definition SkeletalThinCatCat : Cat
  := @InducedCat CatCat SkeletalThinCat SkeletalThinCatToCat.
