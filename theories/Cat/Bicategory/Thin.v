From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CatCat.
From Cats Require Import
  Cat.Bicategory.Strict
  Cat.Bicategory.Homotopy.
From Cats.Set.Category Require Import Groupoid.

(** * A Locally Thin Bicategory from a Category

    Keep the objects and morphisms of [C] as 0-cells and 1-cells. A 2-cell is
    a witness of [HomEq]; parallel 2-cells are always equivalent. Thus proof
    witnesses are retained without requiring them to be equal. *)

(** * 由范畴构造局部薄的双范畴

    [C] 的对象和态射分别作为零胞和一胞，二胞是 [HomEq] 见证，平行二胞总是等价。
    保留证明见证而不要求其原生相等。 *)

Section ThinModel.
Context (C : Cat).

(** The equality groupoid of a hom-set supplies the hom-category. *)

(** Hom 广集的相等群胚给出 Hom 范畴。 *)

Definition ThinHomCat (X Y : C)
  : Cat
  := EqGpd (HomSet X Y).

(** An invertible 2-cell retains exactly the original arrow equivalence. *)

(** 可逆二胞恰好保留原范畴的箭头相等。 *)

Definition thin_hom_iso_eq {X Y : C} (f g : Hom X Y)
  : f ≅[ThinHomCat X Y] g ↔ f ≈ g.
Proof.
  split.
  - intros H. exact H.1.
  - intros p. exact (gpd_arrow_iso (C := ThinHomCat X Y) p).
Defined.

(** Horizontal composition of hom-equality witnesses as a hom-category
    functor. *)

(** 将 Hom 相等见证的水平复合组织为 Hom 范畴函子。 *)

Program Definition thin_horizontalF (X Y Z : C)
  : Fct (ThinHomCat Y Z ×C ThinHomCat X Y) (ThinHomCat X Z)
  := MakeFct
    {|fobj p := fst p ∘ snd p
    ; fmap u v α := comp_proper _ _ (fst α) _ _ (snd α)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros α β H. exact tt. Qed.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.

(** Turn morphism equality into the two-cells of a locally thin bicategory. *)

(** 将态射相等作为局部薄双范畴的二胞。 *)

Program Definition ThinBicat
  : Bicat
  := MakeBicat C
    {|HomCat := ThinHomCat|}
    {|comp1F := thin_horizontalF|}
    {|associator W X Y Z h g f := comp_assoc h g f|}
    {|id1 X := id[X]
    ; unitor_l X Y f := comp_id_l f
    ; unitor_r X Y f := comp_id_r f
    |}
    {|bicat_triangle := _|}.
Next Obligation. apply (gpd_iso (C := ThinHomCat W Z)). Defined.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.
Next Obligation. apply (gpd_iso (C := ThinHomCat X Y)). Defined.
Next Obligation. apply (gpd_iso (C := ThinHomCat X Y)). Defined.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.

(** The specified strict 1-cell equality is precisely the original [HomEq].
    Its comparison 2-cell is the witness itself. *)

(** 指定的严格一胞相等就是原来的 [HomEq]，比较二胞就是该见证。 *)

Program Definition ThinStrictTwoCat
  : StrictTwoCat
  := StrictTwoCatOfBicat ThinBicat
    {|hom_hasObEq X Y := EqGpd_HasObEq (HomSet X Y)|}
    {|comp1_proper X Y Z := comp_proper
    ; comp1_id_l X Y f := comp_id_l f
    ; comp1_id_r X Y f := comp_id_r f
    ; comp1_assoc W X Y Z h g f := comp_assoc h g f
    |}.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.

(** ** Recovering the Original Category

    The two comparison functors act identically on objects and arrows.
    They translate between isomorphisms in the hom-categories and the
    original hom-set equalities. *)

(** ** 恢复原范畴

    两个比较函子在对象与箭头上均为恒等，在 Hom 范畴的同构与原 Hom 广集的
    相等之间转换。 *)

(** Recover an original-category arrow from the thin homotopy category. *)

(** 从薄同伦范畴恢复原范畴箭头。 *)

Program Definition FromThinHomotopyF
  : Fct (BicatHomotopyCat ThinBicat) C
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := f
    ; isFct :=
      {|fmap_proper X Y f g := fst (thin_hom_iso_eq f g)
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** View an original-category arrow in its thin homotopy category. *)

(** 将原范畴箭头视为薄同伦范畴的箭头。 *)

Program Definition ToThinHomotopyF
  : Fct C (BicatHomotopyCat ThinBicat)
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := f
    ; isFct :=
      {|fmap_proper X Y f g := snd (thin_hom_iso_eq f g)
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** The thin bicategory's homotopy category is equivalent to the original
    category. *)

(** 薄双范畴的同伦范畴等价于原范畴。 *)

Definition thin_bicat_homotopy_equiv
  : BicatHomotopyCat ThinBicat ≃C C.
Proof.
  exists FromThinHomotopyF, ToThinHomotopyF. split.
  all: unshelve refine (MakeNat {|nt := _|} {|nat_naturality := _|}; _);
    [exact (λ X, id[X]) | | exact (nat_id_iso IdF)].
  all: intros X Y f; transitivity f;
    [apply comp_id_l | symmetry; apply comp_id_r].
Defined.

End ThinModel.

Arguments thin_hom_iso_eq {_ _ _} _ _.
