From Cats Require Import
  Cat.Core
  Cat.Functor.Core.

(** * Slice Categories

    Commuting triangles use [HomEq]. Their witnesses are retained as data,
    while morphism equivalence compares only the underlying arrows. *)

(** * 切片范畴

    交换三角形使用 [HomEq] 并保留见证；态射相等只比较底层箭头。 *)

Record SliceOb (C : Cat) (X : C)
  :=
  { slice_dom : C
  ; slice_arrow : Hom slice_dom X
  }.

Arguments slice_dom {_ _} _.
Arguments slice_arrow {_ _} _.

(** A map of domains commutes with the two arrows to the base. *)

(** 定义域之间的映射与指向基底的两条箭头交换。 *)

Minks.Mixin IsSliceHom {C : Cat} {X : C} (A B : SliceOb C X)
    (f : Hom (slice_dom A) (slice_dom B))
  :=
  { slice_comm : slice_arrow B ∘ f ≈ slice_arrow A
  }.

(** A slice morphism coerces to the same map of domains. *)

(** 切片态射可强制转换为原来的定义域映射。 *)

Minks.Struct SliceHom {C : Cat} {X : C} (A B : SliceOb C X)
  over sliceMap : @Hom C (slice_dom A) (slice_dom B)
  with  isSliceHom as isSliceHom : IsSliceHom [C, X, A, B, sliceMap].

Arguments MakeSliceHom {_ _ _ _} _ _.
Arguments SliceHomToHom {_ _ _ _} _.
Arguments isSliceHom {_ _ _ _} _.
Arguments slice_comm {_ _ _ _ _} _.

Coercion isSliceHom : SliceHom >-> IsSliceHom.

(** The identity slice arrow, retaining its triangle witness. *)

(** 保留三角形见证的恒等切片箭头。 *)

Program Definition slice_id {C : Cat} {X : C} (A : SliceOb C X)
  : SliceHom A A
  := MakeSliceHom id {|slice_comm := _|}.
Next Obligation. apply comp_id_r. Qed.

(** Compose slice arrows and their commuting triangles. *)

(** 复合切片箭头及其交换三角形。 *)

Program Definition slice_comp {C : Cat} {X : C} {A B D : SliceOb C X}
    (g : SliceHom B D) (f : SliceHom A B)
  : SliceHom A D
  := MakeSliceHom (g ∘ f) {|slice_comm := _|}.
Next Obligation.
  rewrite <- comp_assoc, (slice_comm g). exact (slice_comm f).
Qed.

Infix "∘/C" := slice_comp
  (at level 40, left associativity)
  : cat_scope.

(** The category of arrows into a fixed object, with commuting triangles. *)

(** 指向固定对象的箭头及其交换三角形组成的范畴。 *)

Program Definition Slice (C : Cat) (X : C)
  : Cat
  := MakeCat (SliceOb C X)
    {|CatHomSet A B :=
      {|carrier := SliceHom A B
      ; carrier_equiv f g := SliceHomToHom f ≈ SliceHomToHom g
      |}
    ; cat_id := slice_id
    ; cat_comp A B D := slice_comp
    |}.
Next Obligation.
  split.
  - intros f. reflexivity.
  - intros f g H. symmetry. exact H.
  - intros f g h Hfg Hgh. transitivity (SliceHomToHom g); assumption.
Qed.
Next Obligation. intros g g' Hg f f' Hf. now apply comp_proper. Qed.
Next Obligation. apply comp_id_r. Qed.
Next Obligation. apply comp_id_l. Qed.
Next Obligation. apply comp_assoc. Qed.

Notation "C '/C' X" := (Slice C X)
  (at level 40, no associativity)
  : cat_scope.

(** Forget a slice object to its domain and a slice map to its underlying
    arrow. *)

(** 将切片对象忘却为定义域，将切片映射忘却为底层箭头。 *)

Program Definition SliceDomF (C : Cat) (X : C)
  : Fct (C /C X) C
  := MakeFct
    {|fobj := slice_dom
    ; fmap A B := SliceHomToHom
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
