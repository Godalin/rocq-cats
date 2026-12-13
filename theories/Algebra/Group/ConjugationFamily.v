From Cats Require Export Algebra.Monoid.ConjugationComposition.
From Cats Require Import Cat.Core Cat.Groupoid.Core Cat.CatCat
  Cat.Functor.Core Cat.Natural.

(** * A Category-Valued Family of Endomorphisms

    A groupoid's selected inverses let each arrow act by the existing
    conjugation functor. Equality in [CatCat] is natural isomorphism; this
    packages the one-dimensional family, not a full pseudofunctor. Its target
    contains single-object categories with object carrier [unit] at [Set],
    not categories with arbitrary object bounds. *)

(** * 自态射的范畴值族

    群胚的选定逆使每条态射通过已有共轭函子作用。[CatCat] 中的相等为自然同构；
    此处装配一维范畴值族，而非完整伪函子。目标中的范畴以 [Set] 中的 [unit]
    为对象载体，并非具有任意对象界的范畴。 *)

Section Family.

(** Keep the supplied fixed-category inverse component. Functor laws return
    natural-isomorphism data, so their selected comparison maps stay transparent. *)

(** 保留给定固定范畴上的逆组件。函子律返回自然同构数据，因此其所选比较映射
    保持透明。 *)

Program Definition GpdEndMonoidFamilyF (C : Cat) (HC : IsGpd C)
  : Fct C CatCat
  := MakeFct
    {|fobj X := B(EndMonoid C X)
    ; fmap X Y f := EndMonoidConjugationF (f; @gpd_iso C HC X Y f)
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros f g E.
  exact (end_monoid_conjugation_eq_iso (f; @gpd_iso C HC X Y f)
    (g; @gpd_iso C HC X Y g) E).
Defined.
Next Obligation.
  transitivity (EndMonoidConjugationF (@iso_refl C X)).
  - apply end_monoid_conjugation_eq_iso. reflexivity.
  - exact (end_monoid_conjugation_id_iso X).
Defined.
Next Obligation.
  transitivity (EndMonoidConjugationF
    (iso_trans (g; @gpd_iso C HC X Y g) (f; @gpd_iso C HC Y Z f))).
  - apply end_monoid_conjugation_eq_iso. reflexivity.
  - exact (end_monoid_conjugation_comp_iso
      (g; @gpd_iso C HC X Y g) (f; @gpd_iso C HC Y Z f)).
Defined.

(** The native action reads precisely the inverse component supplied by [HC]. *)

(** 原生作用恰读取 [HC] 给出的逆组件。 *)

Lemma gpd_end_monoid_family_map (C : Cat) (HC : IsGpd C)
    {X Y : C} (f : Hom X Y) (a : Hom X X)
  : @fmap _ _ (@fmap _ _ (GpdEndMonoidFamilyF C HC) X Y f) tt tt a =
      f ∘ a ∘ @gpd_inv C HC X Y f.
Proof. reflexivity. Qed.

End Family.
