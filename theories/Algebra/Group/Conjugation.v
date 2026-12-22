From Cats Require Export
  Algebra.Monoid.Conjugation
  Algebra.Group.Category.
From Cats Require Import
  Algebra.Monoid.Action
  Cat.Groupoid.Functor
  Cat.CatCat
  Cat.Functor.Core
  Cat.Natural.

#[local]
Open Scope algebra_scope.

(** * Conjugation of Endomorphism Groups *)

(** * 自态射群的共轭 *)

(** ** Preservation of Inverses

    The two endomorphism monoids may choose inverses independently.
    The groupoid functor law shows that [EndMonoidConjF] preserves
    these inverses. The ambient category need not be a groupoid. *)

(** ** 保持逆元

    两端的自态射幺半群可以独立选取逆元。由群胚函子律可知，
    [EndMonoidConjF] 保持这些逆元。环境范畴不必是群胚。 *)

Lemma end_group_conj_inv {C : Cat}
    {X Y : C} (i : X ≅ Y)
    `{HX : !HasInv (EndMonoid C X)}
    `{HY : !HasInv (EndMonoid C Y)}
    (f : EndMonoid C X)
  : act (EndMonoidConjF i) (inv f)
    ≈S inv (act (EndMonoidConjF i) f).
Proof.
  exact (@gpd_fmap_inv B(GroupOfMonoid (EndMonoid C X) HX)
    B(GroupOfMonoid (EndMonoid C Y) HY)
    _ _
    (EndMonoidConjF i) tt tt f).
Qed.

(** ** Groupoid Endomorphism Family

    In a groupoid, every arrow acts by conjugation. This gives a
    functor into [CatCat], where natural isomorphisms witness the
    functor laws. Each value is a single-object category with
    object type [unit] at [Set]. *)

(** ** 群胚的自态射族

    群胚中的每条箭头都通过共轭作用，因而得到一个到 [CatCat]
    的函子，其函子律由自然同构见证。每个函子值都是单对象范畴，
    对象类型为 [Set] 中的 [unit]。 *)

Section Fam.
Context (C : Cat) `(HC : !IsGpd C).

(** Keep the supplied fixed-category inverse component. Functor laws
    return natural-isomorphism data, so their selected comparison
    maps stay transparent. *)

(** 保留给定固定范畴上的逆组件。函子律返回自然同构数据，
    因此其所选比较映射保持透明。 *)

#[program]
Definition GpdEndMonoidFamF
  : Fct C CatCat
  := MakeFct
    {|fobj X := B(EndMonoid C X)
    ; fmap X Y f := EndMonoidConjF (f; gpd_iso f)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g E.
  exact (end_monoid_conj_eq_iso (f; gpd_iso f) (g; gpd_iso g) E).
Defined.
Next Obligation.
  transitivity (EndMonoidConjF (@iso_refl C X)).
  - apply end_monoid_conj_eq_iso. reflexivity.
  - exact (end_monoid_conj_id_iso X).
Defined.
Next Obligation.
  transitivity (EndMonoidConjF
    (iso_trans (g; gpd_iso g) (f; gpd_iso f))).
  - apply end_monoid_conj_eq_iso. reflexivity.
  - exact (end_monoid_conj_comp_iso
      (g; gpd_iso g) (f; gpd_iso f)).
Defined.

(** The native action reads precisely the inverse
    component supplied by [HC]. *)

(** 原生作用恰读取 [HC] 给出的逆组件。 *)

Lemma gpd_end_monoid_fam_map
    {X Y : C} (f : Hom X Y) (a : Hom X X)
  : act (fmap GpdEndMonoidFamF f) a = f ∘ a ∘ gpd_inv f.
Proof. reflexivity. Qed.

End Fam.
