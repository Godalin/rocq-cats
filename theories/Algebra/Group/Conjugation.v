From Cats Require Export
  Algebra.Monoid.Conjugation
  Algebra.Group.Category.
From Cats Require Import
  Algebra.Monoid.Action
  Cat.Groupoid.Functor
  Cat.Functor.Core.

Local Open Scope algebra_scope.

(** * Conjugation of Endomorphism Groups

    Reuse the same monoid-level conjugation functor. Only the two
    endpoint monoids need chosen inverse components; the entire
    category need not be a groupoid. Preservation of those
    independent inverses follows from the general groupoid-functor
    theorem, without a compatibility field. *)

(** * 自态射群的共轭

    复用同一个幺半群层共轭函子。仅两个端点幺半群需要选定逆组件，
    整个范畴不必为群胚。由一般群胚函子定理得到保持这些独立逆的结论，
    不添加相容性字段。 *)

(** Conjugation preserves independently chosen endpoint inverses in
    specified equality. *)

(** 共轭在指定相等下保持独立选定的端点逆。 *)

Lemma end_group_conjugation_inv {C : Cat}
    {X Y : C} (i : X ≅ Y)
    (HX : HasInverse (EndMonoid C X))
    (HY : HasInverse (EndMonoid C Y))
    (f : EndMonoid C X)
  : act (EndMonoidConjugationF i) (@inv _ _ _ HX f)
    ≈S @inv _ _ _ HY (act (EndMonoidConjugationF i) f).
Proof.
  exact (@gpd_fmap_inv B(GroupOfMonoid (EndMonoid C X) HX)
    B(GroupOfMonoid (EndMonoid C Y) HY)
    (MonoidOneObjCat_IsGpd (GroupOfMonoid (EndMonoid C X) HX))
    (MonoidOneObjCat_IsGpd (GroupOfMonoid (EndMonoid C Y) HY))
    (EndMonoidConjugationF i) tt tt f).
Qed.
