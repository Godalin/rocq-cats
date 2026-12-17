From Cats Require Export
  Algebra.Monoid.Core
  Cat.Core.
From Cats.Set Require Import
  Subset.

Local Open Scope algebra_scope.

(** * Homomorphisms of Setoid Monoids

    A homomorphism preserves the selected unit and the ordered product.
    Equality compares only the values of the underlying respectful map. *)

(** * 广集幺半群的同态

    同态保持指定单位元以及有序乘积。相等只比较底层保相等映射的取值。 *)

Definition is_monoid_map (M N : Monoid) (f : M →r N)
  := f 1 ≈S 1 ∧ ∀ x y, f (x ⋅ y) ≈S f x ⋅ f y.

Global Instance is_monoid_map_proper (M N : Monoid)
  : Proper (carrier_equiv (M →S N) ==> iffT) (is_monoid_map M N).
Proof.
  intros f g E. split; intros [Hu Hm]; split.
  - rewrite <- (E 1). exact Hu.
  - intros x y. rewrite <- (E (x ⋅ y)), <- (E x), <- (E y). apply Hm.
  - rewrite (E 1). exact Hu.
  - intros x y. rewrite (E (x ⋅ y)), (E x), (E y). apply Hm.
Qed.

Definition MonoidMapS (M N : Monoid) : SetC
  := SubsetS (M →S N) (is_monoid_map M N).

(** Identity and composition use the original maps on setoids. *)

(** 恒等和复合沿用广集上的映射。 *)

Program Definition monoid_map_id (M : Monoid) : MonoidMapS M M
  := (id_resp; _).
Next Obligation. split; [| intros x y]; reflexivity. Qed.

Program Definition monoid_map_comp {M N P : Monoid}
    (g : MonoidMapS N P) (f : MonoidMapS M N)
  : MonoidMapS M P
  := (g.1 ∘r f.1; _).
Next Obligation.
  destruct g as [g [Gu Gm]], f as [f [Fu Fm]]. split.
  - transitivity (g 1); [apply (@func_proper _ _ g); exact Fu | exact Gu].
  - intros x y. transitivity (g (f x ⋅ f y)).
    + apply (@func_proper _ _ g). apply Fm.
    + apply Gm.
Qed.

(** The category retains multiplication and unit witnesses in its
    objects and the preservation evidence in each hom-set. *)

(** 对象保留乘法及单位元的见证，各 Hom 广集保留同态的保持性证据。 *)

Program Definition MonoidCat : Cat
  := MakeCat Monoid
    {|CatHomSet := MonoidMapS
    ; cat_id := monoid_map_id
    ; cat_comp _ _ _ := monoid_map_comp
    |}.
Next Obligation.
  intros [g Hg] [g' Hg'] Eg [f Hf] [f' Hf'] Ef x.
  transitivity (g (f' x)).
  - apply (@func_proper _ _ g). apply Ef.
  - apply Eg.
Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
