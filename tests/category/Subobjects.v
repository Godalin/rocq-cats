From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.SubobjectIntersection.

(** Two inclusions may have the same endpoints. Each subobject must
    retain its own monomorphism and cancellation witness. *)

Section SelectedInclusions.

Universes o h e l u.
Constraint e < h.
Constraint h < o.
Context {C : Cat@{o h e l u}} {A X : C} (m n : A ↣ X).

Let s := MakeSub A {|sub_mono := m|}.
Let t := MakeSub A {|sub_mono := n|}.

Example first_inclusion : (s : A ↣ X) = m := eq_refl.
Example second_inclusion : (t : Hom A X) = MonoToHom n := eq_refl.
Example selected_cancellation : mor_mono t = mor_mono n := eq_refl.

End SelectedInclusions.

(** The preorder and its category use the supplied arrows even when
    the factorization witnesses are abstract. *)

Section Factors.

Context {C : Cat} {X : C} (i j k : Sub X) (a : i ≲Sub j) (b : j ≲Sub k).

Example chosen_inclusion
  : (ltac:(typeclasses eauto) : HasInclusion X i) = Sub_hasInclusion i
  := eq_refl.

Example monic_factor : (Sub_le_Mono a).1 = a.1 := eq_refl.

Example identity_factor : (@id (SubCat X) i).1 = id[i] := eq_refl.

Example composite_factor
  : (@comp (SubCat X) i j k b a).1 = b.1 ∘ a.1
  := eq_refl.

Example equivalent_domains (H : i ~Sub j)
  : (iso_by_Sub_eq H).1 = (fst H).1
  := eq_refl.

End Factors.
