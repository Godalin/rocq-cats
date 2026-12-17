From Cats Require Import Algebra.Group.Conjugation Cat.Functor.Core Cat.Natural.

Section IndependentSizes.
Universes e h o l.
Constraint e < h, h < l, l < o.
Context (C : Cat@{o h e l l}) (X Y : @Ob C) (i : X ≅ Y).
Definition forward := EndMonoidConjugationF i.
Definition backward := EndMonoidConjugationF (iso_symm i).
Definition unit_comparison := end_monoid_conjugation_unit_iso i.
Definition counit_comparison := end_monoid_conjugation_counit_iso i.
Example selected_arrow (f : Hom X X)
  : @fmap _ _ forward tt tt f = i.1 ∘ f ∘ i.2.1.
Proof. reflexivity. Qed.
Example selected_unit_inverse : (unit_comparison.2 tt).1 = id[X].
Proof. reflexivity. Qed.
Example selected_counit_inverse : (counit_comparison.2 tt).1 = id[Y].
Proof. reflexivity. Qed.
Example actual_rewrite (f g : Hom X X) (H : f ≈ g)
  : @fmap _ _ forward tt tt f ≈ @fmap _ _ forward tt tt g.
Proof. setoid_rewrite H. reflexivity. Qed.
Context (D : Cat@{o e h l l}) (U V : @Ob D) (j : U ≅ V).
Definition reverse_cell_sizes := EndMonoidConjugationF j.
Definition reverse_unit_comparison := end_monoid_conjugation_unit_iso j.
Fail Definition missing_groupoid
  : HasInv (EndMonoid C X)
  := ltac:(typeclasses eauto).

Context (HC HC' : IsGpd C).
Definition group_inverse_preservation (f : @EndGroup C HC X)
  := @end_group_conjugation_inv C X Y i
       (@EndMonoid_HasInv C HC X)
       (@EndMonoid_HasInv C HC' Y) f.
End IndependentSizes.
