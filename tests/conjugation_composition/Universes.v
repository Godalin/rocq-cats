From Cats Require Import Algebra.Monoid.ConjugationComposition
  Cat.Core Cat.Functor.Core Cat.Natural.

Section IndependentSizes.
Universes e h o l.
Constraint e < h, h < l, l < o.
Context (C : Cat@{o h e l l}) (W X Y Z : C)
  (i : W ≅ X) (j : X ≅ Y) (k : Y ≅ Z).
Definition composite := end_monoid_conjugation_comp_iso i j.
Definition identity := end_monoid_conjugation_id_iso W.
Definition association := end_monoid_conjugation_assoc_coherence i j k.
Definition left_unit := end_monoid_conjugation_id_l_coherence i.
Definition right_unit := end_monoid_conjugation_id_r_coherence i.
Example selected_inverse : (composite.2 tt).1 = id[Y].
Proof. reflexivity. Qed.
Example selected_id_inverse : (identity.2 tt).1 = id[W].
Proof. reflexivity. Qed.
Example actual_rewrite (f g : Hom W W) (E : f ≈ g)
  : @fmap _ _ (EndMonoidConjugationF (iso_trans i j)) tt tt f ≈
      @fmap _ _ (EndMonoidConjugationF j) tt tt
        (@fmap _ _ (EndMonoidConjugationF i) tt tt g).
Proof. setoid_rewrite E. apply end_monoid_conjugation_comp. Qed.
Context (i' : W ≅ X) (E : i.1 ≈ i'.1).
Definition independent_choices := end_monoid_conjugation_eq_iso i i' E.
Example choice_inverse_is_identity : (independent_choices.2 tt).1 = id[X].
Proof. reflexivity. Qed.
Context (D : Cat@{o e h l l}) (A B K L : D)
  (a : A ≅ B) (b : B ≅ K) (c : K ≅ L).
Definition reverse_sizes := end_monoid_conjugation_comp_iso a b.
Definition reverse_association := end_monoid_conjugation_assoc_coherence a b c.
Definition reverse_left_unit := end_monoid_conjugation_id_l_coherence a.
Definition reverse_right_unit := end_monoid_conjugation_id_r_coherence a.
End IndependentSizes.
