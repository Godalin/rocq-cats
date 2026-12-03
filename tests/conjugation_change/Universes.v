From Cats Require Import Algebra.Monoid.ConjugationChange Cat.Core Cat.Functor.Core Cat.Natural.

Section IndependentSizes.
Universes e h o l.
Constraint e < h, h < l, l < o.
Context (C : Cat@{o h e l l}) (X Y : C) (i j k : X ≅ Y).
Definition Change := end_monoid_conjugation_change_iso i j.
Example native_forward : Change.1 tt = j.1 ∘ i.2.1.
Proof. reflexivity. Qed.
Example native_reverse : (Change.2 tt).1 = i.1 ∘ j.2.1.
Proof. reflexivity. Qed.
Definition identity_coherence := end_monoid_conjugation_change_id i.
Definition composition_coherence := end_monoid_conjugation_change_comp i j k.
Example coherence_rewrites (f : Hom Y Y)
  : f ∘ (EndMonoidConjugationChangeN j k tt ∘ EndMonoidConjugationChangeN i j tt) ≈
      f ∘ EndMonoidConjugationChangeN i k tt.
Proof. setoid_rewrite (end_monoid_conjugation_change_comp i j k tt). reflexivity. Qed.
Context (i' : X ≅ Y) (E : i.1 ≈ i'.1).
Definition independent_choice_compatibility := end_monoid_conjugation_change_eq i i' E.
Context (D : Cat@{o e h l l}) (U V : D) (a b c : U ≅ V).
Definition ReverseSizes := end_monoid_conjugation_change_iso a b.
Definition reverse_composition := end_monoid_conjugation_change_comp a b c.
End IndependentSizes.
