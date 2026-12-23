From Cats.Set.Simplicial Require Import Cocycle.AutomorphismFamily.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.

Section GroupoidSizes.
Universes e h o l.
Constraint e < h, h < l, l < o.
Context (C : Cat@{o h e l l}) (HC HC' : IsGpd C)
  (X Y : C) (f g : Hom X Y) (E : f ≈ g).
Definition Fam := GpdEndMonoidFamF C HC.
Definition Alternative := GpdEndMonoidFamF C HC'.
Definition ChosenComparison := @fmap_proper _ _ _ _ (isFct Fam) X Y f g E.
Example chosen_comparison_inverse : (ChosenComparison.2 tt).1 = id[Y].
Proof. reflexivity. Qed.
Example native_inverse (a : Hom X X)
  : @fmap _ _ (@fmap _ _ Fam X Y f) tt tt a = f ∘ a ∘ @gpd_inv C HC X Y f.
Proof. apply gpd_end_monoid_fam_map. Qed.
Example other_selected_inverse (a : Hom X X)
  : @fmap _ _ (@fmap _ _ Alternative X Y f) tt tt a = f ∘ a ∘ @gpd_inv C HC' X Y f.
Proof. apply gpd_end_monoid_fam_map. Qed.
Context (D : Cat@{o e h l l}) (HD : IsGpd D).
Definition ReverseSizes := GpdEndMonoidFamF D HD.
End GroupoidSizes.

Section NativeCells.
Universes h e l u p.
Constraint e < h, h < l, l < u, u < p.
Definition NativeCellFam := CocycleAutFamF@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.
Context (M : Monoid@{h e l}).
Definition NativeCellAction : Fct (NativeCellFam M) SetCat@{h e _ _} := CocycleAutActionF M.
End NativeCells.

Section NativeEqualities.
Universes h e l p u.
Constraint h < e, e < l, l < p, p < u.
Definition NativeEqualityFam := CocycleAutFamF@{h e l u p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.
Context (M : Monoid@{h e l}).
Definition NativeEqualityAction : Fct (NativeEqualityFam M) SetCat@{h e _ _} := CocycleAutActionF M.
End NativeEqualities.
