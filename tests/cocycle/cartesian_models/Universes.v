From Cats.Set.Simplicial Require Import Cocycle.Category.
From Cats Require Import
  Cat.Terminal
  Cat.Product.Core.

Section IndependentSizes.
Universes e h o l u p.
Constraint e < h, h < o, o < l, l < u, u < p.
Definition low_cart := CocycleModelCart@{h e l u o _ _ _ _ _ _ _ _ _ _ _ _}.
Definition high_cart := CocycleModelCart@{e h l u p _ _ _ _ _ _ _ _ _ _ _ _}.
Definition low_terminal := CocycleModel_HasTerminal@{h e l u o _ _ _ _ _ _ _ _ _ _ _ _}.
Definition high_product := CocycleModel_HasProduct@{e h l u p _ _ _ _ _ _ _ _ _ _ _ _}.
Context (M N : Monoid@{e h l}).
Definition ambient_product_preserved
  := cocycle_model_inclusion_product@{e h l u p _ _ _ _ _ _ _ _ _ _ _ _} M N.
End IndependentSizes.

Fail Definition no_default_products : HasProduct CocycleModelCat
  := ltac:(typeclasses eauto).
Fail Definition no_default_terminal : HasTerminal CocycleModelCat
  := ltac:(typeclasses eauto).
