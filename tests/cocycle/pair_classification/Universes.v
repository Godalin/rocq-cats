From Cats Require Import Instance.Bool.CocyclePairClassification
  Cat.Core Cat.Functor.Core.
Section Targets.
Universes e h l.
Constraint e < h, h < l.
Context (N : Monoid@{h e l}) (F G : Fct B(BoolPairMonoid) B(N)).
Definition large_carrier_basis := bool_pair_coefficient_basis F G.
Context (N' : Monoid@{e h l}) (F' G' : Fct B(BoolPairMonoid) B(N')).
Definition large_equality_basis := bool_pair_coefficient_basis F' G'.
End Targets.
