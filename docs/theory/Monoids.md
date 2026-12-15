# Three views of a monoid

A multiplication can be a binary operation, a single arrow out of a
product, or composition itself. The same order applies in all three
views. In $g \cdot f$, the arrow $f$ acts first.

| Category | Multiplication and unit | Maps |
| --- | --- | --- |
| [`Monoids`](../../theories/Algebra/Monoid/Morphism.v) | A respectful product and a chosen element of a setoid | Unit- and product-preserving maps, compared pointwise |
| [`MonoidCat SetCat`](../../theories/Cat/Monoidal/Monoid.v) | $m : M \times M \to M$ and $e : 1 \to M$ | Arrows commuting with both operations |
| [`OneObjCat`](../../theories/Cat/OneObject.v) | Composition and identity at a chosen object | Functors, compared by their action on endomorphisms |

```coq
From Cats Require Import
  Algebra.Monoid.Presentation
  Cat.Monoidal.Monoid
  Instance.Set.Core
  Instance.Set.Monoid.

Check set_monoid_equiv : Monoids ≃C MonoidCat SetCat.
Check monoid_one_obj_equiv : Monoids ≃C OneObjCat.
Check monoid_obj_one_obj_equiv : MonoidCat SetCat ≃C OneObjCat.
```

Each equivalence supplies two functors and natural isomorphisms from
both composites to the respective identities. The first two equivalences
also have explicit triangle laws. The third composes them through
`Monoids`.

## Reading the operations

[`SetMonoidObjF`](../../theories/Instance/Set/Monoid.v) uses the
standard terminal object and binary products of `SetCat`. Its inverse
`SetObjMonoidF` reads $e(\mathrm{tt})$ and $m(x,y)$. Both functors keep
the underlying map. The two homomorphism diagrams reduce to the usual
equations by evaluation on the singleton and on pairs. The round-trip
comparisons use identity maps, so no equality of law witnesses is needed.

[`MonoidOneObjF`](../../theories/Algebra/Monoid/Presentation.v) sends
$M$ to a category whose object type is literally `unit`. In the other
direction, `OneObjMonoidF` takes the endomorphism monoid of the chosen
object. A general `OneObj` supplies a point $s$ and an object path
$X = s$ for every $X$. These paths align both endpoints of each arrow.
Their uniqueness follows from the contraction. Merely knowing that
every object is isomorphic to $s$ would leave a choice of transport.

## Why the comparison at the point matters

For functors between literal one-object categories a natural isomorphism
can have any invertible component $a$ satisfying
$a \cdot F(x) \approx G(x) \cdot a$. Thus it can relate different
homomorphisms. For example, conjugating Boolean endomorphisms by negation
sends the constant-false map to the constant-true map.

`one_fct_eq_iso` characterizes equality by a natural isomorphism whose
component at the chosen object agrees with the transported identity.
For `B(M)` this fixes $a$ to the unit up to the specified equality.
`OneObjForgetF` passes to ordinary natural isomorphism in `CatCat`.

The [regression examples](../../tests/algebra/MonoidViews.v) check
conjugation, the order of composition and computation on maps. They also
instantiate the comparison with the carrier strictly above and strictly
below the equality-witness universe. The shorthand `B(M)` uses the
smallest object universe, `Set`. The comparison uses the underlying
[`Algebra.Monoid.Category.MonoidCat`](../../theories/Algebra/Monoid/Category.v)
at an independent object level, still with object type `unit`.
