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

## Restricting the comparisons to groups

Adding chosen inverses changes the objects in each presentation. All
three forgetful functors are fully faithful, so each group category
uses the hom-setoids and composition of its monoid category.

| Category | Additional data | Forgetful functor |
| --- | --- | --- |
| [`Groups`](../../theories/Algebra/Group/Morphism.v) | An inverse operation with the two inverse laws | `GroupForgetF` |
| [`GroupCat C`](../../theories/Cat/Monoidal/Group.v) | An inverse arrow satisfying two diagrams for the chosen finite products | `GroupObjForgetF C` |
| [`OneObjGpdCat`](../../theories/Cat/OneObject.v) | An inverse for every arrow of the same strict one-object category | `OneObjGpdForgetF` |

```coq
From Cats Require Import Instance.Set.Core Instance.Set.Group.

Check set_group_equiv : Groups ≃C GroupCat SetCat.
Check group_one_obj_equiv : Groups ≃C OneObjGpdCat.
Check group_obj_one_obj_equiv : GroupCat SetCat ≃C OneObjGpdCat.
```

For an internal group $A$, multiplication $m$, unit $e$ and inverse $i$
satisfy

$$
m \circ \langle i, \mathrm{id} \rangle
\approx e \circ {!}
\approx m \circ \langle \mathrm{id}, i \rangle.
$$

Why does every internal monoid homomorphism preserve $i$? At any
object $X$, the generalized elements $X \to A$ form a group
(`ElementGroup X A`). Postcomposition by a homomorphism gives a monoid
map between these groups. By uniqueness of inverses, this map preserves
inversion. Taking $X=A$ and evaluating at the identity arrow proves
`group_obj_hom_inv`. This works even when global elements do not
distinguish arrows.

The [one-object comparison](../../theories/Algebra/Group/Presentation.v)
and the [setoid comparison](../../theories/Instance/Set/Group.v) reuse
the monoid round trips and triangle laws. The [regressions](../../tests/algebra/GroupViews.v)
follow two different choices of inverse on the same monoid, including
their Type-valued law witnesses. They also compute the round trip of a
nonidentity homomorphism and check both strict universe orders.

The two functors and their round-trip isomorphisms allow the groupoid
object level to exceed the bound on group laws. The functor hom-setoids
then need a larger carrier level. Packaging the comparison as `≃C`
in `CatCat` requires a common ambient size for the two categories.
Choose that bound large enough to contain the functors.
