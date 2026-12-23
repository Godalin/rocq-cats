# Three views of a monoid

A multiplication can be a binary operation, a single arrow out of a
product, or composition itself. The same order applies in all three
views. In $g \cdot f$, the arrow $f$ acts first.

| Category | Multiplication and unit | Maps |
| --- | --- | --- |
| [`MonoidCat`](../../theories/Algebra/Monoid/Category.v) | A respectful product and a chosen element of a setoid | Unit- and product-preserving maps, compared pointwise |
| [`MonoidObjCat SetCat`](../../theories/Cat/Monoidal/Monoid.v) | $m : M \times M \to M$ and $e : 1 \to M$ | Arrows commuting with both operations |
| [`OneObjCat`](../../theories/Cat/OneObject.v) | Composition and identity at a chosen object | Functors, compared by their action on endomorphisms |

```coq
From Cats Require Import
  Algebra.Monoid.Presentation
  Cat.Monoidal.Monoid.
From Cats.Set.Category Require Import
  Core
  Monoid.

Check set_monoid_equiv : MonoidCat ≃C MonoidObjCat SetCat.
Check monoid_one_obj_equiv : MonoidCat ≃C OneObjCat.
Check monoid_obj_one_obj_equiv : MonoidObjCat SetCat ≃C OneObjCat.
```

Each equivalence supplies two functors and natural isomorphisms from
both composites to the respective identities. The first two equivalences
also have explicit triangle laws. The third composes them through
`MonoidCat`.

## Reading the operations

[`SetMonoidObjF`](../../theories/Set/Category/Monoid.v) uses the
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
[`MonoidOneObjCat M`](../../theories/Algebra/Monoid/Category.v)
at an independent object level, still with object type `unit`.

## Forgetting structure

A [magma map](../../theories/Algebra/Magma/Morphism.v) preserves one
binary operation. Associativity and commutativity add no requirements
on maps. A [monoid map](../../theories/Algebra/Monoid/Morphism.v) also
preserves the unit. Both witnesses belong to the same setoid map,
so `f.1` always gives the underlying map.

| Forgetful functor | Source | Target | Fully faithful |
| --- | --- | --- | --- |
| `MagmaForgetF` | `MagmaCat` | `SetCat` | No |
| `SemigroupForgetF` | `SemigroupCat` | `MagmaCat` | Yes |
| `CommMagmaForgetF` | `CommMagmaCat` | `MagmaCat` | Yes |
| `MonoidToSemigroupF` | `MonoidCat` | `SemigroupCat` | No |
| `CommMonoidForgetF` | `CommMonoidCat` | `MonoidCat` | Yes |
| `CommMonoidToCommMagmaF` | `CommMonoidCat` | `CommMagmaCat` | No |
| `GroupForgetF` | `GroupCat` | `MonoidCat` | Yes |
| `AbGroupForgetF` | `AbGroupCat` | `GroupCat` | Yes |
| `AbGroupToCommMonoidF` | `AbGroupCat` | `CommMonoidCat` | Yes |

All nine functors are faithful. The [Boolean examples](../../tests/algebra/Forgetful.v)
show where fullness fails. For conjunction, the constant false map
preserves multiplication but sends the unit to false. For xor, the
constant true map fails even to preserve multiplication.

When the target is a group, cancellation in $f(1)f(1) = f(1)$ forces
$f(1) = 1$. Thus the composite from groups to semigroups is fully
faithful. Its chosen preimage keeps the original map. The same argument
shows that an [additive map](../../theories/Algebra/Group/Morphism.v)
between abelian groups preserves zero.

The two paths from commutative monoids to magmas agree up to the
identity-component natural isomorphism `comm_monoid_forget_iso`.
The analogous comparison from abelian groups to monoids is
[`ab_group_forget_iso`](../../theories/Algebra/Group/Category.v).

## Words, actions and automata

The [free monoid](../../theories/Set/Category/Word.v) on a setoid $A$
uses the same countable sum of finite powers as
[Writer](../../theories/Set/Computational/Writer.v). Each representative
contains a length and a tuple of letters. The sum and its product
mediators use a common universe bound for the carrier and its equality.
This bound can lie strictly above `Set`.

`FreeMonoidAdj` expresses the correspondence
$\mathrm{MonoidCat}(A^*,M) \cong \mathrm{SetCat}(A,U M)$.
The unit `letter_resp` inserts a single letter. In the other direction,
`extend_letters` folds a word using the given interpretation of letters
and the multiplication in $M$. The general free-object construction
supplies functoriality and the adjunction.

### From terms to simultaneous substitution

The [term monoid](../../theories/Algebra/Monoid/Terms.v) keeps
parentheses and explicit units. Its equality is generated by the
alphabet equality, associativity and the two unit laws, with replacement
inside either factor. `TermMonoidIso` identifies it with the free monoid.
In particular, `term_word_complete` says that two terms admit an
equational derivation exactly when they read out to equal words.

In the [Lawvere theory](../../theories/Algebra/Monoid/Lawvere.v),
an arrow $m \to n$ is an $n$-tuple of words in $m$ variables.
For $f : m \to n$ and $g : n \to p$, the $i$-th output of
$g \circ f$ replaces every letter $j$ in $g_i$ by $f_j$.
`monoid_theory_comp` identifies this operation with the free monoid
extension. On list representatives, `word_bind_list` computes it by
`flat_map`. The [computation test](../../tests/algebra/FreeMonoid.v)
substitutes $x \mapsto ab$ and $y \mapsto \varepsilon$ into $xyx$,
giving $abab$.

The direction of the arrows comes from taking the opposite of the
Kleisli category and restricting to finite arities. For any monad on
setoids, `ArityTheoryPower` exhibits $n$ as the $n$-fold power of $1$,
including the terminal object at $n=0$. For the word monad, the unit
gives the singleton projections and multiplication concatenates words.

### Actions and automata

An [action](../../theories/Algebra/Monoid/Action.v) on an object $X$
of $C$ is a functor $B(M) \to C$ taking the sole object to $X$.
`action_map` reads its homomorphism into the endomorphism monoid.
An equivariant map gives a natural transformation, determined by the
component at the sole object. For a free monoid, `equivariant_letters`
reduces this condition to one square per letter.

A [word automaton](../../theories/Set/Computational/Automaton.v) uses
endomorphisms in the opposite category. This makes the run a right
action, so $\mathrm{run}(vw,q) = \mathrm{run}(w,\mathrm{run}(v,q))$.
A simulation preserves the output on every word if it preserves the
start state, letter transitions and observations. For example, the
second projection from a two-letter shift register to a one-letter
register satisfies these conditions. The [tests](../../tests/algebra/FreeMonoid.v)
run both orders of two distinct Boolean letters to check the convention.

## Restricting the comparisons to groups

Adding chosen inverses changes the objects in each presentation. All
three forgetful functors are fully faithful, so each group category
uses the hom-setoids and composition of its monoid category.

| Category | Additional data | Forgetful functor |
| --- | --- | --- |
| [`GroupCat`](../../theories/Algebra/Group/Category.v) | An inverse operation with the two inverse laws | `GroupForgetF` |
| [`GroupObjCat C`](../../theories/Cat/Monoidal/Group.v) | An inverse arrow satisfying two diagrams for the chosen finite products | `GroupObjForgetF C` |
| [`OneObjGpdCat`](../../theories/Cat/OneObject.v) | An inverse for every arrow of the same strict one-object category | `OneObjGpdForgetF` |

```coq
From Cats.Set.Category Require Import
  Core
  Group.

Check set_group_equiv : GroupCat ≃C GroupObjCat SetCat.
Check group_one_obj_equiv : GroupCat ≃C OneObjGpdCat.
Check group_obj_one_obj_equiv : GroupObjCat SetCat ≃C OneObjGpdCat.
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
and the [setoid comparison](../../theories/Set/Category/Group.v) reuse
the monoid round trips and triangle laws. The [regressions](../../tests/algebra/GroupViews.v)
follow two different choices of inverse on the same monoid, including
their Type-valued law witnesses. They also compute the round trip of a
nonidentity homomorphism and check both strict universe orders.

The two functors and their round-trip isomorphisms allow the groupoid
object level to exceed the bound on group laws. The functor hom-setoids
then need a larger carrier level. Packaging the comparison as `≃C`
in `CatCat` requires a common ambient size for the two categories.
Choose that bound large enough to contain the functors.

## Rings and modules

What happens when the arrows can be added? A
[preadditive category](../../theories/Cat/Preadditive.v) equips each
hom-setoid with an abelian group and requires composition to distribute
over addition in both arguments. At any object $X$, this makes
$\mathrm{End}(X)$ a ring with product $g \cdot f = g \circ f$.
Postcomposition makes $\mathrm{Hom}(W,X)$ a left module over that ring.

A [ring](../../theories/Algebra/Ring/Preadditive.v) gives the converse
construction on the category with sole object $\mathrm{tt}$. Its addition
is the original ring addition. The comparison uses the same chosen object,
contraction and equality of functors as for monoids. It restricts the
arrows to unital ring homomorphisms on one side and additive functors
on the other. Commutativity of multiplication is an additional law.

For a fixed ring $R$, a [left module](../../theories/Algebra/Linear/Core.v)
is an additive group $V$ with a scalar action. Its
[representation](../../theories/Algebra/Linear/Presentation.v) sends
$\mathrm{tt}$ to $V$ and $a$ to the additive map $x \mapsto a \cdot x$.
The two distributive laws have different roles.

- $a \cdot (x+y) = a \cdot x + a \cdot y$ makes each arrow additive.
- $(a+b) \cdot x = a \cdot x + b \cdot x$ makes the functor additive.

A natural transformation has one component, an additive map. Naturality
at $a$ says exactly that this map commutes with scaling by $a$. In
both comparisons the two round trips are naturally isomorphic to the
identities and satisfy the triangle laws.

```coq
From Cats Require Import
  Algebra.Linear.Presentation
  Algebra.Linear.Product.

Check ring_one_obj_equiv : RingCat ≃C OneObjPreadditiveCat.
Check module_representation_equiv
  : ∀ R : Ring, ModuleCat R ≃C RepresentationCat R.
Check plane_noncomm.
```

The [plane](../../theories/Algebra/Linear/Product.v) gives a test of the
multiplication order. Let $p(x,y)=(x,x)$ and $q(x,y)=(y,y)$. Then
$(p \cdot q)(1,0)=(0,0)$ while $(q \cdot p)(1,0)=(1,1)$.
The [computation test](../../tests/algebra/Linear.v) uses the two-element
field. The proof works over every field.
