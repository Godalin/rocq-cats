# Computational effects

Two computations can take the same input without using each other's
results. Does it matter which one runs first? Reading the same environment
twice gives the same answers in either order. Writing two different
states leaves the last one in place. The library expresses this distinction
using ordered pairing, the product swap and tensor interchange.

## Choosing a structure

| What the client needs | Interface | Base |
| --- | --- | --- |
| Combine two effects in a fixed order | [Applicative](../../theories/Cat/Applicative/Core.v) | Chosen finite products |
| Choose the next computation from a result | [Monad](../../theories/Cat/Monad/Core.v) | A category |
| Carry an ordinary context through a monadic computation | [StrongMonad](../../theories/Cat/Monad/Strength.v) | A monoidal category |
| Lift pure maps and carry a context through computations in another category | [Arrow](../../theories/Cat/Computational/Arrow/Core.v) | Monoidal values |
| Use value products as contexts | [FreydCat](../../theories/Cat/Computational/Freyd.v) | Cartesian values |
| Run a computation supplied as an input | [ArrowApply](../../theories/Cat/Computational/Arrow/Apply.v) | Setoid values with native computation Hom setoids |

Solid arrows below build structures. Dashed arrows forget data or select
a view. The two loops through setoids have explicit comparisons, described
[below](#what-recovery-preserves). Each edge uses the base in the table
and any extra condition on its label.

```mermaid
flowchart TD
  S["StrongMonad"] -.->|forget strength| M["Monad"]
  M -->|KleisliCat| K["Kleisli category"]
  S -->|KleisliArrow| A["Arrow"]
  S -->|MonadA on cartesian values| B["Applicative"]
  B -->|StaticArrow on a closed base| A
  A -.->|cartesian values| F["FreydCat"]
  F -->|FreydPremonoidal| P["Symmetric premonoidal category"]
  P -->|restrict to central arrows| Z["Symmetric monoidal center"]
  F -->|ArrowSymMonoidal with interchange| T["Symmetric monoidal category"]
  A -->|ArrowA on setoids| B
  S -->|KleisliArrowApply on setoids| D["ArrowApply"]
  D -.->|forget application| A
  D -->|ArrowStrongM| S
```

### From sequencing to ordered pairing

A monad extends a computation $f : X \to M Y$ to
$\mu_Y \circ M f : M X \to M Y$. This is
[`kleisli_extend`](../../theories/Cat/Monad/Extension.v), the operation
behind composition in [`KleisliCat`](../../theories/Cat/Monad/Kleisli.v).
A strength moves an ordinary context $Z$ through a result. For the same
$f$, [`kleisli_context`](../../theories/Cat/Computational/Arrow/Kleisli.v)
is the composite

$$
Z \otimes X \xrightarrow{1_Z \otimes f} Z \otimes M Y
  \xrightarrow{\mathrm{st}_{Z,Y}} M(Z \otimes Y).
$$

With products, [`context_bind`](../../theories/Cat/Monad/Context.v)
can reuse the original input while running the next computation.
[`MonadA`](../../theories/Cat/Monad/Applicative.v) uses this to run
the left effect first and the right effect second. Its pure map is the
monad unit. Its pairing is `monad_pair`. An Applicative can use
`lift₂[A; h]` to map a pure binary operation over that ordered pair.
[Application](../../theories/Cat/Applicative/Closed.v) additionally
uses an exponential to represent the function.

### From an Arrow to a Freyd category

For `A : Arrow C K`, a computation from $X$ to $Y$ is a morphism
$A X \to A Y$ in $K$. The pure functor lifts $h$ as `arr[A; h]`.
The operation `context[A; Z; f]` uses the action stored in `A`, even
if another action on the same functor is available.

`ComputationCat A` indexes these morphisms by the objects of $C$.
In the cartesian case the pure inclusion `ArrowPureF A` is identity
on those indices. [Pure maps are central](../../theories/Cat/Computational/Arrow/Binoidal.v),
so they can pass a computation acting on the other factor.
[`FreydPremonoidal`](../../theories/Cat/Computational/Freyd.v) uses
the selected products of $C$ for both actions. This construction
requires neither products in $K$ nor exchange between arbitrary effects.

The [center](../../theories/Cat/Monoidal/Center.v) keeps every object
and just the computations that commute with every other computation
in both tensor positions. `CenterF` forgets the exchange witnesses.
[`CenterSymMonoidalCat`](../../theories/Cat/Monoidal/Center.v)
gives this subcategory a symmetric monoidal structure even when two
computations outside it can interfere. For example, the center still
has a symmetric tensor when the ambient computations can write state.

## What recovery preserves

A [global computation](../../theories/Cat/Computational/Arrow/Global.v)
of type $X$ has source $A 1$ and target $A X$. With setoid values,
[`ArrowA K A`](../../theories/Instance/Set/Arrow.v) packages these
computations as an Applicative. Two different questions arise when
we use this construction to go back.

### Static computations

For an Applicative $B$ on a cartesian closed base,
[`StaticArrow B`](../../theories/Cat/Computational/Arrow/Static.v)
represents a computation $X \to Y$ by a global element of $B(Y^X)$.
The computation selects its effects before it receives $X$. The
resulting function can still depend on $X$.

On the closed setoid model, taking global computations gives
`StaticRecoveredA B`. Evaluate the outer global element at the singleton,
then map evaluation at the singleton through $B$.
[`StaticRecoveryNatIso`](../../theories/Instance/Set/StaticArrow.v)
compares the resulting functor with $B$. Both directions preserve pure
values and ordered pairing. The separate operation laws allow different
universe levels for the two Applicative packages.

Starting with an arbitrary Arrow reverses the question. Can every
computation be represented by a unique global computation of a function?
`is_static_arrow` makes this precise. In the closed setoid model,
[`static_interpret_static_iff`](../../theories/Instance/Set/StaticRepresentation.v)
equates this condition with full faithfulness of `StaticInterpretF`.
Under that condition `StaticRepresentationEq` gives an equivalence
with `ComputationCat A`. It makes no choice of representatives for
other objects of $K$.

### Dynamic computations

For `A : ArrowApply K`, name $f : A X \to A Y$ by sending $x$ to
$f \circ A(\mathrm{const}_x)$. To evaluate a name at $x$, run the
chosen terminal-input computation on the singleton.
[`ArrowApplyAdj`](../../theories/Cat/Computational/Arrow/Dynamic.v)
packages the inverse laws as an adjunction. Its monad is `ArrowMonad A`.
The canonical setoid strength gives `ArrowStrongM A`.

`DynamicNamingF` and `DynamicEvaluationF` compare the indexed computation
category and the recovered Kleisli category. Their composites are
naturally isomorphic to the identities. Naming and evaluation preserve
pure arrows, composition and context. These comparisons allow distinct
computation-object, Hom carrier and equality levels.

Starting with a strong monad $M$ on setoids, the existing
[`KleisliArrowApply`](../../theories/Instance/Set/KleisliApply.v) uses
a common carrier and equality bound so computations can be inputs.
Three comparisons explain the return trip.

| Comparison | What it establishes |
| --- | --- |
| [`KleisliRecoveryIso`](../../theories/Instance/Set/KleisliRecovery.v) | An isomorphism in `MonadCat SetCat`. Evaluation at the singleton and the constant-computation map preserve unit and multiplication. |
| [`DynamicApplicativeIso`](../../theories/Cat/Computational/Arrow/Dynamic.v) | The Applicative of the recovered strong monad and the global Applicative have identity comparison components. |
| [`KleisliApplicativeIso`](../../theories/Instance/Set/KleisliApplicative.v) | Global Kleisli computations compare with `MonadA M` using the original strength. The two triangle laws identify the composite comparisons with the monad recovery maps. |

These comparisons use the specified equality on maps. No equality of
strength records is required.

## When order is irrelevant

For a cartesian Arrow, [`arrow_fanout_comm` and `Arrow_IsMagmoidal`](../../theories/Cat/Computational/Arrow/Interchange.v)
prove the two directions between interchange and the following equation
for every pair $f,g$ with a common input.

```coq
arr[A; σₚ[X; Y]] ∘ (f &&&[A] g) ≈ g &&&[A] f
```

The swap keeps the outputs comparable when execution order changes.
Interchange promotes the same actions to `ArrowSymMonoidal A`.

For a strong monad on a cartesian category, use the following conversions.

| Equivalent conditions | Forward | Backward |
| --- | --- | --- |
| `IsCommMonad M` and `IsCommApplicative (MonadA M)` | [`MonadA_IsCommApplicative`](../../theories/Cat/Monad/Commutative.v) | `MonadA_IsCommMonad` |
| `IsCommMonad M` and interchange for `KleisliArrow M` | [`KleisliArrow_IsMagmoidal`](../../theories/Cat/Computational/Arrow/Commutative.v) | `KleisliArrow_IsCommMonad` |

For `StaticArrow B`, commutativity of $B$ implies interchange. The
converse uses [well-pointedness](../../theories/Cat/WellPointed.v) to
test equality on global points. For `ArrowApply`, dynamic names already
detect computation equality. Use `dynamic_interchange_iff` to pass to
the recovered strong monad and `dynamic_applicative_comm` to pass to
the global Applicative.

[`applicative_iso_comm`](../../theories/Cat/Applicative/Morphism.v)
transports commutativity in both directions along a natural isomorphism
whose forward map preserves pure values and ordered pairing. This lets
the static and Kleisli comparisons carry the same test across recovery.

[Reader](../../theories/Instance/Set/Reader.v) supplies both branches
with the same environment. For [State](../../theories/Instance/Set/State.v),
compare writing `false` then `true` with the reverse order. Both results
are pairs of units, but the final states are `true` and `false`.
More generally, `state_comm_eq` forces every two states to be equivalent.
`StateStrongM_IsCommMonad` proves the converse for the given setoid equality.

## Executable examples

- [Monad packing](../../tests/category/MonadPacking.v) and
  [Arrow packing](../../tests/category/ArrowPacking.v) distinguish stored
  operations from competing local instances.
- [Freyd views](../../tests/category/FreydPacking.v) compute the two
  context actions and both orders of state updates.
- [The center](../../tests/category/Center.v) excludes a
  noncentral write and computes the restricted symmetry on state.
- [Recovery](../../tests/category/Recovery.v) projects through the
  isomorphisms and checks the independent universe levels.
- [Exchange](../../tests/category/CommutativeEffects.v) exercises the
  positive Reader case and the State counterexamples through both routes.
