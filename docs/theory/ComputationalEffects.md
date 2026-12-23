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
  F -->|FreydCenterSymMonoidalF| J["Pure functor into the center"]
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

### Factoring the pure functor

Write $D$ for the indexed computation category and $Z(D)$ for its
center. The pure functor factors as

$$
C \xrightarrow{\overline{J}} Z(D) \xrightarrow{\iota} D.
$$

For any functor with central image, [`CenterLiftF`](../../theories/Cat/Monoidal/Center.v)
adds the exchange witnesses to its arrows. Composing with inclusion
recovers the original functor by an isomorphism with identity components.
Given another factorization, `CenterLiftComparison` lifts its comparison
isomorphism when the components are central. An ambient isomorphism
need not belong to the center. The commuting triangle determines the
lifted comparison up to componentwise equality by `center_lift_unique`.

For [`FreydCenterF`](../../theories/Cat/Computational/Freyd.v), the
witnesses come from `arrow_pure_central`. The value category and the
center use the same object tensor and unit, so both comparison maps
and their inverses are identities. `FreydCenterSymMonoidalF` packages
this lift as a [symmetric strong monoidal functor](../../theories/Cat/Monoidal/Symmetric.v).
The converse depends on the effect.

- For [Reader](../../theories/Set/Computational/Reader.v), every arrow is
  central. Reading the environment distinguishes two inequivalent
  inputs, whereas a pure map from the singleton is constant.
  `reader_center_full_eq` shows that fullness would identify them.
- For [State](../../theories/Set/Computational/State.v), commuting with every
  constant write already forces a central computation to return a value
  independent of the input state and to leave the state unchanged.
  Given a state $s$, `state_center_fully_faithful` computes a pure
  representative by running the computation at $s$.

## What recovery preserves

A [global computation](../../theories/Cat/Computational/Arrow/Global.v)
of type $X$ has source $A 1$ and target $A X$. With setoid values,
[`ArrowA K A`](../../theories/Set/Computational/Arrow.v) packages these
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
[`StaticRecoveryNatIso`](../../theories/Set/Computational/StaticArrow.v)
compares the resulting functor with $B$. Both directions preserve pure
values and ordered pairing. The separate operation laws allow different
universe levels for the two Applicative packages.

Starting with an arbitrary Arrow reverses the question. Can every
computation be represented by a unique global computation of a function?
`is_static_arrow` makes this precise. In the closed setoid model,
[`static_interpret_static_iff`](../../theories/Set/Computational/StaticRepresentation.v)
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
[`KleisliArrowApply`](../../theories/Set/Computational/KleisliApply.v) uses
a common carrier and equality bound so computations can be inputs.
Three comparisons explain the return trip.

| Comparison | What it establishes |
| --- | --- |
| [`KleisliRecoveryIso`](../../theories/Set/Computational/KleisliRecovery.v) | An isomorphism in `MonadCat SetCat`. Evaluation at the singleton and the constant-computation map preserve unit and multiplication. |
| [`DynamicApplicativeIso`](../../theories/Cat/Computational/Arrow/Dynamic.v) | The Applicative of the recovered strong monad and the global Applicative have identity comparison components. |
| [`KleisliApplicativeIso`](../../theories/Set/Computational/KleisliApplicative.v) | Global Kleisli computations compare with `MonadA M` using the original strength. The two triangle laws identify the composite comparisons with the monad recovery maps. |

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

[Reader](../../theories/Set/Computational/Reader.v) supplies both branches
with the same environment. For [State](../../theories/Set/Computational/State.v),
compare writing `false` then `true` with the reverse order. Both results
are pairs of units, but the final states are `true` and `false`.
More generally, `state_comm_eq` forces every two states to be equivalent.
`StateStrongM_IsCommMonad` proves the converse for the given setoid equality.

## Three monoid presentations

The ambient tensor determines the meaning of multiplication. Composition
of endofunctors gives substitution, Day convolution gives ordered pairing,
and composition of strong profunctors gives sequencing with context.

```mermaid
flowchart LR
  M["Monad"] <-->|equivalence on C| E["Monoid in endofunctors"]
  A["Applicative on setoids"] <-->|operation round trips at a common bound| L["Lax endofunctor"]
  L <-->|equivalence given Day coends| D["Day monoid"]
  R["Arrow"] <-->|indexed Hom and context comparisons| P["Strong promonad"]
  P <-->|operation round trips given composition coends| S["Strong profunctor monoid"]
  R -.->|cartesian values| F["Freyd presentation"]
```

| Presentation | Construction and comparison |
| --- | --- |
| [Monad](../../theories/Cat/Monad/Monoid.v) | `monad_monoid_equiv` compares categories. The tensor is composition, the unit is the identity functor and `monad_monoid_hom` identifies the two morphism conditions. Strength plays no role here. |
| [Day convolution](../../theories/Cat/Day/Comparison.v) | For a monoidal source and setoid values with the selected convolution family, `day_lax_monoid_equiv` compares lax monoidal functors and Day monoids. On [native setoids](../../theories/Set/Computational/DayApplicative.v), given a common bound and a native Day family, the two directions recover pure, pairing, lifting and application, and recover the Day unit and multiplication. |
| [Strong profunctors](../../theories/Cat/Profunctor/Promonad/OfMonoid.v) | With the selected composition coends, evaluate multiplication on paths $X \to Y \to Z$. Reassembly recovers the monoid operations. [`strong_promonad_hom_iff`](../../theories/Cat/Profunctor/Promonad/Morphism.v) identifies the laws on a strength-preserving map. |

An [Arrow](../../theories/Cat/Profunctor/Promonad/OfArrow.v) supplies
the profunctor $P(X,Y)=K(AX,AY)$. The reverse construction uses indexed
objects. [`PromonadReturnIso`](../../theories/Cat/Profunctor/Promonad/RoundTrip.v)
compares the underlying profunctors, with separate laws for pure,
sequencing and strength in both directions. This compares computations
at the chosen objects without asserting an equivalence with all of $K$.

### What the same translations do to value monoids

For a value monoid $(V,e,m)$, [`LaxMonoidF`](../../theories/Cat/Monoidal/Transport.v)
uses $F(e) \circ \phi_0$ and $F(m) \circ \phi_2$ on $F(V)$.
`LaxMonoidIso` lifts a monoidal natural isomorphism using its original
components. The [effect comparisons](../../theories/Set/Computational/Effect.v)
apply this operation to the direct Applicative comparisons above.

- `StaticMonoidIso` and `KleisliMonoidIso` recover the actions of the
  original Applicative and the strong monad's ordered Applicative at a
  common setoid bound.
- `DynamicMonoidIso` compares recovered bind with global fanout for
  `ArrowApply`, allowing distinct Hom and equality levels.
  `kleisli_monoid_triangle` identifies the composite with direct recovery.
- `DayActionIso` recovers the same action through the native Day monoid
  when that convolution family is given.

These are natural isomorphisms on the category of value monoids. They
make no claim that a single lax functor connects all three ambient
monoidal categories.

## Free constructions

For $X$ in a monoidal category, form the finite tensor powers and their
chosen coproduct

$$
X^0=I, \qquad X^{n+1}=X\otimes X^n, \qquad
W=\coprod_{n\in\mathbb N} X^n.
$$

[`HasWordSum`](../../theories/Cat/Monoidal/Free.v) specifies this sum
and just the tensor images used by concatenation and its laws. A
sufficient condition in `WordsOfCoproduct` is preservation of countable
sums by $X\otimes-$ and $-\otimes W$. The
[unit coherence lemmas](../../theories/Cat/Monoidal/Coherence.v) keep
the unitors and associator explicit.

The empty word is the unit. `word_single` inserts one letter using the
inverse right unitor. For a map $f:X\to A$ into a monoid, `word_fold`
interprets letters in order. [`free_monoid_universal`](../../theories/Cat/Monoidal/Free.v)
proves that this is the unique homomorphism extending $f$ in the
specified Hom equality. The same interpreter works for each presentation
via `word_extension`.

| Generator and assumptions | Free structure | Insertion and unique extension |
| --- | --- | --- |
| [Endofunctor](../../theories/Cat/Monad/Free.v) preserving countable sums on a category with chosen countable sums | `IterateWords` supplies the input to `FreeM`. Precomposition preserves the pointwise sums automatically. | `free_monad_inj` and `free_monad_extend` with unit and multiplication laws. |
| [Setoid-valued functor](../../theories/Cat/Day/Free.v) on a monoidal category with a Day family at a common value bound | `DayWords` gives `FreeLax`. | `free_lax_inj` and `free_lax_extend` with lax unit and pairing laws. |
| [Setoid endofunctor](../../theories/Set/Computational/FreeApplicative.v) with that family on the native base | `FreeA` | `free_applicative_inj` and `free_applicative_extend` with pure and ordered pairing laws. |
| [Product generator](../../theories/Set/Computational/Writer.v) $G\times-$ on setoids at a common bound | `FreeWriterA` uses the free monoid on $G$ without a Day assumption. | `free_writer_inj`, `free_writer_extend` interpret the letters in the target Applicative at the singleton. |
| [Strong profunctor](../../theories/Cat/Profunctor/Promonad/Free.v) with composition coends at a common value bound | [`StrongProfWords`](../../theories/Cat/Profunctor/Coproduct.v) gives `PathArrow`. | `free_arrow_inj`, `free_arrow_extend` use strong maps preserving pure and sequencing. `free_arrow_handler` targets the indexed Hom of a supplied Arrow. |

Here the extension preserves the listed operations. The insertion is a
map of generators. Uniqueness compares underlying maps, without comparing
the proofs of their laws.

Both convolutions use [distribution of setoid products](../../theories/Set/Category/Distribution.v)
and [preservation of pointwise sums by coends](../../theories/Cat/Coend/Coproduct.v).
For small domains [`SetCat_DayFamily`](../../theories/Set/Category/Day.v)
constructs the coends when the value bound contains the object, Hom and
equality levels. The entire category of setoids at that bound does not
meet the same size condition. The Writer construction avoids this issue
by transporting the tensor unit monoid along the target Applicative
and folding the log into that monoid.

## Executable examples

- [Monad packing](../../tests/category/MonadPacking.v) and
  [Arrow packing](../../tests/category/ArrowPacking.v) distinguish stored
  operations from competing local instances.
- [Freyd views](../../tests/category/FreydPacking.v) compute the two
  context actions and both orders of state updates.
- [The center](../../tests/category/Center.v) excludes a
  noncentral write, distinguishes central Reader lookup from pure maps
  and extracts a pure representative of a central State computation.
- [Recovery](../../tests/category/Recovery.v) projects through the
  isomorphisms and checks the independent universe levels.
- [Exchange](../../tests/category/CommutativeEffects.v) exercises the
  positive Reader case and the State counterexamples through both routes.
- [Free effects](../../tests/category/FreeEffects.v) count ticks, run
  them as state flips, interpret ordered Writer logs as state writes and
  compute one-step interpretations for both small convolution models.
