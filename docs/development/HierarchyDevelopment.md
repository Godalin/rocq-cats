# Developing mathematical interfaces

Use Minks as the sole declaration language for new and migrated Cats mathematical
structures. Declare increments with `Minks.Mixin` and complete bundles with
`Minks.Struct`. Rocq classes and records are the generated interfaces seen by
clients. Construct values and prove laws with ordinary Rocq commands.

For existing interfaces, follow the [Minks migration workflow](MinksMigration.md).
It covers the hand-written changes to layout, binders, Sections, construction,
proof transparency, notation and actual consumers. Schedule complete
application modules before general constructions and foundations. Within a
module, follow its local dependency order and use existing lower interfaces
until their own migration.

## Components and shared choices

- State the theorem for the components used by its statement and proof. In
  `TensorUnitorLIsoN`, tensor actions, interchange and unitors suffice.
  `tensor_map_triangle` also needs the associator and its triangle law.
  Extract a reusable intermediate layer when a client uses it. Prove
  derivable respectfulness from the defining laws and expose the resulting
  `Proper` instance where useful. [Monoidal.v](../../theories/Cat/Monoidal/Monoidal.v)
- Use `Minks.Mixin` for an increment over specified data. `Is*` expresses
  laws of given operations and `Has*` selects data over a fixed base. Keep
  computational witnesses in `Type`. Use `Minks.Struct` for a first-class
  bundle, possibly with ordinary parameters such as source and target.
  Use `over key : T` to store a whole object, `extends` to share the fields
  of registered structures and `with key : Mixin` for a new component.
  Only the first `over` base supplies an implicit view. [Monad](../../theories/Cat/Monad/Core.v)
  stores an entire `Fct C C` even though `Fct` is a Minks structure.
  [StrongMonad](../../theories/Cat/Monad/Strength.v) uses `extends Monad C`
  to share the selected endofunctor and monad operations.
  Define each operation once at the layer that introduces it. [Applicative](../../theories/Cat/Applicative/Core.v)
- Keep the default Rocq projection `Struct_key` for each `with` component.
  Write `with  hasMagma : HasMagma` and use `Magma_hasMagma` to select it
  explicitly. Leave out projection overrides of the form
  `key as projection : Mixin`, including in batches. Reserve `as` for
  renaming an inherited key, as in `with  hasMagma as hasMul` in `Rng`.
  This gives multiplication its own name alongside addition and preserves
  the original component in the parent view.
- When independent hierarchies share a whole base, declare a one-field
  structure in their common foundation. [Set.Core](../../theories/Set/Core.v)
  defines `SetBase` with `over  baseSet : SetC`. Both `Magma` and `Preorder`
  extend it. Their common descendants store one setoid with one chosen
  equality. Matching short names in separate modules do not establish
  component identity.
- Reuse registered keys directly when their dependencies determine the
  intended fields. In [RingOps](../../theories/Algebra/Ring/Core.v),
  `with  hasMul, hasZero` brings in `hasAdd` as a dependency of
  `hasZero`. Both operations share one setoid.
  In `Rng`, `isAddAssoc` brings in `hasAdd` and `hasNeg : HasInv`
  introduces a new component. Keep `extends` when the declared parent
  view and its packer are part of the interface.
- Share a choice by inheriting the same component key with the same
  dependencies. In `MonoidalCat` the pentagon and triangle refer to the
  same tensor and associator. A merge can consist entirely of parents.
  Use a relative export such as `exports HasMonoidal [category]` when clients
  need the combined structure on a fixed base. It provides a class for
  clients and represents the component combination for later declarations. [MonoidalCat](../../theories/Cat/Monoidal/Monoidal.v) · [Minks command rules](../../minks/README.md)
- `CartCat` similarly exports `HasCart`. Consumers with separately
  chosen terminal and product structures can infer the relative interface.
  Use `MakeHasCart C HT HP` to pin competing choices explicitly. The
  projections of either construction retain the chosen witnesses. [CartCat](../../theories/Cat/Cartesian/Core.v)
- To share just part of a parent, reuse its keys. For example,
  [FiniteLimitCat](../../theories/Cat/Limit/Basis.v) extends `CatBase`
  and requests `hasTerminal` from `CartCat` alongside chosen pullbacks.
  This lets `RegularCat` derive products without storing them. In `Topos`,
  the `CCC` and `FiniteLimitCat` parents share one terminal object.
  A terminal object on a category parameter, as in `CwF C`, has a
  different dependency context and keeps its own key.
- Use `MakeTarget` to supply the stored fields directly. For example,
  `MakeMonad T H` stores an endofunctor and its operations. Use
  `TargetOfParent` to extend a packed direct parent, as in
  `StrongMonadOfMonad M S K`. Read the parent with `StrongMonadToMonad`
  and the underlying functor with `MonadToFct`. Use `Minks.Inspect` to
  check keys and sharing. Add a manual conversion only when the generated
  views and existing coercions leave a useful mathematical path missing.
  [Competing choices](../../tests/category/MonadPacking.v)

## Naming laws of a construction

When a law states a property of one named construction, copy its
identifier verbatim and append the property in `snake_case`. Keep the
kind suffix even when the construction takes parameters. Use the same
rule for a proof and for a `Definition` returning computational witnesses.

For example, [restriction of scalars](../../theories/Algebra/Linear/Restriction.v)
provides several distinct subjects.

| Subject | Result | Name |
| --- | --- | --- |
| `RestrictScalars f W` | The kernel acts by zero | `RestrictScalars_kernel_acts_trivially` |
| `RestrictScalarsF f` | Full faithfulness | `RestrictScalarsF_fully_faithful` |
| `RestrictScalarsF f` | Class witness for additivity | `RestrictScalarsF_IsAdditiveF` |

Keep the class name intact in a class witness. General laws such as
`scale_add` and `scale_eq_of_kernel` apply to arbitrary modules under
their stated assumptions. They keep their ordinary `snake_case` names.

## Build models and derived structures component first

Use the same construction order for a concrete model (such as `SetCat`) and
for a structure derived on an existing category (such as the product tensor
on a cartesian category).

Name a class witness `<subject>_<Class>` whether it is a `Definition` or
an `Instance`. For example, `QuasiInv_HasCC` supplies a choice on a fixed
category, while `QuasiInvCCC` packs that choice with the category. Decide
separately whether search should find the witness. When migrating a family,
check its [stems and class names](Abbreviations.md#equivalence-transport)
in declarations, proofs and clients.

1. **Take interfaces, not a new bundle, as premises.** Work over the given
   `C : Cat`. Use `HasProduct C` for product reassociation alone and
   `HasCart C` when both the products and the terminal object are needed.
   Require a packed category only when the construction uses it as a value.
2. **Implement the missing components first.** Reuse existing operations and
   laws. Build each new component on the choices it describes: for example,
   prove the hexagon for the chosen swap and associator, not for a second
   copy of the tensor. Register components globally when they are intended
   defaults, as with the standard terminal object and products of `SetCat`;
   keep alternative choices explicit or local.
3. **Name useful assemblies without adding a second search route.** When
   Minks already assembles a relative export from its components, use an
   ordinary transparent `Definition` for a useful named view, not another
   global instance. A complete category can likewise be named using its
   generated constructor, e.g. `MakeSymMonoidalCat C _ _ _ _ _ _ _ _`.
   Supply the base; let inference fill the components. Specify a witness
   when it distinguishes competing choices or is needed for computation.
   There is no need to name every possible combination.
4. **Test assembly independently of the name.** For example, with only
   `HC : HasCart C` in scope, ask Rocq for `_ : HasMonoidal C` without
   registering the named assembly. Check a projected operation or witness
   against the intended one, by `eq_refl` when definitional agreement is
   part of the interface. This tests that the components suffice, not just
   that search can return a previously registered bundle.

Potential automation of this manual convention is tracked in [Minks Derive (#59)](https://github.com/Godalin/rocq-cats/issues/59).

## Parameters and instance search

Choose the public call first. With `C D : MonoidalCat`, this is a complete
client. Coercions supply the underlying categories and instance search
supplies their selected monoidal structures.

```coq
From Cats Require Import
  Cat.Monoidal.Transport.

Section PackedUse.
Context (C D : MonoidalCat) (L : LaxMonoidalFct C D).
Check LaxMonoidF L : Fct (MonoidObjCat C) (MonoidObjCat D).
End PackedUse.
```

- **Binders.** Keep the mathematical input explicit when it identifies
  the construction (`MonoidObjCat C`, `LaxMonoidalFct C D`). Use `{X : C}` for
  an endpoint inferred from arrows, and a named generalized binder such as
  `` `{MC : !HasMonoidal C} `` for a choice to be found by instance search.
  Here `!` asks Rocq to take the supplied class application as written;
  the braces control implicitness. A backtick with parentheses gives a
  class parameter passed positionally.
  An ordinary class-valued parameter can represent a particular witness
  supplied by the caller. A class binder in Minks is an ordinary parameter
  unless a component dependency is declared. Keep this distinction in public
  notation too: `st[X; Y]` takes the objects and lets Rocq infer the chosen
  strength. [Tensorial strength](../../theories/Cat/Monoidal/Strength.v)
- **Sections.** Share hypotheses used throughout related constructions
  with `Context`. Introduce extra assumptions where they first become
  necessary. Give a public construction its explicit base in its header
  when that makes subsequent types read naturally. Check the generalized
  signature after `End` with `Print Implicit` and an actual application. [Monoid.v](../../theories/Cat/Monoidal/Monoid.v)
- **Views and registrations.** Use the coercion for a unique underlying
  object, function or functor (`Hom A B`, `F X`, `fmap F f`). A coercion supplies an underlying view when a term has an expected type.
  Instance search supplies a class witness when elaborating an operation.
  Use Canonical Structures for inference from known projections. Reuse
  registrations provided by Minks. A declared ancestor can supply its
  fields when it preserves the primary base. Single-base structures can
  also pack from a bare base or reuse overlapping keys and fill missing
  leaf fields. Check missing witnesses and competing instances. A bare
  base allows the same evidence in two roles. Use `AbGroupOfHasAbGroup R` to
  pack the additive group of a ring, as in
  [Ring/Core.v](../../theories/Algebra/Ring/Core.v). With competing
  instances, select the witness explicitly with `@AbGroupOfHasAbGroup R H`.
  Register a model choice globally only
  when it is a designated default, as with the standard terminal object
  and binary products in their respective `SetCat` modules.
- **Multiple choices.** Keep each operation tied to the witness that
  selected it. For two structures on `C`, write
  `F : @LaxMonoidalFct C C source target`. For Day convolution, write
  `@MonoidObjCat _ DM` to select the tensor determined by the supplied Day
  data. In bundle notation such as `m[A]`, bind the stored evidence in the
  interpretation so the caller only supplies `A`. [TwoUnits and MonoidChoices](../../tests/category/MonoidalExports.v)
- **Inference in proofs.** Try the public law directly (`exact fmap_proper`,
  `rewrite fmap_comp`). If inference stalls, give the smallest informative
  argument, e.g. `(obj := F)`, `(A : Ob _)`, or a selected instance. Use
  `@` when positional control is clearer. An explicit argument is worth
  keeping if omitting it causes expensive search. For `Proper`, keep fixed
  context inputs before the varying arrow so the partial application rewrites
  (e.g. `arrow_context A Z f`). Apply existing laws and projections directly;
  a forwarding `Let` makes it harder to see which choice a proof uses. [Bifct](../../theories/Cat/Monoidal/Bifct.v) · [Day monoids](../../theories/Cat/Day/Monoid.v)

## Proofs, modules and checks

- Name reusable constructions such as categories and forgetful functors.
  When a claim follows by direct specialization of a general theorem,
  apply it at the use site. For example, prove full faithfulness of
  `CommMagmaForgetF` with `apply induced_inclusion_fully_faithful`.
  Keep a separate theorem when it adds a mathematical argument, as in
  [`group_to_semigroup_fully_faithful`](../../theories/Algebra/Group/Category.v),
  where cancellation recovers preservation of the unit.
- Place a construction with the theory it develops. For example,
  [presheaves](../../theories/Cat/Presheaf/Core.v) on an arbitrary category
  belong under `Cat/` even though they take values in `SetCat`. The
  [simplicial model](../../theories/Set/Simplicial/Core.v)
  specializes that theory to a particular indexing category.
- Express an equation first at the level where it is easy to prove.
  `SetStrengthN` proves equality of the pairing maps, applies `fmap_proper`
  once, then rewrites `fmap_comp`. Prefer public comparison laws such as
  `cartesian_tensor_map` when a derived tensor computes only up to `HomEq`.
  Keep maps and selected inverses transparent for projection and computation. [Set strength](../../theories/Set/Computational/Strength.v) · [Proof transparency](CodeStyle.md#proof-transparency)
- Keep a construction, its naturality and the laws used by its clients
  together when they use the same imports and assumptions. Package a natural
  isomorphism directly when its forward map and chosen inverses are known. A useful general
  result or a concrete model with additional dependencies merits a separate
  module. Merge sections that now share a context; keep weaker results
  available before the stronger assumptions. Update imports and consumers
  in the same migration; remove superseded wrappers. [Cartesian monoidal structure](../../theories/Cat/Monoidal/Cartesian.v)
- Verify the property the change could affect. Check a diamond by conversion,
  a choice by computing a projection, and an ambiguous choice with a
  positive and a negative application. When moving binders between a section
  and a header, inspect the inferred signature with `Set Printing Universes`. For `MonoidObjCat`, the universe
  of objects may be strictly above or below the bound carried by `HasMonoidal`;
  both applications must elaborate. Use the existing test targets and stop the
  migration when the interfaces and their consumers pass the agreed checks. [Universe regressions](../../tests/Universes.v) · [Development checks](Testing.md)

## Reusing a theory across operation roles

Give the original fields and lemmas neutral names such as `bop`, `assoc`
and `comm`. Keep each law at its weakest sufficient assumptions. A semiring
can use `unit_r` for multiplication without providing an inverse.

- Bind notation to the components that distinguish the operations.
  [Ring.Core](../../theories/Algebra/Ring/Core.v) uses `RingOps_hasAdd`
  and `RingOps_hasMul`. Apply the shared laws directly. When a rewrite
  has multiple matches, specify the operands, then the component if
  needed. See the [mixed rewrites](../../tests/algebra/Ring.v).
- Keep distributivity and other laws involving both operations in the
  joint theory. Avoid maintaining separate lists of aliases for each role.
- If a reusable collection of laws warrants a hand-written Rocq module
  functor, define it alongside the theory of a single binary operation.
  Use `Include` to extend the collection as the theory grows. Leave the
  choice of modules to the library author.

## Algebra defaults and explicit choices

- The category fixes composition and identities. On `EndMagma C X`,
  infer associativity and the unit. On `EndMonoid C X`, infer inverses
  from the selected `IsGpd C`. In the other direction, the instance for
  `B(G)` reads the inverse stored in the group `G`. Two groups can store
  different witnesses on the same monoid.
- The nonzero monoid of a division ring uses the given reciprocal.
  For a field its nonzero group also inherits commutativity. Keep the
  subset and law universes independent of the field's law bound.
- Keep the structure and its operations in `Core.v`. Group homomorphism
  predicates, their respectfulness, map setoids and composition in
  `Morphism.v` without importing categories. Put categories and forgetful
  functors in `Category.v`. Semigroups reuse magma maps directly.
- Set a map's argument conventions in its defining module. Keep the
  endpoints implicit when the underlying map or expected result supplies
  them. When the expected type is `MonoidMap M N` and the laws are
  available, use the underlying map `f` directly. Use a packer such as
  `MonoidMapOfIsMonoidMap f H` to select a particular witness. Keep
  imported projection arguments intact when defining notation.
- Use `map_add`, `map_zero` and `map_neg` for ring maps. The corresponding
  linear map laws are `linear_map_add`, `linear_map_zero` and
  `linear_map_neg`. Both reuse the chosen additive group maps.
- Importing `Algebra.Group.Preadditive` or `Algebra.Linear.Additive` gives
  additive or linear maps their pointwise group structure, respectively.
  `Algebra.Linear.Product` supplies the componentwise product of modules.
- Pass the maps and recovery equations for transport explicitly.
  A general subset of maps also needs its own closure witnesses.
  Keep these constructions as named definitions.

## Profunctors and selected strength

Ordinary `Prof C D` remains the existing mixed-variance `Fct`; it adds no
second functor record or laws. `HasProfStrength P` is a Minks mixin on the
supplied functor `P`. It and `ProfContext P Z` infer the monoidal structure
and accept `(MC := MC)` to select it explicitly. `StrongProf` stores the whole
functor with this same strength component. `StrongProf C` infers the monoidal
structure, and `StrongProf C (MC := MC)` selects a particular witness.
`MakeStrongProf P S` stores `P` and `S`. Its generated `StrongProfToFct` view
and `StrongProf_hasProfStrength` projection recover those supplied values. Use the
constructor rather than a record literal.
`StrongProfCat C` and `StrongProfForgetF C` infer the same monoidal choice
and accept `(MC := MC)` for explicit selection. In `StrongProfHomS P Q`,
the bundles determine the category and its monoidal structure.

`HasProfComp` selects only the indicated family of kernel coends. The fixed-data
`ProfTripleCowedge` mixin stores the original three-stage legs and balance
laws. The respective unit modules register `ProfLeftUnitComp` and
`ProfRightUnitComp` for composites with a Hom factor, preferring the left
unit when both match. A given local choice still takes priority.
Use `pstrength[P; Z]` to infer the strength for `P`, or
`prof_strength (S := S) Z` to pin a particular witness. Strong subset morphisms retain Type-valued
preservation witnesses. The preservation predicate respects natural equality
for fixed source and target strengths, without equating those witnesses. The focused
[Prof regression](../../tests/profunctor/Minks.v) checks selected components,
actual Proper rewriting and transparent special-coend computations.
