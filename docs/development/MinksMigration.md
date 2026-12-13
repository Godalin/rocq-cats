# Migrating existing interfaces to Minks

Use this workflow when migrating an existing Cats interface and its actual
clients, including monoidal structures, structured functors, dependent
families and universal-property interfaces. It also covers the hand-written
refactors needed around generated declarations. Minks generates declarations
from the supplied components; it does
not choose the mathematical decomposition, public binders, source layout or
proof transparency for the migration author. A compiling replacement of
`Class` or `Record` is therefore only part of the work.

The migration targets are Cats mathematical interfaces and their clients,
using the available Minks interface. Changes to Minks itself, including its
generator, language, metadata, inference policy and examples, are separate
work. Their presence on the same historical branch does not make them part
of a Cats migration batch. Report a missing generator capability as a
separate prerequisite; do not expand the migration to implement it implicitly.

The [mathematical interface guide](HierarchyDevelopment.md) defines the
architecture. The [source layout guide](CodeStyle.md),
[abbreviation map](Abbreviations.md) and
[section-opening requirements](ExportRequirements.md#section-openings)
apply to the hand-written declarations and clients too. Use their current
rules rather than copying a historical declaration wholesale.

See [Wave E](#wave-e-final-closure) for the completed inventory and
[the migration plan](#library-completion-plan) for the order of work.
The [original declaration list](#handwritten-declaration-inventory) records
the starting point and the reasons for keeping native data records.

## Lessons from the Monoid migration

The Monoid history separates several changes that a later migration must
review together. These commits explain the decisions; their intermediate
APIs and old proof endings are not templates for new code. Source-wide
[declaration layout](https://github.com/Godalin/rocq-cats/commit/f19931fa),
[bilingual documentation/record layout](https://github.com/Godalin/rocq-cats/commit/22ee2f6b)
and the later [development-guide consolidation](https://github.com/Godalin/rocq-cats/commit/4020d39f)
also contribute the global conventions applied below.

| Reviewed step | Manual work to carry into a migration |
| --- | --- |
| [Separate unit laws and choices](https://github.com/Godalin/rocq-cats/commit/cdb8f96934e993e74f63a2541f6ee4f40921a6d2) | Separate laws on supplied data from a selected extension. Preserve the exact supplied multiplication and unit in models and transports. |
| [Complete the algebra chain](https://github.com/Godalin/rocq-cats/commit/740ad1f437c40280d15ff37c2025470534a6a53f) | Migrate complete objects and actual clients together. The nested-parent records of this intermediate step were later replaced by Minks flat packing. |
| [Directional views and operation names](https://github.com/Godalin/rocq-cats/commit/278c5299ee1c8ec11385546630570657b49ce1a1), [shared notation and inferred laws](https://github.com/Godalin/rocq-cats/commit/5343142e14940e6c503ac59e6cb5c9143dfe39e5) | Review names, scopes, implicit arguments and proofs as one public interface. Remove repeated per-layer notation and unnecessary explicit law applications. |
| [Direct constructors and derived respectfulness](https://github.com/Godalin/rocq-cats/commit/f588f7b5f58d5467d204dce55f1045a79fc1b253) | Use the direct parent constructor instead of a repacking wrapper. Derive inverse respectfulness from the supplied inverse laws, without requiring a complete group. |
| [Minks algebra migration](https://github.com/Godalin/rocq-cats/commit/ecb2a305) | Replace the temporary fixed-semigroup unit interface with `IsUnit` and `HasUnit` over the selected magma. Remove the obsolete section and forwarding lemmas; update clients and coqdoc. |
| [Header parameter order](https://github.com/Godalin/rocq-cats/commit/6f823686), [native generated records](https://github.com/Godalin/rocq-cats/commit/ee387c32) | Inspect the generated telescope and universes. The explicit call changed from `IsUnit S M e` to `IsUnit S e M`; the complete algebra declarations also made their universe instances explicit. Audit actual calls instead of copying old positional slots. |

The current small example is
[Monoid/Core.v](../../theories/Algebra/Monoid/Core.v). The selected-choice
and computation examples are in
[MonoidExtensions.v](../../tests/algebra/MonoidExtensions.v). The
[historical survey](../history/BundledInterfaces.md) records earlier phases,
not a current migration queue or compatibility obligation.

## Monoidal and subsequent migration evidence

The following reviewed families extend the Monoid lessons. The evidence is
the source change and its actual clients, not a claim that every old line
in those files follows today's style. In particular, retained historical
`Defined` endings still need classification by use.

| Family and source evidence | Manual work and the question to settle before bulk editing |
| --- | --- |
| [Categories](https://github.com/Godalin/rocq-cats/commit/6881c8f6), [natural transformations](https://github.com/Godalin/rocq-cats/commit/e109b031), [fixed-map functor laws](https://github.com/Godalin/rocq-cats/commit/d8b6cb8a) | Give a bundle its primary underlying view; separate map data from laws on those exact maps. Update coercions, explicit `isFct` selections and law calls together. Can clients still use `F X`, `fmap F f` and the chosen law witness? |
| [CartCat](https://github.com/Godalin/rocq-cats/commit/ee387c32), [CCC and closed functors](https://github.com/Godalin/rocq-cats/commit/93985623) | Tie exponentials to the cartesian parent's products. Generate the fixed-functor preservation interface by relative export, then remove duplicate bundled preservation laws and manual forwarding instances. Do pack/unpack paths retain the supplied product mediators and exponential inverses? |
| [Monoidal flat hierarchy](https://github.com/Godalin/rocq-cats/commit/ecb2a305), [symmetric shared parents](https://github.com/Godalin/rocq-cats/commit/1c948f30) | Share one category, tensor and associator across diamonds. Keep interchange, symmetry and cartesian operations at the layers that use them. Do both ancestor paths compute to the same selected components? |
| [Tensor laws by required structure](https://github.com/Godalin/rocq-cats/commit/56d5c2b0) | Move inverse laws with their components and expose joint-tensor laws at the layer with interchange. Unit natural isomorphisms do not need the later associator/triangle context. Which assumptions are used by each section and discharged declaration? |
| [Monoidal functors, objects, strength and models](https://github.com/Godalin/rocq-cats/commit/398ebf9b) | Separate fixed-functor/object components from bundles; change explicit structure arguments to the intended inference interface; bind notation to stored evidence. Port cartesian and setoid models through the tensor comparison laws, and merge related construction/law modules. Do tensorator endpoints, inverses and competing source/target choices still agree? |
| [CwF choices and bundle](https://github.com/Godalin/rocq-cats/commit/99d6da3e), [context maps](https://github.com/Godalin/rocq-cats/commit/e1579f5c) | Keep the type-and-term functor as the primary view. Reuse ordinary `ArrowHom` squares for context maps instead of copying square fields, identity, composition and commutativity proofs. Does the existing generic construction already supply the required maps and equations? |
| [Topos and ETCS](https://github.com/Godalin/rocq-cats/commit/ed2c4848) | Attach classifiers, well-pointedness and recursion to the same inherited terminal choice; reuse the CCC/product chain. Do not make optional axioms prerequisites of weaker Topos clients. |
| [Profunctor strength/composition](https://github.com/Godalin/rocq-cats/commit/b827a3ab) | Keep the ordinary mixed-variance functor as native data; store only the additional strength. Rebuild strong subset arrows with preservation evidence while comparing their underlying transformations. Are special Hom/coend choices and Type-valued preservation tokens retained? |
| [Initial/pullback choices](https://github.com/Godalin/rocq-cats/commit/48051b7b), [simplicial filling](https://github.com/Godalin/rocq-cats/commit/1db90eed) | Some bounded interfaces need only Minks registration and accurate documentation. Preserve the existing universal-property/filler bodies; do not introduce an unnecessary bundle or split merely to enlarge a migration. |
| [Vertex functors](https://github.com/Godalin/rocq-cats/commit/539c7b03), [dependent horn presentations](https://github.com/Godalin/rocq-cats/commit/ce1d50a8) | Keep native functors, dependent indices and local fillers tied to the stored component. Expose object respectfulness through that component; avoid a competing function coercion. Do independently supplied equality witnesses still transport through the correct selected action? |
| [STLC reification](https://github.com/Godalin/rocq-cats/commit/6bdbac73) | Keep reflection/reification as two explicit operations on the supplied presheaf. Derive respectfulness out of native syntax equality instead of storing a redundant field. Verify recursive and lifted constructions still compute. |
| [Groupoids](https://github.com/Godalin/rocq-cats/commit/9be38f1b), [homotopies](https://github.com/Godalin/rocq-cats/commit/48583c28) | Use the native category or cylinder map as parent, with a component on that exact datum. Migrate constructor/view names and explicit law selections in every client; preserve map-only homotopy equality and opposite-category division. The approved `MakeGpd` rename is recorded in the abbreviation map, not generalized to all packers. |
| [Nonconstant Code/El model](https://github.com/Godalin/rocq-cats/commit/bcb340af) | Even a transparent law can hide the primitive equality witness needed by dependent transport. Check actual lifted terms for nonconstant decoding, not only constant-family or object-map examples. |

The frozen, **unintegrated** `dc85a239` range supplies additional review
experience, not an accepted baseline:

- [Monad/Arrow](https://github.com/Godalin/rocq-cats/commit/5f83c442),
  [Profunctor follow-up](https://github.com/Godalin/rocq-cats/commit/e2e74e32):
  fixed-functor components, public notation, grouped modules and consumer
  updates must be reviewed together. The `StaticInterpret` review also
  distinguishes necessary dependent-elaboration work from unjustified
  transparency of pure laws.
- [Limits/colimits](https://github.com/Godalin/rocq-cats/commit/12934549),
  [equalizers/coequalizers](https://github.com/Godalin/rocq-cats/commit/b38e2baa),
  [coproducts/pushouts](https://github.com/Godalin/rocq-cats/commit/11cf66e4),
  [finite covers/shapes](https://github.com/Godalin/rocq-cats/commit/00ee0fbd)
  and [ends/coends](https://github.com/Godalin/rocq-cats/commit/dc85a239):
  review public property notation, grouped assumptions, opposite-theory
  wrappers and transparent selected mediators together.
The same frozen branch also contains **separate Minks development**, outside
the Cats migration scope:

- [Generated declaration locations](https://github.com/Godalin/rocq-cats/commit/d24ec417),
  [relative assembly](https://github.com/Godalin/rocq-cats/commit/d6f3debe)
  and [canonical packing regressions](https://github.com/Godalin/rocq-cats/commit/cf756763):
  generated metadata and search behavior have their own consumer boundary.
  Do not assume a successful mathematical client establishes link correctness
  or search termination.
- [Ring relative exports](https://github.com/Godalin/rocq-cats/commit/3a649409)
  and [derived lattice bounds](https://github.com/Godalin/rocq-cats/commit/a7a4fef1):
  preserve the selected additive/multiplicative components and use general
  empty-family constructions when they supply the required bounds. Review
  such mathematical simplifications explicitly rather than mixing them into
  a mechanical declaration replacement.

## Start with one complete consumer path

Before a bulk replacement, settle one representative path from fixed data
through a component and complete bundle to an actual model or dependent
consumer. Keep this pilot within the owning task; it is not a requirement
for a separate commit or integration request.

1. Write down the intended dependency graph, primary view and public calls,
   including a call selecting a nondefault witness. Identify existing generic
   theory before recreating maps, inverse laws or commuting squares.
2. Decide headers versus section assumptions, implicit arguments, component
   keys, relative exports and approved names. Inspect the generated telescope
   and ancestor paths before propagating constructors and explicit `@` calls.
3. Port one construction using named component fields and the appropriate
   bundle packer. Exercise its data projections, inference and one real proof.
   For dependent families, include a computation that actually transports a
   term; for tensor reconstruction, establish the map comparison first.
4. Review source layout, bilingual section openings, notation and proof
   endings on that path. Then propagate the settled interface through actual
   clients, rather than repeating the same design correction in every file.

## 1. Establish the mathematical and consumer boundary

- Identify each operation, its defining laws, its selected dependencies and
  every actual theory, model and regression client. Distinguish an ordinary
  record of data from a mathematical interface before deciding to migrate it.
- Put each operation and law at its weakest sufficient component. A unit
  law uses a setoid, multiplication and supplied element; it need not carry
  associativity just because the old section fixed a semigroup. If `Proper`
  follows from the defining laws, prove it there and expose the derived
  instance instead of adding another caller obligation.
- Use `Is*` for laws on given data and `Has*` for a chosen extension when
  both presentations have clients. Use `Minks.Struct` for a complete object.
  Inherit the same component keys and dependencies along shared paths; do
  not store a second complete parent or repeat an operation at child layers.
- Keep candidate universal properties separate from chosen witnesses. Build
  a dual through the original theory on opposite categories, with ordinary
  wrappers for its operations and laws. Keep the Type-valued data and the
  specified equality, without equating functions or law records.
- Decide which supplied data to keep whole. A functor, category, object,
  arrow or commuting square can be stored with `over`. An ordinary
  input is not necessarily a hierarchy component. Reuse general arrow,
  transport or inverse theory when it already supplies the construction.
  Do not migrate plain dependent data such as an interval into a chosen
  global structure without a mathematical reason.
- Before editing a shared foundation, check the current integrated clients
  and the assigned owner. A frozen consumer inventory can miss later models
  and theory extensions. Preserve frozen refs and use a separate agreed
  successor for new work; follow the [parallel protocol](ParallelDevelopment.md).

## 2. Rewrite declarations and source layout

Apply these conventions in the migrated region, including clients. Do not
reformat unrelated mathematics or copy an isolated old inconsistency.

| Source element | Required layout |
| --- | --- |
| Imports | Group by role; put modules below `Require Import` or `Require Export`, one per line. Export the parent interface clients should inherit. |
| Declaration binders | Keep ambient structures near the name. Group related endpoints, maps and witnesses; indent continued binders four spaces. |
| `Context` | Indent continued binder groups two spaces. Keep shared hypotheses together without strengthening weaker constructions. |
| Results and bodies | Start `:` and `:=` on separate lines at two spaces. Keep a short application together; wrap at complete mathematical boundaries. |
| Minks bases and parents | Start each `over` or `extends` clause on a new line at two spaces, with its first entry on that line. Wrap after commas and align with that first entry. |
| Minks components | Leave two spaces after `with`; align later components with the first. Start `exports` on its own line, aligning continued exported names. |
| Fields and record literals | Keep named fields. Align field separators and the closing delimiter; put a multiline literal's closing delimiter on its own line. Separate a field from following documentation with a blank line. |
| Equations and proofs | Break long equations before their equality symbol, and compositions before `∘`. Use two-space proof nesting; wrap long rewrite lists at commas. Keep short steps of one proof phase together. |
| Documentation | Under `theories/`, use separate English-first and Chinese-second coqdoc blocks, with blank lines after comments. Update the mathematical description and assumptions when the interface changes. |

Use about 80 columns as a readability guide. Avoid large keyword-dependent
padding, one-argument-per-line mechanical reflow, or extra parentheses that
obscure the public notation. Preserve coherent groups of objects, maps and
proof steps. For a multiline field body, keep the equation and its dependent
arguments readable; nesting a generated bundle around a named component does
not justify retaining the old record's indentation unchanged.

For example, the unit component and complete monoid have different roles:

```coq
Minks.Mixin HasUnit (S : SetC)
  extends HasMagma S
  :=
  { mul_unit : S
  ; isUnit :: @IsUnit S mul_unit hasMagma
  }.

Minks.Struct Monoid@{u p l}
  extends Semigroup@{u p l}
  with  hasUnit as hasUnit : HasUnit.
```

The complete bundle gets its selected multiplication through the semigroup
parent. Do not repeat that operation in `HasUnit`. For wrapped parent lists,
multiple components, nested records and notation layout, follow the examples
in [CodeStyle.md](CodeStyle.md#minks-declarations).

## 3. Review implicit parameters and generated signatures

Choose a useful public call before deciding which arguments to hide.

- Keep a base explicit when it identifies the construction, as in
  `MonoidCat C`. Make endpoints implicit when arrows determine them. Use
  an ordinary explicit witness for a particular supplied choice; use a
  named generalized binder such as `` `{MC : !HasMonoidal C} `` for a
  witness intended for instance search. The `!` preserves the written
  class application; the braces, not the backtick alone, make it implicit.
  A backtick binder with parentheses is an explicit class argument.
- Distinguish ordinary class-valued parameters from Minks dependencies.
  A class witness in the header or section does not become a shared
  component merely because its type is a registered mixin. Declare that
  dependency through `extends` and inspect its selected keys.
- Let routine laws infer their carrier, operation and law witness when the
  expression determines them. Keep operands explicit where that makes
  partial application and rewriting natural. In `Arguments`, use `_` for
  slots, retaining the intended braces, scopes and reduction modifiers.
  For example, the current unit laws use
  `Arguments mul_unit_l {_ _ _ _} x.`; do not copy its arity to another law.
- Inspect `Minks.Inspect`, `About`, `Print Implicit` and, where needed,
  `Set Printing Universes` after changing declarations. Written header
  parameters precede inherited witnesses; used section assumptions are
  generalized before the header at discharge. Update explicit `@` calls
  from the actual resulting telescope, including dependent field types.
- Infer ordinary uses, but pin evidence when choices compete. For two units
  on one magma, bind both supplied `IsUnit` witnesses explicitly. For a
  complete bundle, read its stored projection instead of searching for an
  unrelated instance with the same carrier.
- Audit source and target choices separately even when their categories
  coincide. Replacing `F MC MD` by `F C D` with implicit choices must still
  allow `@F C D MC MD`. Bind bundle notation to its stored evidence rather
  than asking ambient instance search to choose the operation again.
  When value and computation objects have the same type, pin the category
  on operations and laws: the objects alone do not determine their Hom sets.

The current unit comparison illustrates both inference and selected evidence:

```coq
Lemma units_equiv {S : SetC} `{M : !HasMagma S} {e f : S}
    `{He : !@IsUnit S e M} `{Hf : !@IsUnit S f M}
  : e ≈S f.
Proof.
  transitivity (mul e f).
  - symmetry. rewrite mul_unit_r. reflexivity.
  - rewrite mul_unit_l. reflexivity.
Qed.
```

Do not preserve historical implicit forms or universe positions solely for
compatibility. Preserve their mathematical roles: independently varying
carrier, Hom and equality-witness levels, and the required law bounds.
Check strict level orders and explicit calls in real consumers, not only the
generating declaration or a textual count of universe arguments.

## 4. Reorganize Sections by assumptions

Use a section for a coherent development sharing hypotheses, not as a
substitute for giving an isolated public interface its own parameters.

- Move an ordinary base or supplied datum into a declaration header when
  it belongs to that declaration's public interface. Keep shared assumptions
  in `Context` when related constructions use them. Introduce a stronger
  assumption only where it first becomes necessary.
- Remove a section made empty or redundant by the migration. The old
  `UnitExtension` section disappeared when `IsUnit` and `HasUnit` acquired
  explicit headers. Retain useful sections such as the inverse laws for a
  fixed `G : Group`; merge adjacent sections only when their assumptions
  and development warrant it.
- Give every retained or new section a bilingual coqdoc title or opening
  prose immediately before it. Explain the fixed assumptions and the theory
  developed next. The internal section name is not a reader-facing heading;
  do not leave an orphaned heading after removing its section.
- After each relevant `End`, inspect the generalized signature and test an
  importing client. Check parameter order, implicitness, universe bounds,
  generated views and retained selections. Removing or moving a section
  can change all of these without changing a declaration's apparent header.
  Written header parameters remain even when unused; unused ambient section
  assumptions are not automatically retained as public parameters.

Follow the [section-opening requirements](ExportRequirements.md#section-openings)
for presentation; do not move assumptions just to obtain a desired heading.

For a hierarchy such as Monoidal, keep the context for separate tensor
actions weaker than the context for interchange; introduce associators,
unitors, symmetry or cartesian operations only where used. A migration should
not make a previously weak theorem depend on the complete stronger bundle.

## 5. Migrate construction, proofs, notation and registrations

**Construction.** Use `Program Definition`, `Program Instance` or
`Program Canonical` with named fields for ordinary records and mixin
inhabitants, followed by explicit obligation proofs as needed. For a complete
Minks-generated structure, use its generated constructor or direct-parent
packer, for example `MonoidOfSemigroup SG H`. A generated record can contain
anonymous definitions that Rocq does not accept in a record literal. This
is a reason to use its generated constructor, not to convert unrelated
ordinary records and law proofs to positional constructors. A single-field
wrapper should prefer a short named constructor such as `Lift x`.

**Transparency.** Close proof-only obligations with `Qed`, including
respectfulness, preservation, naturality and coherence. Keep the enclosing
data, maps, inverse witnesses and transports transparent where they compute.
Do not replace separate opaque laws with one `Defined` proof of the entire
structure. Do not automatically change every old `Defined` to `Qed` either:
a Type-valued witness may be projected and a proof may drive transport.
Classify each body by its use, following
[proof transparency](CodeStyle.md#proof-transparency).

For dependent witnesses, inspect more than the declaration's transparency
flag. A `rewrite`-generated equality or a transparent wrapper can still
obscure the primitive witness consumed by transport. Test a nonconstant
family with an abstract source equality witness. If primitive applications
are required, keep that dependency local and document it; the Code/El
follow-up above is an example. Do not replace the specified equality with
native equality to make the test reduce.

**Dependent elaboration.** A direct `Program` rewrite can insert transports
between selected terminal/product or other dependent components. First pin
the selected witnesses, maps and data endpoints. If a named ordinary record
is needed to avoid those transports, prove its pure laws separately with
`Qed` and keep the record transparent. Record any necessary conversion or
guardedness dependency beside the construction and check the actual consumer
and relevant projections. A failed `Program` attempt alone does not establish
that all its laws must remain transparent.

**Proof calls.** Replace structure-prefixed forwarding aliases with the
single public law. Try `rewrite mul_unit_l` or `exact fmap_proper` before
supplying every projection. Add the smallest informative argument when
inference is ambiguous or expensive. Check new or migrated `Proper`
instances through an actual setoid rewrite. Avoid unfolding a large stored
computation just to make a public comparison law apply.

**Reconstructed operations.** Deriving a tensor bifunctor from separate
actions generally recovers a supplied bimap by `HomEq`, not conversion.
Use laws such as `cartesian_tensor_map` before specializing naturality to
components, and keep comparison endpoints on that same derived functor.
Use a natural isomorphism for functor comparisons. When dependent endpoints
block rewriting, pin the intermediate chosen product or apply the public
law as a `HomEq` statement; do not unfold the hierarchy until its records
appear equal. Reuse general inverse/naturality transport laws with the
required invertible boundaries rather than rebuilding the reverse square.

If preservation predicates change, rebuild subset morphisms with the same
underlying arrow and transported preservation witnesses. Compare those
arrows in their specified equality, not their evidence records. This applies
to strong natural transformations and monoid homomorphisms as well as
dependent context squares.

**Notation and names.** Declare operation notation once in the introducing
Core module and inherit it through exports. The multiplicative chain shares
`algebra_scope` (`%alg`); clients open it locally. Do not recreate per-layer
scopes or local notation aliases. Use the public notation in statements,
terms and proofs when it expresses the selected data; fixed-component
clients may need the underlying operation or explicit evidence. Retain
numeral grammar. Check precedence, associativity and unparenthesized uses in
an importing client. Record approved public renames in the
[abbreviation map](Abbreviations.md), and migrate source documentation too.
In modules mixing object and arrow products, follow the local scope order
in [CodeStyle.md](CodeStyle.md#object-and-morphism-products); a scope selects
syntax, while supplied evidence selects the product or tensor. Do not use
a scope change to hide an ambiguous choice.

**Views and instances.** Reuse generated parent views, coercions and selected
instances. Give each bundle a primary underlying view. Remove superseded
packing wrappers and duplicate registrations instead of preserving them as
compatibility layers. Do not make an explicitly selected model a new global
default. Check both ordinary inference and competing choices; a `Check` of
the constructor type does not verify which evidence instance search chose.

**Modules and exports.** Keep a construction and the naturality/coherence
used by its clients together when their imports and assumptions coincide.
Retain a separate module for genuinely stronger dependencies, an independent
general result or a concrete model. Update every actual `Require`, public
export, `chapters` entry and guide link when merging or removing modules;
do not leave compatibility-only import files. Keep foundational setoid
modules free of category imports, and keep concrete models under `Instance/`.

**Generator boundary.** Use existing Minks capabilities for the migration.
A failure involving key identity, Section discharge, exported views or search
cycles may expose a separate generator prerequisite. Report and coordinate
that prerequisite with its owner instead of modifying Minks as part of the
client migration or adding aliases/hints that mask the failure. Any authorized
generator fix has its own general rule and focused regression. Generated
declaration metadata and export-tool regressions are likewise separate work;
do not claim complete HTML/PDF exports from a theory build.

## 6. Review the complete migration before handoff

- Review every changed declaration for layout, coqdoc, implicit arguments,
  section scope, proof endings and names. Make these edits before expensive
  validation. A successful build does not check these authoring requirements.
- Build affected library modules and actual consumers. Exercise selected
  projections, shared-parent paths, independent choices, native computation
  and genuine rewriting. Include strict-universe and assumption checks where
  affected. Retain tests for concrete interface regressions; use temporary
  audits for broad inventories rather than duplicating the theory in tests.
- Audit changed constructor calls, field references, `Arguments`, explicit
  universe applications, registrations, import/export paths and source
  documentation. Remove obsolete wrappers while retaining useful mathematical
  views. Do not compare law records or demand function equality to justify
  the migration.
- Use the scope and commands in [Testing.md](Testing.md). Broad foundation
  changes need the complete library and relevant regressions; use the full
  Cats tests when many families are affected or the consumer boundary is
  uncertain. Integration checks the exact resulting SHA. Reuse unchanged
  results appropriately; documentation export is a separate task.
- Report the final interface, actual checks and remaining limits. Follow
  [ParallelDevelopment.md](ParallelDevelopment.md) for a frozen handoff and
  preserve the source/result mapping. Do not treat a historical audit as
  acceptance of a changed candidate or newly added mainline consumers.

Use the following change-driven review to catch the recurring failures early.
Select checks for the actual change; this is not a mandate to rerun every
historical audit for each patch.

| Change or risk | Minimum useful evidence before handoff |
| --- | --- |
| Layout or section reorganization | Review the changed source and both language blocks; inspect signatures after `End` when binders move. |
| Implicitness, header order or universe changes | An ordinary importing call, an explicitly selected call, and strict-level clients for the affected roles; inspect the full inferred declaration. |
| Shared parents, relative exports or coercions | Recover the stored components along the intended paths; test competing choices and failure when required data is absent. Do not demand whole-record equality where only projections should compute. |
| Registration or canonical inference | Exercise inference through the real view/projection, selected witness recovery and relevant negative/termination cases. Separate component assembly from packed-object construction. |
| Reconstructed tensor, comparison maps or inverse paths | Apply the comparison in a real naturality/coherence proof, with its actual endpoints; verify selected forward/inverse components and specified equality. |
| Proof opacity or dependent transport | Check the relevant data projection or lifted term in a nonconstant consumer, including an abstract equality witness when it matters. Print Assumptions for affected declarations as appropriate. |
| Component extraction or whole-base packaging | Construct and consume the new bundle, retain different native data/law tokens where meaningful, and check that equality still compares the intended data only. |
| Public rename, module merge or moved notation | Check actual importers and unparenthesized syntax; search the scoped source/docs/tests for retired names and paths, allowing only explicitly historical mentions. |
| Shared foundation or candidate rebased over new theory | Include newly integrated consumers and preserve their fixes; renew affected checks at the resulting SHA rather than reusing the old consumer list. |
| A generator or metadata defect blocks a client | Report a separate prerequisite and preserve the migration checkpoint. After the prerequisite is accepted, validate the affected client; generator and export checks belong to that separate task. |

## Library completion plan

This plan replaces the earlier foundation-first schedule. The historical
inventory below is pinned to its original source base,
[`9bff4f98`](https://github.com/Godalin/rocq-cats/commit/9bff4f982d04157d043ac24f8e3a6f54ba416194):
632 theory modules and 67 handwritten `Class`/`Record` declarations after
excluding comments and Minks commands. All 67 remain assigned: 56 proposed
mathematical-interface migration targets and 11 justified native data/witness
records. Those counts describe that snapshot, not the remaining work today.
Re-scan the actual integrated baseline when implementation starts or resumes.
In particular, the independent End/Coend, Monad/StrongMonad, Arrow/ArrowApply,
Freyd and selected-limit milestones accepted since that snapshot are not a
queue to replay. Check completed modules only for retained gaps or changed
dependencies.

The library order is **application modules first, general constructions next,
shared interfaces after that, and foundational definitions last**. Inside one
module, implement in its local dependency order and accept the whole
mathematical unit with its laws, models and actual consumers. These two orders
serve different purposes. Monoidal is the precedent: the tensor hierarchy,
structured functors and models migrated using the existing native Cat/Fct/Nat
interfaces, without requiring a prior rewrite of those foundations.

The milestones do not assign new session roles or authorize edits to frozen
sources. Minks implementation, inference, examples and export tools remain
outside the mathematical migration. Keep `dc85a239` as a reference for
relevant Cats implementations, not as an accepted baseline or a reason to
include its Minks experiments.

### Scheduling rules and preflight

- **Keep lower interfaces usable.** A module may consume an existing native
  category, functor, map or family. Minks stores these with `over`; a migration
  does not need to recursively convert every imported structure first. Keep
  the actual lower choice and mathematical contract, without introducing
  compatibility-only copies of its operations or laws.
- **Complete a module, not one declaration.** Include fixed-data components,
  complete bundles, operations, main laws/coherence, chosen inverses,
  constructions and actual model/client adaptation. An already migrated
  module needs review only for remaining manual work or changed dependencies;
  do not manufacture a new patch just to mark it visited.
- **Revisit consumers when the boundary changes.** After a lower interface
  migrates, adapt its actual importers and generated base projections in
  that same candidate. Earlier application work supplies model and regression
  evidence; it does not eliminate later necessary adaptation. Avoid changing
  an application's mathematics again merely because its parent was repacked.
- **Keep prerequisites scoped.** The #13-owned computational/universe
  prerequisite is separately coordinated. Use its formally integrated result
  where required and preserve its fixes; dependent work waits for it, while
  independent module work need not wait for all foundations to migrate.
- **Use the current baseline and owner.** Before editing a module, check its
  current source, existing frozen work, new actual consumers and assigned
  owner. Do not replay old native records over later Minks migrations or
  overwrite accepted model computations. A missing generator capability is a
  separate coordinated prerequisite, not permission to expand the module.

The following is the default serial order within each wave. Related units
may proceed independently only under the existing ownership protocol; the
wave table does not enroll sessions or change their roles. A module may
contain several ordinary commits. It is submitted when the coherent unit
and its actual consumers are reviewable, rather than after each thin wrapper.

### Wave A: application modules and models

Use the currently integrated lower interfaces throughout this wave. In
particular, do not start by replacing SetC, Cat, Fct, Nat or coherent families.
A0 is the reference and known-gap review, not a compulsory whole-library
style audit before A1 can start. Skip completed modules unless an identified
gap or a changed dependency calls for work.

| Unit | Complete module scope | Boundary and actual consumer evidence |
| --- | --- | --- |
| A0. Existing structured hierarchies | Review the already-Minks [Algebra/](../../theories/Algebra/), [Monoidal/](../../theories/Cat/Monoidal/), [Applicative/](../../theories/Cat/Applicative/), [Cartesian/](../../theories/Cat/Cartesian/) and [CCC/](../../theories/Cat/CCC/) interfaces against the handwritten workflow. Preserve their existing components and hierarchy. | Finish only identified layout, binder, Section, proof, module or model gaps. Keep the selected tensor/product choices and current whole bases. Monoidal's whole-module treatment is the model for subsequent units. |
| A1. Monad | [Monad/](../../theories/Cat/Monad/), including StrongMonad, Kleisli, Applicative comparison, monoid view, laws and actual setoid models. Adapt relevant Cats work from the frozen range. | Preserve one supplied endofunctor and the selected unit/multiplication. Use existing Fct/Nat, strength and adjunction interfaces. Include Reader/State/Kleisli clients. |
| A2. Computational Arrow | [Computational/Arrow/](../../theories/Cat/Computational/Arrow/), including ArrowApply, contexts, static/dynamic constructions and reconstruction, plus [setoid interpretation](../../theories/Instance/Set/StaticInterpret.v) and actual models. | Use existing Monad, tensor, product/exponential and category interfaces. Include the known named-record/opaque-law StaticInterpret repair and the full actual StaticRepresentation consumer. Keep selected context actions and independent computation-category levels. |
| A3. Freyd | [Computational/Freyd/](../../theories/Cat/Computational/Freyd/), including its fixed pure functor, selected value/computation structure, context action and Arrow round trips. | Keep strict object-boundary equality witnesses and their transports; do not store another category bundle. The entire Arrow/Freyd comparison must continue to use the supplied choices. |
| A4. Day and Prof | [Day/](../../theories/Cat/Day/) and [Profunctor/](../../theories/Cat/Profunctor/) as coordinated application units: kernel choices, operations, maps, units, associators, coherence and monoidal assembly. | Migrate HasDay and finish identified manual Prof work while retaining existing HasCoend/HasEnd. Check actual Day monoid/Applicative and current strong Prof consumers, including specified coend and strength choices. Do not rebuild already-Minks Prof components. |
| A5. Presheaf applications | [relation gluing](../../theories/Instance/Set/RelationGluing.v), [presheaf regions](../../theories/Cat/Presheaf/Region.v), their union/descent applications, and [matching families](../../theories/Cat/Presheaf/Sieve/Matching.v). | Complete DiagramRelation, PresheafRegion and SieveMatching with their actual Gluing/cover consumers. Retain existing sieve and family interfaces; preserve membership witnesses while equality observes the intended values. |
| A6. Kripke/STLC models | [Cat/Presheaf/Kripke.v](../../theories/Cat/Presheaf/Kripke.v), [presheaf exponentials](../../theories/Cat/Presheaf/Exponential.v) and actual [STLC/](../../theories/STLC/) semantic consumers. | Migrate KripkeFunction's application, respectfulness and naturality together. Keep existing relation/candidate, presheaf and reification interfaces; verify function-value computation and the existing head/reduction certificates. |
| A7. Dependent type applications | Review already-Minks [DTT/](../../theories/DTT/) structures and actual [Code/El models](../../theories/Instance/Set/CwF.v), including new selected type structures. | Keep existing FamS/FamF, generic comprehension and arrow-square interfaces. Preserve nonconstant decoding, context-lift and accepted primitive-witness computations. No new patch if the module is already complete. |
| A8. Structured category applications | Review already-Minks [Topos/](../../theories/Topos/), Cart/CCC functors and actual [Gluing/](../../theories/Cat/Gluing/) applications. | Use existing subobject, limit/equalizer, adjunction and comprehension interfaces. Include all actual predicate, quantifier, BC and Gluing comparison consumers present at the candidate baseline. Preserve their weak assumptions and specified inverse factors. |
| A9. Vertex, homotopy and coefficient applications | Review already-Minks [Vertex/](../../theories/Instance/Set/Vertex/), [simplicial/](../../theories/Instance/Set/Simplicial/), [Homotopy/](../../theories/Cat/Homotopy/) and [Groupoid/](../../theories/Cat/Groupoid/) interfaces; migrate [TwoCocycle](../../theories/Cat/Diagram/Cocycle.v) with its actual nerve/cocycle/sphere consumers. | Keep the current lower graph, category, interval and relation interfaces. Preserve stored transports, local fillers, coefficient operations, map-only equality and approved constructor/view names. These are separate coherent owner modules, not one cross-theory rewrite. |

### Wave B: complete general-construction modules

After their application clients have established the required public calls
and computations, migrate each general construction without requiring its
own lower dependencies to migrate first.

| Unit | Complete module scope | Lower interfaces retained for this unit |
| --- | --- | --- |
| B1. End/Coend | [End/](../../theories/Cat/End/) and [Coend/](../../theories/Cat/Coend/): Wedge, chosen end/coend, mediator/map laws, universal construction, index reversal and co-Yoneda, plus actual Day/Prof clients. | Keep current Cat/Fct/Nat, terminal, product/limit and equalizer interfaces. The detailed local sequence is below. |
| B2. Limit/Colimit | [Limit/](../../theories/Cat/Limit/) and [Colimit/](../../theories/Cat/Colimit/), including shape choices, cone/cocone operations, constructions, adjunction clients and actual models. | Keep the existing elementary terminal/product/equalizer/coproduct choices and diagram/functor interfaces. Define the dual through the same opposite theory. |
| B3. Fibration/Comprehension | [Fibration.v](../../theories/Cat/Fibration.v) and [Comprehension.v](../../theories/Cat/Comprehension.v): chosen lifts, display data, induced functors, restriction/transport and actual DTT/Gluing clients. | Keep current ArrowHom, comma, pullback and family interfaces. Preserve actual lift/base-identification witnesses; do not add strict splitting or faithfulness. |
| B4. Adjunction/free interpretation | [Adjunction.v](../../theories/Cat/Adjunction.v), [FreeObject/](../../theories/Cat/FreeObject/) and [Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v), including transposes, units/counits, free diagram interpretation and actual consumers. | Keep current Fct/Nat, graph maps, comma and initial-object interfaces. Preserve supplied natural Hom isomorphisms and independent native Hom levels. |
| B5. Sieve | [Sieve.v](../../theories/Cat/Sieve.v) and its [setoid realization](../../theories/Cat/Presheaf/Sieve/Core.v), with actual matching/descent/filling clients. | Keep current category and presheaf interfaces. Preserve Type-valued membership and generated factorization witnesses. |
| B6. Higher-category theory | [Bicategory/](../../theories/Cat/Bicategory/), including strictness, transport, Cat/Thin/Homotopy models and all coherence laws used by them. | Keep existing ordinary Cat/Fct/Nat and homotopy interfaces. Distinguish invertible higher cells from strict specified equality and retain independent cell/law sizes. |

### End/Coend as the concrete module template

[End/Core.v](../../theories/Cat/End/Core.v) demonstrates why a whole-library
foundation rewrite is unnecessary. HasEnd stores an apex, a Wedge and the
existing is_end witness; end_lift reads the selected mediator. None of that
requires first replacing Cat, Fct or Nat with generated structures.

The local implementation order inside B1 is:

1. Review [End/Wedge.v](../../theories/Cat/End/Wedge.v): put laws on the
   supplied leg family, package the same legs, and adapt wedge operations,
   equality, category and map clients. Preserve leg-only comparison.
2. Migrate [End/Core.v](../../theories/Cat/End/Core.v) as one chosen-structure
   interface with its public Arguments/notation, sections, mediator uniqueness,
   beta/eta, respectfulness, map laws, terminal characterization and selected
   isomorphism witnesses. Keep is_end as the candidate property and end_lift
   computational; classify proof endings by use.
3. Adapt [End/Construction.v](../../theories/Cat/End/Construction.v) and
   [End/IndexReversal.v](../../theories/Cat/End/IndexReversal.v) to that same
   selected interface. Use the current lower products/limits/equalizer
   witnesses; do not simultaneously redesign those theories.
4. Adapt the opposite wrappers and complete [Coend/](../../theories/Cat/Coend/)
   operations, constructions, reversal and Yoneda. Keep one underlying end
   construction and the actual stored opposite-end choice.
5. Adapt and check the existing Day/Prof special-coend clients and meaningful
   model/regression consumers, including competing choices and native
   mediator recovery. Review source layout, bilingual coqdoc and chapters
   across this unit. Submit the complete module boundary, not a standalone
   Class-to-Mixin edit detached from its consumers.

This order is local to a module. It does not prescribe Wedge, Cat, Fct, Nat
or elementary universal choices as separate library-wide prerequisite tasks.

### Wave C: shared interfaces exposed by those constructions

| Unit | Complete module scope | Actual consumer boundary |
| --- | --- | --- |
| C1. Arrow/slice/comma and subobjects | [Arrow/Core.v](../../theories/Cat/Arrow/Core.v), [Slice/Core.v](../../theories/Cat/Slice/Core.v), [Comma/Core.v](../../theories/Cat/Comma/Core.v), [Morphism.v](../../theories/Cat/Morphism.v), [Cat/Presheaf/Elements.v](../../theories/Cat/Presheaf/Elements.v). | Migrate law-bearing morphisms, Mono/Sub and ElementMap; retain native endpoint objects. Adapt the already-migrated comprehension, Gluing, Topos and free-object clients. Preserve the original source-category side maps of CommaHom; their functor images alone need not determine them. |
| C2. Elementary universal choices | [Equalizer.v](../../theories/Cat/Equalizer.v), [Coequalizer.v](../../theories/Cat/Coequalizer.v), [Coproduct/](../../theories/Cat/Coproduct/) and [Pushout.v](../../theories/Cat/Pushout.v). | Migrate the complete respective theory/dual units with their operations and constructions. Revisit Limit/Colimit, End/Coend, Gluing and Topos/quantifier consumers only for the changed boundary. Existing terminal/product/pullback interfaces are already Minks; review identified manual gaps without recreating them. |
| C3. Finite categorical shapes | [Shape/Finite.v](../../theories/Cat/Shape/Finite.v), including finite generation and finite Hom-cover choices and their actual limit clients. | Use the existing Set-level finite-cover and graph interfaces. Migrate this categorical module without first rewriting Set/Finite.v. |
| C4. Coherent families | [Instance/Set/Fam/](../../theories/Instance/Set/Fam/), including fixed/variable base maps, sections, total spaces and their actual CwF/semantic consumers. | Migrate FamS/FamC/FamF/FamMap/SectionS_resp as the coherent family module. Keep current foundational setoid, respectful-map and category/functor interfaces. Verify actual nonconstant transports, not just constant families. |
| C5. Graphs | [Graph/](../../theories/Graph/), including Graph/GraphMap, paths, shapes and actual free-category/diagram consumers. | Keep current SetC/FunS_resp and Cat. Preserve dependent edge endpoints and respectful maps. Do not add a graph parent to Cat solely to share a record layout. |

### Wave D: foundational definitions last

By this stage the application and construction modules expose concrete
constraints on the foundational interface. Change one coherent shared
foundation at a time and adapt all actual importers in its candidate.

| Unit | Complete module scope | Completion evidence |
| --- | --- | --- |
| D1. Set-level operational theories | [Set/Closure/](../../theories/Set/Closure/), [Set/Relation/](../../theories/Set/Relation/) and [Set/Finite.v](../../theories/Set/Finite.v), in their separate closure/context, reducibility and finite-cover units. | Migrate Clos, ContextSystem, IsReducibilityCandidate and HasFiniteCover with actual STLC, closure and finite-shape consumers. Keep raw generated relations, normalization trees and computation certificates native. |
| D2. Functors and transformations | [Functor/Core.v](../../theories/Cat/Functor/Core.v), [Natural.v](../../theories/Cat/Natural.v), [NaturalLaws.v](../../theories/Cat/NaturalLaws.v), with their direct operations and all affected clients. | Preserve fixed-map laws and primary function/component views. Adapt every earlier structured functor and whole-base use, whiskering, selected inverse and actual model; do not reimplement their mathematics. Keep the current Cat and SetC foundations. |
| D3. Categories | [Cat/Core.v](../../theories/Cat/Core.v), ordinary category constructions/models and every affected generated category-parent view. | Preserve selected HomSet, derived Hom/HomEq and independent object/Hom/equality/law levels. Keep the current setoid and respectful-map foundation. Include the full library/full Cats boundary because the impact is global. |
| D4. Setoids and respectful maps | [Set/Core.v](../../theories/Set/Core.v), [Set/Morphism.v](../../theories/Set/Morphism.v), foundational set operations and every actual downstream construction. | Migrate SetC/FunS_resp, preserving carrier/equality independence, selected equality laws, function coercion, Proper rewriting and accepted primitive composition/transport computations. Keep Set free of category dependencies. This is the final broad foundational gate. |

#### Packed inputs for D2 and D3

`HasCat O` selects hom-sets, identities, composition and their laws on the
object type `O`. Pack a choice with `MakeCat O A`. The public operations
of `C : Cat` select `hasCat C` even when a different category structure on
the same object type is in scope. Check reduction and setoid rewriting at
distinct universe levels in [StructureUniverses.v](../../tests/category/StructureUniverses.v).

`IsFct` states the laws on two supplied maps. The left and right tensor
actions use it directly. `HasFct C D` chooses both maps and those laws
together, and `MakeFct` packs one such choice. Keep the functor explicit
in `F X`, `fmap F f` and `isFct F`. The endpoints alone do not select a
functor when several choices share the same source and target.

`Nat` extends `Components`. Its naturality witness depends directly on the
inherited `hasComponents` key. Use the same projection to evaluate `α X` and
to state naturality so that rewriting sees the same term on both paths.
Check that packing a chosen family with `NatOfComponents` and projecting
it back preserves both the family and the supplied witness by reduction.

Use `over` when a theory equips a whole mathematical object with new
structure. For example, `over endofunctor : Fct C C` gives `HasMonad` a
single value with its selected maps and laws. Use `extends`
to share the components of a parent such as `Monad` in `StrongMonad`.
The same distinction applies to a category carrying a terminal object
and products. Keep a common base key across branches that share it.

Before changing either bundle, check that the packed input, its selected
maps and its laws survive projection and relative export by reduction at
independent universe levels. Use `extends` only for registered structures.
If several clients need a shared one-field parent, declare that structure
explicitly with `over`.

#### Specified equality in D4

`MakeSetC A E` pairs a carrier with a chosen `HasEquiv A`. Use
`carrier_equiv X` or `≈S` to read the relation selected by `X`, even if
another equivalence on the same carrier is in scope. Name the equivalence
component of a canonical model when several models would register the
same projection head. Keep pointwise equality directly usable through
`SetCat`. Check both orders of the carrier and witness universes, selected
law reduction and actual rewriting in [Universes.v](../../tests/Universes.v).

`HasResp X Y` stores the function and its preservation witness.
`MakeFunS_resp` packs that component. Coerce the bundle directly to a
function through `func` so that `func_apply_proper` covers the whole
application. A chain of two coercions would introduce a separate rewrite
goal for the intermediate component. Use `func_proper f x y e` when a
computation needs the witness chosen by `f`.

### Wave E: final closure

At [`c6540c96`](https://github.com/Godalin/rocq-cats/commit/c6540c96766cd9b898570f47ac69fe702a63dc77),
all 56 targets from the original inventory are Minks declarations.
Of these, 27 are mixins and 29 are structures.
The 11 remaining handwritten records match the [retention list](#handwritten-declaration-inventory).

| Declarations in `theories/` | Original snapshot | Wave E |
| --- | ---: | ---: |
| Rocq source modules | 632 | 847 |
| Handwritten `Class` | 33 | 0 |
| Handwritten `Record` | 34 | 11 |
| `Minks.Mixin` | 56 | 132 |
| `Minks.Struct` | 34 | 70 |
| Relative exports | 4 | 7 |

The counts exclude comments and generated Rocq declarations. Relative
exports include the new `HasCart`, `HasCC` and `IsRegular` interfaces.
The original `ProfunctorTripleCowedge` now appears as `ProfTripleCowedge`.

A one-off check loaded the declaring modules with `Require` and ran
`Minks.Inspect` on all 209 qualified names. It found 70 structures and
139 mixins, including the seven relative exports. This checks that their
metadata survives module loading. The tests below check the resulting
Rocq interfaces.

Use `@check-library` and `@check-tests` together for the final boundary.
Representative checks cover [selected structures and rewriting](../../tests/category/StructureUniverses.v),
[monad operations with competing instances](../../tests/category/MonadPacking.v),
[shared monoidal components](../../tests/category/MonoidalExports.v),
[explicit regular-category choices](../../tests/category/Regular.v)
and [transport in a nonconstant family](../../tests/dtt/UnitModel.v).

### Handwritten-declaration inventory

This inventory covers the 67 handwritten declarations at `9bff4f98`.
Each name appears once. A migration includes its actual clients.
Review retained records whenever a parent changes.
Plain `Definition is_*` predicates, relation inductives and aliases such as
cones keep their mathematical roles; they are not missing Minks components
merely because they are ordinary Rocq definitions.

| Unit | Handwritten declarations migrated |
| --- | --- |
| A1 | `Monad`, `StrongMonad` |
| A2 | `Arrow`, `ArrowApply` |
| A3 | `FreydCat` |
| A4 | `HasDay` |
| A5 | `DiagramRelation`, `PresheafRegion`, `SieveMatching` |
| A6 | `KripkeFunction` |
| A9 | `TwoCocycle` |
| B1 | `Wedge`, `HasEnd`, `HasCoend` |
| B2 | `HasLimit`, `HasLimitsOfShape`, `HasColimit`, `HasColimitsOfShape` |
| B3 | `HasCartLift`, `Comprehension` |
| B4 | `Adj`, `HasFreeObj`, `GenNat` |
| B5 | `Sieve` |
| B6 | `Bicat`, `IsStrictTwoCat` |
| C1 | `ArrowHom`, `SliceHom`, `CommaHom`, `Mono`, `Sub`, `ElementMap` |
| C2 | `HasEqualizer`, `HasCoequalizer`, `HasCoproduct`, `HasPushout` |
| C3 | `HasFiniteGen`, `HasFiniteHomCover` |
| C4 | `FamS`, `FamC`, `FamF`, `FamMap`, `SectionS_resp` |
| C5 | `Graph`, `GraphMap` |
| D1 | `Clos`, `ContextSystem`, `IsReducibilityCandidate`, `HasFiniteCover` |
| D2 | `IsFct`, `Fct`, `Nat`, `IsNatIso` |
| D3 | `Cat` |
| D4 | `SetC`, `FunS_resp` |

`Clos` denotes the closure operator in [Set/Closure/Core.v](../../theories/Set/Closure/Core.v).
It stores a map and its `IsClos` laws. Raw generated closure relations
remain inductive relations.

| Retained handwritten declaration | Reason and review obligation |
| --- | --- |
| `LiftT` in [Set/Core.v](../../theories/Set/Core.v) | A single-field universe-raising wrapper. Preserve `Lift`/`lower` computation. |
| `is_unique` in [Meta.v](../../theories/Meta.v) | Generic logical/computational witness for a predicate on a supplied value, not a selected hierarchy interface. Preserve the witness projections. |
| `ArrowOb` in [Arrow/Core.v](../../theories/Cat/Arrow/Core.v) | Native dependent endpoint-and-arrow data. C1 covers the commuting morphisms. |
| `SliceOb` in [Slice/Core.v](../../theories/Cat/Slice/Core.v) | Native domain and arrow into a fixed base. C1 covers the morphisms and their laws. |
| `CommaOb` in [Comma/Core.v](../../theories/Cat/Comma/Core.v) | Native two-endpoint and connecting-arrow data. C1 covers the morphisms and their laws. |
| `Chain` in [Chain.v](../../theories/Cat/Chain.v) | Finite vertices and adjacent arrows, with no independent operations or laws. Preserve path evaluation. |
| `Interval` in [Homotopy/Core.v](../../theories/Cat/Homotopy/Core.v) | Native object and two selected endpoints relative to supplied terminal data; no extra laws or global interval choice. |
| `Cocone` in [Diagram/Dual.v](../../theories/Cat/Diagram/Dual.v) | A single wrapper around the opposite cone keeps its chosen transformation. |
| `Cowedge` in [Coend/Wedge.v](../../theories/Cat/Coend/Wedge.v) | A single wrapper around the opposite wedge. Keep the same opposite data. |
| `HeadBetaStep` in [STLC/HeadReduction.v](../../theories/STLC/HeadReduction.v) | An observation certificate for a specified reduction edge, not an operational structure to select. Preserve its small universe and reconstruction. |
| `HeadResult` in [STLC/HeadNormalization.v](../../theories/STLC/HeadNormalization.v) | An algorithm result retaining endpoint, path and terminal observation. Preserve computational witnesses; do not turn it into model selection. |

Retained data records are explicit scoped decisions, not a blanket exemption
for old records. If their mathematical role changes, review that decision
with the corresponding owner. Conversely, absence of a native `Record` is
not sufficient evidence that an existing generated interface meets all
handwritten construction and documentation requirements.

### Definition of whole-library completion

- Every source-pinned target above has migrated or has an explicitly reviewed
  replacement/retention rationale; there are no unassigned mathematical
  interfaces. Recompute the inventory at the final SHA to include interfaces
  added during the work.
- Existing Minks families and all actual models/consumers use the same selected
  data and current public calls, without duplicate operations, compatibility-only
  wrappers, accidental global defaults or obsolete imports/notation.
- Layout, implicitness, Section discharge, bilingual documentation and proof
  transparency have been reviewed together with the mathematical change.
- Exact resulting candidates pass the gates required by
  [Testing.md](Testing.md). Broad foundational/final boundaries include the
  full Cats suite; local editing uses affected targets. Reuse checks for
  unchanged relevant inputs rather than repeating historical inventories.
- Preserve strict universe independence, Type-valued selected witnesses,
  actual setoid rewriting and representative native computations, including
  the nonconstant families and competing choices affected by the migration.
- Report the final accepted source/result SHAs and remaining limitations.
  Completion of the Cats migration makes no claim about Minks implementation,
  formal correctness research or full HTML/PDF export.
