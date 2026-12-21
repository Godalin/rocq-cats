# Minks module review

[Issue #64](https://github.com/Godalin/rocq-cats/issues/64) reviews
[`e165b656`](https://github.com/Godalin/rocq-cats/tree/e165b656/minks).
The [audit](audit.md) starts from rules. This index starts from the
11 Rocq files and 10 plugin sources in the production Dune targets.
The two Dune files wire the plugin and preprocess `grammar.mlg`.

**Recommendation.** Keep the split from #63. The reporting fixes below
use existing Rocq tables and leave inference unchanged.

## Dependencies and state

Arrows point from caller to dependency. Solid edges include program
composition and host calls. Dotted edges show callbacks or state access.
The tables below give the detailed dependencies.

```mermaid
flowchart TD
  All["all.v"] --> Mixin & Struct & Inspect
  Mixin & Struct --> Selection
  Struct --> Relative --> Resolve
  Resolve --> Search & Flat
  Mixin & Struct & Inspect & Flat --> Component
  Component & Search --> Spec
  Spec -.-> DB["minks.flat.db"]
  Spec --> Grammar["grammar.mlg"]
```

The second graph shows calls across the language boundary. The first
graph omits redundant import edges, including Struct loading Mixin for
qualified queries.

```mermaid
flowchart LR
  Grammar --> Builtins
  Grammar -.-> Pending["Syntax.pending"]
  Grammar -.-> Commands["Mixin / Struct"]
  Commands & Inspect & Search --> Builtins
  Builtins --> Host["Elaboration / Records / Descriptors"]
  Host -.-> Pending
  Builtins -.-> Pending
  Builtins --> Replay & Packing & Projections
  Replay & Packing --> Query
  Query -. "scope / overlap" .-> Commands
  Packing -.-> Rules["Summary / Libobject"]
  Projections -.-> Hints["typeclass_instances"]
  Hints -. "external hints" .-> Search
```

`Spec.v` loads the plugin once. Each declaring command accumulates
the DB header, builtins and Elpi files before the stored facts.
`Syntax.pending` lasts one command. The DB stores module-scoped facts.
Rocq owns declarations, canonical projections and hints. The separate
packing index stores exact projection pairs and eligible layouts.
An overlap term lasts one unification request.

## Module index

Each row gives the caller, the rule to preserve and a place to check it.
Paths under [theories](../../theories) and [plugin](../../plugin) are
relative to the Minks package. Examples and tests use `Minks.all`.

### Commands and Elpi programs

| Module | Responsibility and dependencies | Example |
| --- | --- | --- |
| [all.v](../../theories/all.v) | Clients load Mixin, Struct and Inspect here. Only Inspect needs an `Elpi Export` because the grammar installs the other two commands. | [Modules](../../tests/Modules.v) inspects a qualified parent. |
| [Spec.v](../../theories/Spec.v) | All three commands use `metadata`, `lookup-key` and `projection-identity` over DB facts and scoped replay. A rename keeps its origin. | [Modules](../../tests/Modules.v) reuses `Algebra.hasMagma` without opening its module. |
| [Component.v](../../theories/Component.v) | Mixin and Struct use `share-comp` to check dependencies and conversion in one open context. Flat and Inspect also open stored fields using Spec identities. | [Sharing](../../tests/Sharing.v) distinguishes the two flags. |
| [Selection.v](../../theories/Selection.v) | Mixin and Struct pass feasible candidates to `select-candidate`. It returns none, one or a tie, without generating candidates or errors. | [Sharing](../../tests/Sharing.v) checks both orders of an ambiguous inheritance. |
| [Search.v](../../theories/Search.v) | Hints from Projections run `minks.project`. It checks hint availability, then requires a determined source or progress that preserves index holes. | [CanonicalPacking](../../tests/CanonicalPacking.v) rejects a missing atom. |
| [Mixin.v](../../theories/Mixin.v) | The grammar invokes `plan-mixin` to expand parents, test sharing plans and order ready witnesses through Component and Selection. `select-plan` diagnoses ties and requests a strict replay when no plan succeeds. | [Sharing](../../tests/Sharing.v), `SelectedRight`. |
| [Struct.v](../../theories/Struct.v) | The grammar invokes `resolve-layout` to merge by origin and add fresh entries. `resolve` diagnoses missing or ambiguous tuples. Flat, Resolve and Relative consume the chosen layout. | [Commands](../../tests/Commands.v) exercises explicit and omitted inputs. |
| [Flat.v](../../theories/Flat.v) | Struct, Resolve and Relative use Component to match layouts and build records and maps. `find-views` considers both declaration orders in the current module. | [ViewMatch](../../tests/ViewMatch.v), `TaggedToPairAt`. |
| [Resolve.v](../../theories/Resolve.v) | Struct calls `generate-views` for forward registrations and reverse patterns. `register-covers` compares named paths at declaration and Section discharge. It shares `register-fields` with Relative. The hook requests forward views by key or a checked packer for an overlap. | [CanonicalPacking](../../tests/CanonicalPacking.v), `SelectedBCOfBC`. |
| [Relative.v](../../theories/Relative.v) | Struct supplies the default or written selection. `emit-relative` closes fixed inputs, builds the residual Class and maps, and registers eligible instances through Resolve and the bridge. | [Algebra](../../examples/Algebra.v), `IsMonoid [Magma]`. |
| [Inspect.v](../../theories/Inspect.v) | The public command renders Spec metadata, Component contexts and live Rocq tables. It never reruns the planner. Check which projection each label describes below. | [ComponentInference](../../tests/ComponentInference.v), `Repeated.TwoChoices`. |

### Native plugin

| Module | Responsibility and dependencies | Example |
| --- | --- | --- |
| [grammar.mlg](../../plugin/grammar.mlg) | Spec loads the plugin. The grammar registers builtins, preserves command locations, runs the Elpi programs and schedules Struct rediscovery at Section end. | [Sections](../../tests/Sections.v), `ExtendedLabel`. |
| [syntax.ml](../../plugin/syntax.ml) | Grammar scopes the written header, slot forms, parent applications and Class callback with `with_pending`. Builtins, Elaboration and Records read them during this command only. | [Algebra](../../examples/Algebra.v) batches additive fields. |
| [elaboration.ml](../../plugin/elaboration.ml) | Grammar and Builtins use Rocq implicit statuses and the witness mask in `parent_arguments`. Only ordinary positions consume user arguments, even with `@`. | [Commands](../../tests/Commands.v) supplies explicit parent arguments. |
| [replay.ml](../../plugin/replay.ml) | Builtins query a closed module through Query under `Vernacstate.System.protect`. Grammar installs a `Libobject` token for rechecking substituted identities. | [Modules](../../tests/Modules.v), `Fail Check Magma`. |
| [builtins.ml](../../plugin/builtins.ml) | Grammar calls `register` once. Typed Elpi conversions pass terms, references and masks to host operations and return declarations, descriptors or search results. | `minks.declare-class` returns the inductive for `HasMagma`. |
| [query.ml](../../plugin/query.ml) | Replay and Packing run a one-input query with a named result in an independent Rocq state. | `minks.local-info`, `minks.forward` and `minks.overlap`. |
| [descriptors.ml](../../plugin/descriptors.ml) | Builtins call `descriptor` to close a field over its header and ordered dependencies for printing and `check`. Rocq compares the reindexed types by conversion. | [Sections](../../tests/Sections.v), `FirstDeclaration.Again`. |
| [records.ml](../../plugin/records.ml) | Grammar and Builtins use native record elaboration for written Classes and packed telescopes with computed fields. `stored_projections` omits computed fields. | [DeclarationAnchors](../../tests/DeclarationAnchors.v) checks generated names via the glob test. |
| [packing.ml](../../plugin/packing.ml) | Layout replay indexes projection owners on `Require`. Builtins index reverse rules on import. Rocq's `Evarconv` hook looks up exact patterns, asks Elpi for forward views and overlaps, and guards the base fallback. | [CanonicalPacking](../../tests/CanonicalPacking.v), `CrossPacking`. |
| [projections.ml](../../plugin/projections.ml) | Builtins install patterned external hints and cuts in Rocq's hint DB. Section replay rebuilds the pattern. Search and Inspect call `enabled` to check the named hint. | [ComponentInference](../../tests/ComponentInference.v), `PackedPoint`. |

## Three traces against the [formal rules](../formal-semantics.tex)

1. **Mixin.** In `Sharing.SelectedRight`, either flag alone could satisfy
   `HasFlag`. Only the right flag also supplies the diagonal pair.
   `search-plans` checks whole assignments before `select-plan` picks the
   unique inclusion-maximal sharing (Witness-Share). `finish-plan` puts
   ready shared witnesses first (Binder-Order). The Class callback keeps
   the written body. `register-mixin` checks witness heads before
   `record-fact` publishes the roles. No local bare identity persists.
2. **Struct and export.** In `Algebra.Monoid`, `merge-parents` shares
   the Magma fields of Semigroup and UMagma by identity (Parent-Union).
   `declare-layout` creates one record, then registers keys and aliases.
   `register-structure` makes the layout temporarily visible, generates
   views and packers and records the views. For `IsMonoid [Magma]`,
   `with-export-base` fixes the Magma projections. Associativity, the point
   and unit laws remain (Export-Fix). `emit-relative` creates the Class,
   registers its virtual expansion and emits `MonoidToIsMonoid` and
   `MonoidOfIsMonoid`. Only then is the complete packed row published.
   At Section-End, `#discharged` refreshes the header and relative arguments
   and retries local view discovery.
3. **Inference.** In `CanonicalPacking.CrossPacking`, checking
   `(L : Right Y)` with `L : Left Y` leaves the target pack unknown.
   Native canonical search has precedence. There is no exact ancestor pair
   (Canon-Extend). `Packing.projected` passes two projections to
   `minks.overlap`. Elpi checks the common domain and mapping by origin,
   verifies that only a leaf is missing and calls `pack-fields`
   (Canon-Overlap). Rocq fills the missing right witness for that mapping.
   The competing `other` mapping is ignored. Without the witness the check
   fails. The base fallback (Canon-Pack) cannot override a coercion path.

**Projection search.** For `HasA S` in `Repeated.PackedPoint`,
`register-fields` has registered both projections in reverse order.
`Projections.install` gives a determined source priority 1 and a stored
field's guarded retry priority 4. `solve` in Search consults the named hint
before either route. `Remove Hints` therefore lets the right projection
win. Relative projections use priority 2. Constructor assembly at priority
3 requires the first key of each residual class head in the full layout
and cuts projection followed by assembly (Inst-Field through Inst-Progress).
These priorities never decide which components a view copies.

## Findings and follow-up

- **Keep the two compatibility checks.** `compatible` in Component works
  with variables in one open context. `Descriptors.check` compares two
  closed declarations, including ordinary binding kinds and transitive
  dependencies (Key-Reuse). Sharing their representation would require
  exporting a second telescope across the bridge. Both use Rocq conversion.
- **Keep layout and inference separate.** Mixin orders witness dependencies.
  Struct puts fields shared by multiple parents first, retaining parent
  order within each part. Both use `share-comp`. Resolve decides which
  keys can be copied. Packing handles the current equation, transparency
  and coercion paths. Its arity test only filters requests before Elpi
  checks the shared parameters. Keep the hook and the common `pack-fields`.
- **Keep discovery local for now.** `find-views` in Flat enumerates
  `flat-structure Here` (View-Explicit). Importing `Ring.Core` makes
  `RingOps` available for lookup without adding it to the current module's
  candidates. Cross-module discovery would need a rule for scope, name
  ownership and duplicates. Check both declaration orders in ViewMatch,
  qualified access in Modules and Section-End before changing it.

### Inspect in the caller's scope

At the review baseline, packed labels predicted instance eligibility from
the layout. Export labels queried the source projection used for component
identity. Both reports now pass the inspected record's own projections to
`projection-line` in stored field order. The two queries below concern the
same key in [ComponentInference](../../tests/ComponentInference.v).

| Locally removed hint | `Two` left label | `TwoChoices` left label |
| --- | --- | --- |
| None | instance | instance |
| `Two_leftPoint` | explicit | instance |
| `TwoChoices_leftPoint` | instance | explicit |

View metadata keeps the source, target and map. The report checks
Rocq's coercion and canonical tables independently. In
[Modules](../../tests/Modules.v), qualified lookup finds `MagmaToSetC`
before import. Only after import does Rocq insert the coercion.
