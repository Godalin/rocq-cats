# Minks architecture

[Implementation guide](README.md) · [Declaration flow](elaboration.md) ·
[Inference](inference.md) · [Rule coverage](coverage.md)

The commands share a registry of component identities. Elpi selects
components and generates declarations. The plugin connects these decisions
to Rocq's parser, record elaborator, module system and unification hooks.

## Dependencies

Arrows point from caller to dependency. Solid edges include program
composition and host calls. Dotted edges show callbacks or state access.
The module index lists the main entry points.

```mermaid
flowchart TD
  All["all.v"] --> Mixin & Struct & Inspect & Diagnostic
  Diagnostic --> Flat & Selection
  Mixin & Struct --> Selection
  Struct --> KeyView --> Flat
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
  Commands & Inspect & Diagnostic & Search --> Builtins
  Builtins --> Host["Elaboration / Records / Descriptors"]
  Host -.-> Pending
  Builtins -.-> Pending
  Builtins --> Replay & Packing & Projections
  Replay --> Packing
  Replay & Packing --> Query
  Query -. "scope / forward / overlap" .-> Commands
  Packing -.-> Rules["Summary / Libobject"]
  Projections -.-> Rules
  Projections -. "cuts" .-> Hints["typeclass_instances"]
  Hints -. "priorities 1 and 4" .-> Projections
  Projections -. "one candidate" .-> Search
```

## State and scope

| Lifetime | Owner | Contents |
| --- | --- | --- |
| One command | [syntax.ml](../../plugin/syntax.ml) | Written binders, parents, slots and the native Class callback in `Syntax.pending`. |
| One open context | [Component.v](../../theories/Component.v) | Checked fields and their dependencies, read from Rocq's telescope. |
| Module declarations | [Spec.v](../../theories/Spec.v) | Substitutable Elpi facts for declarations, key origins, aliases, binder kinds and named views. |
| Loaded structures | [replay.ml](../../plugin/replay.ml) | A replay token identifies each structure. `Packing.track` indexes projection owners and stored arities on `Require`. |
| Imported rules | [packing.ml](../../plugin/packing.ml) | Exact projection pairs and eligible packing layouts, with key origins for filtering complete forward views. |
| Imported projections | [projections.ml](../../plugin/projections.ml) | Ordered candidates per class head and source, including eligibility for the guarded phase. |
| Caller environment | Rocq | Active coercions, Canonical entries and typeclass hints. |
| One equation | [query.ml](../../plugin/query.ml) | An isolated query can return an anonymous view or packer without declaring a name. |

### Keys and modules

- **Lookup.** `lookup-key` resolves a spelling. `projection-identity`
  follows the registered origin, including after a rename. Distinct
  projections can refer to the same key. Equal field types alone cannot
  identify a key.
- **Qualified access.** If the facts are outside the current scope,
  `Replay.query_in_module` imports the defining module in a protected
  Rocq state. Its short names, coercions and hints stay out of the caller.
  This makes a qualified lookup possible without widening the list of
  structures considered by `find-views`.
- **Functor application.** Rocq substitutes references. The replay token
  triggers `recheck-layout` on a changed structure. A matching module
  signature can still hide different implicit binder modes. The protected
  import for this check excludes `canonicals`. A later view's target
  record may still be loading. Normal import registers the view.
- **Inspection.** `key-descriptor` computes the first owner, binder modes,
  ordered dependencies and closed type on demand. `struct-report` reads
  active registrations from Rocq. A structural conversion stores its
  source, target and map. A key view records the public type and
  selector together with the backing record and stored projection. See the [scope checks](coverage.md#reporting-and-source-locations).

## Module index

Each row gives the caller, the rule to preserve and a place to check it.
Paths under [theories](../../theories) and [plugin](../../plugin) are
relative to the Minks package. Examples and tests use `Minks.all`.

### Commands and Elpi programs

| Module | Responsibility and dependencies | Example |
| --- | --- | --- |
| [all.v](../../theories/all.v) | The native grammar installs Mixin and Struct. `Elpi Export` exposes Inspect and Resolve. | [Modules](../../tests/Modules.v) inspects a qualified parent. |
| [Spec.v](../../theories/Spec.v) | The commands share `metadata`, `lookup-key` and `projection-identity` over DB facts and scoped replay. A rename keeps its origin. | [Modules](../../tests/Modules.v) reuses `Algebra.hasMagma` without opening its module. |
| [Component.v](../../theories/Component.v) | Mixin and Struct use `share-comp` to check dependencies and conversion in one open context. Flat and Inspect also open stored fields using Spec identities. | [Sharing](../../tests/Sharing.v) distinguishes the two flags. |
| [Selection.v](../../theories/Selection.v) | Mixin, Struct and Diagnostic pass feasible candidates to `select-candidate`. It returns none, one or a tie, without generating candidates or errors. | [Sharing](../../tests/Sharing.v) checks both orders of an ambiguous inheritance. |
| [Search.v](../../theories/Search.v) | Two shared hints run `minks.project` on each candidate. It checks hint availability, then requires a determined source or progress that preserves index holes. | [CanonicalPacking](../../tests/CanonicalPacking.v) rejects a missing atom. |
| [Mixin.v](../../theories/Mixin.v) | The grammar invokes `plan-mixin` to expand parents, test sharing plans and order ready witnesses through Component and Selection. `select-plan` diagnoses ties and requests a strict replay when no plan succeeds. | [Sharing](../../tests/Sharing.v), `SelectedRight`. |
| [Struct.v](../../theories/Struct.v) | The grammar invokes `resolve-layout` to merge by origin and add fresh entries. `resolve` diagnoses missing or ambiguous tuples. Flat, Resolve and Relative consume the chosen layout. | [Commands](../../tests/Commands.v) exercises explicit and omitted inputs. |
| [Flat.v](../../theories/Flat.v) | Struct, Resolve and Relative use Component to match layouts and build records and maps. `find-views` considers both declaration orders in the current module. | [ViewMatch](../../tests/ViewMatch.v), `TaggedToPairAt`. |
| [Resolve.v](../../theories/Resolve.v) | Struct calls `generate-views` for forward registrations and reverse patterns. `register-covers` compares named paths at declaration and Section discharge. It shares `register-fields` with Relative. The hook requests forward views by key or a checked packer for an overlap. | [CanonicalPacking](../../tests/CanonicalPacking.v), `SelectedBCOfBC`. |
| [KeyView.v](../../theories/KeyView.v) | `publish-keys` reads each fresh origin's descriptor. `pack-minimal` calls the ordinary record generator on strict subsets. The continuation exposes earlier siblings before publication. | [KeyViews](../../tests/KeyViews.v) checks aliases, scope, parameter modes and registration. |
| [Relative.v](../../theories/Relative.v) | Struct supplies the default or written selection. `emit-relative` closes fixed inputs, builds the residual Class and maps, and registers eligible instances through Resolve and the bridge. | [Algebra](../../examples/Algebra.v), `IsMonoid [Magma]`. |
| [Diagnostic.v](../../theories/Diagnostic.v) | `Minks.Resolve` compares structural [plans](inference.md#resolution-queries). The native check reports the fields Rocq selected. | [Resolution](../../tests/Resolution.v) checks missing and competing witnesses. |
| [Inspect.v](../../theories/Inspect.v) | The public command renders Spec metadata, Component contexts and live Rocq tables. It never reruns the planner. Check which projection each label describes below. | [ComponentInference](../../tests/ComponentInference.v), `Repeated.TwoChoices`. |

### Native plugin

| Module | Responsibility and dependencies | Example |
| --- | --- | --- |
| [grammar.mlg](../../plugin/grammar.mlg) | Spec loads the plugin. The grammar registers builtins, preserves command locations, runs the Elpi programs and schedules Struct rediscovery at Section end. | [Sections](../../tests/Sections.v), `ExtendedLabel`. |
| [syntax.ml](../../plugin/syntax.ml) | Grammar scopes the written header, slot forms, parent applications and Class callback with `with_pending`. Builtins, Elaboration and Records read them during this command only. | [Algebra](../../examples/Algebra.v) batches additive fields. |
| [elaboration.ml](../../plugin/elaboration.ml) | Grammar and Builtins use Rocq implicit statuses and the witness mask in `parent_arguments`. Only ordinary positions consume user arguments, even with `@`. | [Commands](../../tests/Commands.v) supplies explicit parent arguments. |
| [replay.ml](../../plugin/replay.ml) | Builtins query a closed module through Query under `Vernacstate.System.protect`. Replay rechecks substituted identities and calls `Packing.track`. | [Modules](../../tests/Modules.v), `Fail Check Magma`. |
| [builtins.ml](../../plugin/builtins.ml) | Grammar calls `register` once. Typed Elpi conversions pass terms, references and masks to host operations and return declarations, descriptors or search results. | `minks.declare-class` returns the inductive for `HasMagma`. |
| [query.ml](../../plugin/query.ml) | Replay and Packing run a one-input query with a named result in an independent Rocq state. | `minks.local-info`, `minks.forward` and `minks.overlap`. |
| [descriptors.ml](../../plugin/descriptors.ml) | Builtins call `descriptor` to close a field over its header and ordered dependencies for printing and `check`. Rocq compares the reindexed types by conversion. | [Sections](../../tests/Sections.v), `FirstDeclaration.Again`. |
| [records.ml](../../plugin/records.ml) | Grammar and Builtins use native record elaboration for written Classes and packed telescopes with computed fields. `stored_projections` omits computed fields. | [DeclarationAnchors](../../tests/DeclarationAnchors.v) checks generated names via the glob test. |
| [packing.ml](../../plugin/packing.ml) | Layout replay indexes projection owners on `Require`. Builtins index reverse rules on import. Rocq's `Evarconv` hook looks up exact patterns, asks Elpi for forward views and overlaps, and guards the base fallback. | [CanonicalPacking](../../tests/CanonicalPacking.v), `CrossPacking`. |
| [projections.ml](../../plugin/projections.ml) | Index candidates by class and source. `dispatch` ranks direct fields before views and preserves backtracking. Search and Inspect call `enabled` to check the named hint. | [ComponentInference](../../tests/ComponentInference.v), `Dispatch` and `PackedPoint`. |
