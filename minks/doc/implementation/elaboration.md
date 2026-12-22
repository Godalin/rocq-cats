# From a command to Rocq declarations

[Implementation guide](README.md) · [Module index](architecture.md#module-index) ·
[Inference](inference.md) · [Rule coverage](coverage.md)

Follow a declaration in source order. The [model](../formal-semantics.tex)
defines the judgments. The names below are entry points in the running
commands. For an unexpected instance or conversion after a successful
declaration, start with [inference](inference.md).

## Command inputs

[Spec.v](../../theories/Spec.v) loads the plugin. [grammar.mlg](../../plugin/grammar.mlg)
installs the two declaration commands and calls [Builtins.register](../../plugin/builtins.ml).
Each Elpi program loads the database header, its builtins and shared files
before the stored facts. [all.v](../../theories/all.v) exports the inspection
command.

Both declaration commands pass a polymorphic header to `open-header`.
The temporary sort `Prop` carries the binder list. The generated record
has its own sort. [syntax.ml](../../plugin/syntax.ml) retains the written
syntax while [elaboration.ml](../../plugin/elaboration.ml) checks applications
in the growing Rocq context. For `@Parent`, `parent_arguments` consumes
ordinary parameters explicitly and skips inherited witness positions.
An ordinary class parameter still occupies an ordinary position.

Rocq owns universe inference and verifies written constraints. For a
difference from a handwritten declaration, compare the header, the field
types and the completed projections in [Universes.v](../../tests/Universes.v).

## Mixin planning

[Mixin.v](../../theories/Mixin.v) implements Parent-Scan, Witness-Share
and Binder-Order.

1. `plan-mixin` opens parents from left to right. Later arguments may
   mention earlier witnesses. `expand-export` exposes an interface's
   components and keeps a local definition for its Class value.
2. `search-plans` explores entire assignments. A requirement can carry
   a registered identity (`origin P`) or a local requirement (`bare H`).
   Only the former persists. [Component.v](../../theories/Component.v)
   checks proposed sharing with `share-comp`.
3. `select-plan` uses the maximal-sharing policy in
   [Selection.v](../../theories/Selection.v). It rejects a tie and replays
   a failed plan for diagnostics if no plan succeeds.
4. `finish-plan` puts the written header first, then orders witnesses by
   dependency, preferring shared ones among ready witnesses. The native
   Class callback retains the written body. `register-mixin` checks the
   resulting witness heads and records the parameter roles.

**Trace.** In [Sharing.v](../../tests/Sharing.v), a bare `HasFlag` could
use either keyed flag. In `SelectedRight`, only the right flag also
supports the required diagonal pair. Choosing the first compatible
binder would miss the complete assignment.

## Struct assembly

[Struct.v](../../theories/Struct.v) keeps the selected variables in scope
through record generation and key registration.

| Stage | Entry point | What to inspect |
| --- | --- | --- |
| Parent applications | `declare-struct`, `scope-parents` | The actual arguments of a shared ancestor must convert on both paths. |
| Stored fields | `resolve-layout`, `merge-parents` | Local whole bases come first. Shared inherited fields precede the other inherited fields, in stable order. |
| Written entries | `add-entries`, `add-batch` | Follow renames, retired spellings and the earlier values substituted in each batch. |
| Existing keys | `reference-key`, `key-inputs`, `supply-deps` | Open the same descriptor as Inspect. Substitute the selected variables in dependency order. Only an implicitly inserted field can be requested again. |
| Argument selection | `resolve`, `selection-message` | Written inputs can name parameters. Omission searches fields and requires one legal tuple. |
| Record | `declare-layout`, [Flat.v](../../theories/Flat.v) | `declare-packed` uses the native record bridge in [records.ml](../../plugin/records.ml). Computed parent views add no stored fields. |
| Publication | `register-keys`, `register-structure` | Origins and the provisional layout are visible while views, packers and exports are built. The completed declaration records the results. |
| Minimal views | [KeyView.v](../../theories/KeyView.v) · `publish-keys`, `minimal-record` | Filter the original layout by the registered dependency closure. An exact match aliases the owner. A strict subset calls `pack-minimal` once. `publish-alias` indexes each rename and its selector together. |

**Trace.** In the [Minks algebra example](../../examples/Algebra.v),
`Monoid` extends `Semigroup` and `UMagma`. Both supply the same `Magma`
components. The constructor takes those fields once. In the
[Cats monoid](../../../theories/Algebra/Monoid/Core.v), the declaration
instead adds `hasUnit` to `Semigroup`. Use the example matching the
parent list you are debugging.

### Identity and compatibility

First resolve the [key origin](architecture.md#keys-and-modules). Then
check compatibility. There are two contexts for that check.

- In one open telescope, `compatible` in [Component.v](../../theories/Component.v)
  compares dependency identities and asks Rocq to convert the field types.
  Mixin and Struct both reach this check through `share-comp`.
- Across declarations, `check` in [descriptors.ml](../../plugin/descriptors.ml)
  closes and aligns the native types over their ordinary parameters and
  dependencies. It reads binder kinds frozen at registration. Subsequent
  `Arguments` changes do not rewrite the first declaration.

In [Commands.v](../../tests/Commands.v), `ReorderedPair` stores the right
flag before the left. The application of `flagComparison` still uses
left then right. Check the application order when diagnosing Key-Reuse
and the layout order when diagnosing export closure.

## Relative interfaces

1. `export-keys` in [Struct.v](../../theories/Struct.v) handles the
   default selection. A written `[]` fixes no components.
2. In [Relative.v](../../theories/Relative.v), `export-selection` and
   `with-export-base` identify a packed base and individual keys.
   `relative-layout` computes the fixed closure and residual fields.
   `emit-relative` rejects overlapping inputs and empty residuals.
3. `declare-relative` builds a Rocq Class. `emit-relative` records its
   virtual expansion using **source projections** for component identity.
   The **Class projections** carry their own hints and search cuts.
4. `relative-source` uses a named view when available or assembles the
   selected base. `relative-packer` reconstructs the source. See
   [instance search](inference.md#search) for automatic extraction.

For `IsMonoid [Magma]` in [Algebra.v](../../examples/Algebra.v), the
remaining fields are associativity, the point and its unit laws. Check
`MonoidToIsMonoid` and `MonoidOfIsMonoid` by projection reduction.

## Section discharge

Explicit header parameters survive even if unused. Rocq generalizes
the Section inputs used by the declaration. A computed parent inside
the record retains inputs used only by that parent application.
Public parent maps are declared separately.

The native callback in [grammar.mlg](../../plugin/grammar.mlg) queues
each generated record for replay after Elpi publishes its metadata.
At `End`, follow `#discharged` in [Struct.v](../../theories/Struct.v).
`refresh-key-header` adds the generalized prefix and rechecks reuse.
`refresh-relative-arguments` adjusts the reassembly functions. The
command retries `find-views` at the discharged indices and runs
[`register-covers`](inference.md#registration) on the new maps.
[Sections.v](../../tests/Sections.v) exercises nested sections.
