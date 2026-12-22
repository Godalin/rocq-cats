# Minks implementation guide

The [command reference](../../README.md#command-reference) describes what to
write. The [formal specification](../formal-semantics.tex) defines the
judgments and proof obligations. These pages locate the code and tests
for each judgment. Use the rule names to move between them.

## Where to make a change

| If you need to change… | Start here | Check |
| --- | --- | --- |
| Parent arguments, witness sharing or binder order | [Mixin planning](elaboration.md#mixin-planning) | [Inputs](coverage.md#inputs-and-witnesses) |
| Whole bases, field order, names or omitted arguments | [Struct assembly](elaboration.md#struct-assembly) | [Layouts](coverage.md#keys-and-layouts) |
| Key identity, qualified lookup or functor substitution | [State and scope](architecture.md#state-and-scope) | [Keys](coverage.md#keys-and-layouts) |
| Minimal key views, selectors or alias reuse | [Struct assembly](elaboration.md#struct-assembly) | [Key views](coverage.md#views-and-search) |
| Relative interfaces or Section parameters | [Exports](elaboration.md#relative-interfaces) and [discharge](elaboration.md#section-discharge) | [Generation](coverage.md#declarations-and-exports) |
| Which views exist and which become canonical | [View registration](inference.md#registration) | [Views](coverage.md#views-and-search) |
| Why a projection or class goal succeeds | [Projection equations](inference.md#solving-one-equation) and [instance search](inference.md#search) | [Views](coverage.md#views-and-search) |
| How a query checks supplied components | [Diagnostic.v](../../theories/Diagnostic.v) · `check-slots` | [Resolution](../../tests/Resolution.v) |
| What Inspect prints or how a command reaches Rocq | [Module index](architecture.md#module-index) | [Reporting](coverage.md#reporting-and-source-locations) |

For a worked example, follow [RingOps](inference.md#ringops) from a new
declaration to the native Canonical table and a cross-module use.

## Generate from the checked signature

- Use the selected components, their dependencies and ordinary parameters.
  Apply the specified layout and ordering rules for any number of parents.
  An `over` entry stores one keyed value. In a structure, `extends`
  flattens only registered structures. A parent view may provide an
  implicit path only to the primary base.
- A rule must apply to every signature with the same distinguishing feature.
  If a group or ring example exposes a bug, fix the common rule.
- Preserve component identity through renaming and export expansion. Two
  points can share a type and have different keys. An export must select the
  same witnesses as listing its components in order.

## Use Rocq and Elpi

- Generate the Class, Record or map one would write by hand. Let Rocq
  elaborate terms in context, check conversion and infer universes. Preserve
  binder order and explicitness. Explicit header parameters survive even
  when unused; Section discharge generalizes the assumptions the declaration
  uses. Read the resulting telescope.
- Put key selection, dependency closure, ambiguity, layout, relative exports
  and registration policy in Elpi. Index module-scoped declaration metadata
  by Rocq references so module functors substitute them. Share the lookup
  between `extends`, `with` and `Minks.Inspect`.
- Add an OCaml bridge only for a missing host operation. Explain the gap and
  the behavior it preserves beside the bridge. For qualified lookup, OCaml
  reads a closed module in a protected Rocq state; Elpi interprets the
  returned signature. The caller's imports stay in scope as before.

## Check public behavior

Put usage demonstrations in `examples/` and regression checks in `tests/`.
Tests may import examples. Use `Minks.all` in both. Check that a shared
field takes one constructor argument, a qualified parent leaves short
names unopened, and an ambiguous selection fails. For Coercion, Canonical
or instance registrations, check
the selected witness and projection reduction as well as the map's type.

From `minks/`, build the affected example or test, e.g.
`opam exec --switch=rocq-cats -- dune build tests/Modules.vo`.
Use `opam exec --switch=rocq-cats -- dune runtest` for cross-command changes
and check an affected Cats consumer when its interface changes.

## Maintaining the guides

Change the model when the language judgment changes. Keep host APIs,
call order and troubleshooting here. Document nontrivial predicates and
functions at their definitions. Explain what the caller supplies, which
choices survive and when failure lets another rule run. Keep small
accessors together under one comment. Update the command reference for
observable changes and link each new regression from the
[coverage matrix](coverage.md).
The [refactor history](../history/refactor-plan.md) records earlier decisions.
