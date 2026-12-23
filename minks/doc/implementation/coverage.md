# Rule coverage

[Implementation guide](README.md) · [Declaration flow](elaboration.md) ·
[Inference](inference.md) · [Formal specification](../formal-semantics.tex)

Search for a rule name from the specification. Each row identifies a
source entry point and representative executable evidence on Rocq 9.3.
The last section separates unimplemented commands and open proof obligations
from these checks.

## Inputs and witnesses

| Rule | Start in | Regression |
| --- | --- | --- |
| WF-Decl, WF-Extends | [Grammar](../../plugin/grammar.mlg), [Elaboration](../../plugin/elaboration.ml) | [Commands](../../tests/Commands.v) checks positional `@Parent`, implicit class parameters and generalized indices. |
| Mixin-Ext, Parent-Scan | [Mixin](../../theories/Mixin.v) · `inherit-parent` | [Sharing](../../tests/Sharing.v) exercises parent terms that use earlier witnesses and rejects ill-typed arguments. |
| Witness-Share, Binder-Order | [Mixin](../../theories/Mixin.v) · `select-plan`, `finish-plan` | [Sharing](../../tests/Sharing.v) checks ambiguous flag choices, a unique diagonal assignment in both orders and incompatible indices. |
| Input-Name, Args-Check, WF-With | [Struct](../../theories/Struct.v) · `spelling-term`, `check-written` | [Commands](../../tests/Commands.v) distinguishes ordinary parameters and in-scope fields and rejects invalid inputs. |
| Args-Infer, WF-Omit | [Struct](../../theories/Struct.v) · `resolve`, [Selection](../../theories/Selection.v) | [Sharing](../../tests/Sharing.v) and [Commands](../../tests/Commands.v) distinguish missing, unique and ambiguous tuples. |
| Univ-Inst, Struct-Univ, Univ-Assemble | [Records](../../plugin/records.ml), [Flat](../../theories/Flat.v) | [Universes](../../tests/Universes.v) compares inferred bounds, incompatible instances and explicit header constraints with handwritten declarations. |

## Keys and layouts

| Rule | Start in | Regression |
| --- | --- | --- |
| Key-Close | [Spec](../../theories/Spec.v) · `reference-key`, [Struct](../../theories/Struct.v) · `supply-field` | [KeyClosure](../../tests/KeyClosure.v) checks shared dependencies, repeated roles, aliases, constructor order and ordinary inputs across Section discharge. |
| Whole-Base | [Struct](../../theories/Struct.v) · `resolve-layout` | [Bases](../../tests/Bases.v) checks primary and secondary bases, repeated heads, function application, minimal views and dependent functions in exports. [NativeParents](../../tests/NativeParents.v) covers primitive projections and transparent aliases. |
| Key-New, Key-Reuse | [Spec](../../theories/Spec.v) · `key-descriptor`, [Descriptors](../../plugin/descriptors.ml) · `check` | [Commands](../../tests/Commands.v) compares `FlagA` and `FlagB`, aliases and reordered dependencies. [Modules](../../tests/Modules.v) checks substituted layouts. |
| Key-Rename | [Struct](../../theories/Struct.v) · `share-names`, [KeyView](../../theories/KeyView.v) · `publish-alias` | [AlgebraChecks](../../tests/AlgebraChecks.v) covers both diamond orders, competing renames, retired keys, a packed export and Section discharge. |
| Parent-Inst, Ancestor-Agree | [Struct](../../theories/Struct.v) · `scope-parents` | [NativeParents](../../tests/NativeParents.v) accepts convertible applications at the same index and rejects distinct indices. |
| Parent-Union, Struct-Pack | [Component](../../theories/Component.v) · `share-comp`, [Struct](../../theories/Struct.v) · `merge-parents` | [Sections](../../tests/Sections.v) and [NativeParents](../../tests/NativeParents.v) exercise shared fields, empty parents and specialized applications. |
| Expand-Field, With-Assembly | [Struct](../../theories/Struct.v) · `add-entry`, `add-batch` | [Sharing](../../tests/Sharing.v) selects a flag from the batch despite older flags. [Commands](../../tests/Commands.v) checks arity and duplicate keys. |

## Declarations and exports

| Rule | Start in | Regression |
| --- | --- | --- |
| Parent-To, Parent-Of, Projection-Name | [Resolve](../../theories/Resolve.v) · `generate-views`, [Flat](../../theories/Flat.v) · `projection-id` | [AlgebraChecks](../../tests/AlgebraChecks.v) checks selected projections and [NativeParents](../../tests/NativeParents.v) checks applied views and packers. |
| Export-Fix, Export-Common | [Struct](../../theories/Struct.v) · `export-keys`, [Relative](../../theories/Relative.v) · `relative-layout` | [Sharing](../../tests/Sharing.v) compares a fixed key with a packed base. [NativeParents](../../tests/NativeParents.v) contrasts a bare export that leaves nothing with `[]`. |
| Export-Form | [Relative](../../theories/Relative.v) · `declare-relative`, [Mixin](../../theories/Mixin.v) · `expand-export` | [Presentations](../../tests/Presentations.v) compares the virtual expansion with explicit components in both parent orders. |
| Export-To, Export-Of | [Relative](../../theories/Relative.v) · `emit-relative`, `relative-packer` | [ViewMatch](../../tests/ViewMatch.v) uses a packed base with permuted indices. [NativeParents](../../tests/NativeParents.v) checks positional and inferred reassembly arguments. |
| Section-End | [Struct](../../theories/Struct.v) · `#discharged`, [Relative](../../theories/Relative.v) · `refresh-relative-arguments` | [Sections](../../tests/Sections.v) checks nested discharge. [ViewMatch](../../tests/ViewMatch.v) checks newly available maps and occupied names. |

## Views and search

| Rule | Start in | Regression |
| --- | --- | --- |
| Key-View | [KeyView](../../theories/KeyView.v) · `minimal-record`, `publish-view` | [KeyViews](../../tests/KeyViews.v) checks module substitution, Section discharge, late insertion, collisions and live registration. [Cats ring tests](../../../tests/algebra/Ring.v) check six key roles, a whole base and nested operations with distinct keys. |
| WF-Compare, View-Match, View-Explicit | [Flat](../../theories/Flat.v) · `inferred-term`, `find-views` | [ViewMatch](../../tests/ViewMatch.v) checks both declaration orders, missing indices, projection reduction and rollback. |
| Coerce-Parent, Canon-View | [Resolve](../../theories/Resolve.v) · `register-covers`, `factored-view` | [ViewMatch](../../tests/ViewMatch.v) checks late insertion, distinct target indices and the live tables. [Modules](../../tests/Modules.v) exercises qualified forward lookup without opening either module. |
| Canon-Extend | [Resolve](../../theories/Resolve.v) · `pack-from-parent`, [Packing](../../plugin/packing.ml) · `select` | [CanonicalPacking](../../tests/CanonicalPacking.v) checks the exact parent, native precedence, diamonds and repeated keys. |
| Canon-Overlap, Canon-Pack | [Resolve](../../theories/Resolve.v) · `overlap-plan`, [Packing](../../plugin/packing.ml) · `bare_base` | [CanonicalPacking](../../tests/CanonicalPacking.v) checks both overlap directions, alias reduction, missing witnesses and dependent holes that require staging. |
| Inst-Field, Inst-Export, Inst-Assemble | [Resolve](../../theories/Resolve.v) · `register-fields`, [Relative](../../theories/Relative.v) · `emit-relative` | [ComponentInference](../../tests/ComponentInference.v) checks cuts, repeated fields, smaller recursive indices and backtracking to common witnesses. |
| Inst-Relative | [Relative](../../theories/Relative.v) · `relative-inference`, [Search](../../theories/Search.v) · `supplied-interface` | [ComponentInference](../../tests/ComponentInference.v) contrasts omitted and visible fixed inputs, exact instances, staging, removal and circular rules. |
| Inst-Progress | [Search](../../theories/Search.v), [Projections](../../plugin/projections.ml) | [CanonicalPacking](../../tests/CanonicalPacking.v) checks repeated projections, distinct sources, open indices, disabled hints and productive user derivations. |

**Shared dispatch.** [ComponentInference](../../tests/ComponentInference.v)
checks equal-priority overrides, priority 2, convertible indices under
distinct keys and source precedence over generated and user views.
Both elaboration and `typeclasses eauto` can backtrack into a view
after a dependent check fails. Its `ProjectedInput` example checks
selection through a second index with a convertible base, primitive
and parameterized ordinary projections, hint removal and incompatible
parameters. [Modules](../../tests/Modules.v)
checks a discharged projection through a module functor before and after
import, local removal and restoration. Its `ReusedOrigin` example checks
forward lookup when a functor argument reuses an existing component.

**Cats consumers.** [Ring](../../../tests/algebra/Ring.v) checks the
[RingOps example](inference.md#ringops) through notation, rewriting and
`apply`. [Algebra](../../../tests/algebra/CanonicalPacking.v) checks two
operations and homomorphisms. [CanonicalMonoidal](../../../tests/category/CanonicalMonoidal.v)
checks both parents and a shared tensor. [Cocycle universes](../../../tests/cocycle/map_recovery/Universes.v)
checks independent coefficient levels after projection inference.

## Reporting and source locations

- [Resolution](../../tests/Resolution.v) checks the read-only query in
  [Diagnostic](../../theories/Diagnostic.v). It covers fixed export inputs,
  aliases, incompatible indices, later dependencies that disambiguate
  earlier choices, and incomparable residual sets. It compares structural
  plans with native instance selection and reverse coercion, including
  a cast that uses a projection under a different key. A missing
  input or a hypothetical source must never solve the native goal.
- [Inspect](../../theories/Inspect.v) reads the inspected projections.
  In [ComponentInference](../../tests/ComponentInference.v), removing a
  hint on `Two` leaves the corresponding hint on `TwoChoices` active,
  and conversely. [Modules](../../tests/Modules.v) checks the labels of
  `MagmaToSetC` before and after import.
- [DeclarationAnchors](../../tests/DeclarationAnchors.v) and
  [Glob](../../tests/Glob.v) check generated names against the command's
  source range. [Records](../../plugin/records.ml) emits the native entries.
  The exporter preserves HTML names and maps shared LaTeX positions to the
  first coqdoc destination without changing compiled glob files.

## Open work

- **Specified only.** Trans-Export describes a requested conversion
  between relative interfaces. There is no `Minks.Trans` command.
  [Commands](../../tests/Commands.v) checks that pairwise maps are absent.
  Existing component assembly is covered under Inst-Assemble.
- **Examples only.** Gen-Preserve and Fix-Compose remain proof obligations.
  [AlgebraChecks](../../tests/AlgebraChecks.v) compares staged and direct
  selections for monoids and rings, including failure for exchanged indices.
  A successful reduction checks the selected fields in that example.
- **General proofs.** See “Statements for formal proof” in the
  [model](../formal-semantics.tex) for determinacy, relative decomposition,
  path coherence and global inference. The local search guards do not
  establish termination with arbitrary external instances.
  [Language design](https://github.com/Godalin/rocq-cats/issues/50) ·
  [Categorical interpretation](https://github.com/Godalin/rocq-cats/issues/51) ·
  [Component inference](https://github.com/Godalin/rocq-cats/issues/54).
