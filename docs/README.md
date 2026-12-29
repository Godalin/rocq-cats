# Documentation

## Library and theory

Start with the [library guide](theory/LibraryGuide.md). It maps the main modules
and explains where the abstract constructions meet their concrete models.

| Topic | Guides |
| --- | --- |
| Foundations and diagrams | [Sets and equality](theory/FoundationalSets.md), [small categories](theory/SmallCategories.md), [graphs and free categories](theory/Graphs.md) |
| Algebra | [Three views of a monoid](theory/Monoids.md), [restricting the comparisons to groups](theory/Monoids.md#restricting-the-comparisons-to-groups) |
| Universal properties | [Limits](theory/Limits.md), [duality](theory/Duality.md), [models in sets](theory/SetModels.md) |
| Structured categories | [CCC equations](theory/CCCStructure.md), [universes](theory/StructureUniverses.md), [two-dimensional structure](theory/TwoCategories.md) |
| Computational effects | [Monad, Applicative, Arrow and Freyd categories](theory/ComputationalEffects.md), [recovery](theory/ComputationalEffects.md#what-recovery-preserves), [exchange](theory/ComputationalEffects.md#when-order-is-irrelevant) and [free constructions](theory/ComputationalEffects.md#free-constructions) |
| Syntax and semantics | [CCC and STLC](theory/CCCAndSTLC.md), [families and slices](theory/FamiliesAndSlices.md), [categories with families](theory/CwFDesign.md), [recovering context extension](theory/CwFRecovery.md) |
| Propositional logic | [Calculi and decision procedures](theory/LibraryGuide.md#logic-at-a-glance), [Curry–Howard–Lambek](theory/CurryHowardLambek.md) |

## Development standards

- [Mathematical interfaces](development/HierarchyDevelopment.md) covers declaring components with Minks, shared choices, implicit arguments and instance search.
- [Minks migration workflow](development/MinksMigration.md) covers declarations, proofs and consumers. The [final inventory](development/MinksMigration.md#wave-e-final-closure) accounts for migrated interfaces and retained native records.
- [Rocq source layout](development/CodeStyle.md) covers declarations, line breaks and proofs, including the [notation precedence table](development/CodeStyle.md#notation-precedence). The [abbreviation map](development/Abbreviations.md) records public names.
- [Development checks](development/Testing.md) and [parallel development](development/ParallelDevelopment.md) describe validation and worktree integration.
- [Building the reading editions](development/Documentation.md) gives the commands. [Export requirements](development/ExportRequirements.md) defines the presentation of source coqdoc in those editions.
- [Minks](../minks/README.md) maintains its own [command semantics](../minks/doc/formal-semantics.pdf) and [implementation guide](../minks/doc/implementation/README.md).

## Historical audits

The [interface migration survey](history/BundledInterfaces.md) and
[Monad, Applicative and Arrow audit](history/ComputationAudit.md) retain
source-pinned inventories and validation evidence from earlier revisions.
