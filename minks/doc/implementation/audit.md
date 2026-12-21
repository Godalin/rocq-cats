# Minks implementation audit

The audit follows the [declaration rules](../formal-semantics.pdf).
The examples and regressions check their implementation on Rocq 9.3.
For the reverse lookup, see the [module index and call paths](module-review.md).

## Command and registration order

1. Loading [Spec.v](../../theories/Spec.v) loads the wrapped plugin.
   [grammar.mlg](../../plugin/grammar.mlg) calls
   [Builtins.register](../../plugin/builtins.ml) once before installing
   the commands. [syntax.ml](../../plugin/syntax.ml) holds the written
   inputs only for the duration of a command. [elaboration.ml](../../plugin/elaboration.ml)
   checks arguments and binders in Rocq's current context.
2. Each command accumulates the database header and its builtins before
   the shared specification and [component operations](../../theories/Component.v).
   Mixin and Struct also load [selection](../../theories/Selection.v).
   The database clauses come last. [Inspect](../../theories/Inspect.v)
   reads the same metadata without running candidate selection.
3. In [Struct.v](../../theories/Struct.v), `open-header` elaborates the inputs.
   `declare-struct` scopes the parent applications. `resolve-layout` opens bases,
   merges parents and resolves entries in order. Its continuation
   `declare-layout` declares the [record](../../plugin/records.ml) and
   registers its keys. `register-structure` exposes the layout to view
   generation and relative exports before storing the completed declaration.
   At Section discharge, the command refreshes the header and export
   arguments before retrying discovery in the same module.
4. [replay.ml](../../plugin/replay.ml) queries a closed module in a
   protected state and rechecks substituted keys. It shares the Elpi
   [query runner](../../plugin/query.ml) with [packing.ml](../../plugin/packing.ml).
   [projections.ml](../../plugin/projections.ml) registers and cuts the
   hints chosen by [Resolve.v](../../theories/Resolve.v).

The host uses [descriptors.ml](../../plugin/descriptors.ml) for key
descriptors. Rocq already provides a module named `Keys` in its pretyper.

## Whole bases

[Linear.v](../../examples/Linear.v) keeps the vector group and scalar ring
as two keys and reuses the ring in a field-relative export.
[Bases.v](../../tests/Bases.v) checks reduction of the regular action,
reconstruction of the scalar field, repeated heads, dependency selection,
Section discharge and key conflicts. It checks that neither a parent
conversion nor fixing the primary key promotes a secondary value.
The syntax bridge passes base applications to Rocq alongside parent
applications. Elpi introduces them through the same component telescope
and key registry as `with` entries. A whole base has the same module-scoped key identity as any
other component. An unregistered type after `extends` is rejected.
[NativeParents.v](../../tests/NativeParents.v) also checks that a primitive
projection used as a base has the same head for naming and inspection, and
that the generated coercion reduces to the supplied value.

## Parent order and witness sharing

An ordinary parent supplies an unkeyed `HasFlag`. A virtual parent supplies
`leftFlag` and `rightFlag` of that class. All three have empty argument lists.

Both parent orders are ambiguous: the bare requirement could select either
flag. A dependent requirement can distinguish them: if the bare flag must
also support a diagonal pair and the export has that pair only for its
right flag, the unique fully shared assignment selects the right flag.
A keyed point at an incompatible index does not supply a bare point.
Parent order still determines the scope of explicit references.
The [Mixin planner](../../theories/Mixin.v) opens the elaborated header,
reads the registered parent shapes and builds each sharing assignment as a
checked Elpi context: one variable per inherited binder and one local
definition per export view. The plan holds the same component list as a
Struct context, with binder names beside it, and closes it the same way.
Each component is the same record as a Struct field, whose identity class
is a list of typed atoms: `origin P` for a registered projection and `bare H`
for a witness requirement of mixin head `H` local to this declaration. A `bare` atom is never registered or stored; it
joins an origin only when the plan under construction shares that requirement
with an inherited component, and a keyed requirement never merges with another
component merely because both have the same head.
[Elaboration](../../plugin/elaboration.ml) checks the ordinary
arguments of each written parent in that context, so a later parent can use
an earlier witness. A second use of an identity must have a type the first
binder's type converts to. Finding the component of the same identity is a
separate step from sharing it. Struct parents and Mixin requirements share
through [`share-comp`](../../theories/Component.v). It checks dependency
identities, then Rocq conversion, and adds the new identities to the class.
Each command keeps its own lookup and naming. A failed check rejects the Mixin plan, so the
generated class needs no separate check binders. Struct and Mixin
call [`select-candidate`](../../theories/Selection.v). Struct requires a
unique legal candidate. Mixin requires a unique inclusion-maximal sharing. The selected
plan is ordered, externed under the header and appended to it; the native
Class declaration retains the user's field body.
[Sharing.v](../../tests/Sharing.v)

Struct enters Elpi the same way. The command passes the header as a
polymorphic constant declaration of sort `Prop`; Elpi opens its binders and
asks the host to elaborate the parent applications and mixin heads in order
under them, threading one evar map. A structure without written binders has
an empty header. The Elpi context already declares the header's universe
levels, so neither command declares levels on its behalf.

## Component identity: what is stored where

A key is identified by its declaring module and original name. Reuse checks
its descriptor. The projection and position of a field can vary between
structures without changing its key.

| Question | Current source of the answer |
| --- | --- |
| Which declaration does a spelling select? | [Elpi name lookup](../../theories/Spec.v) uses visible keys and qualified module lookup. An alias names a projection, not a new key. |
| Which components supply a field's arguments, and in what order? | [Component.v](../../theories/Component.v) opens the actual constructor telescope at the parent instance as a checked context: one variable per stored field, annotated with its canonical origin, current key, retired spellings and mixin head. A field's dependencies are the earlier variables occurring in its Rocq type; no separate dependency description is stored. Each packed field records its key and spelling history. Reading the current constructor after Section discharge therefore includes every generalized parameter. |
| Do two different projections denote the same component? | At [registration](../../theories/Struct.v), Elpi records each stored projection and its canonical origin. Inheritance, structural views and Mixin sharing use this relation, not the visible-name index or an OCaml identity comparison. |
| Is a later declaration compatible with the first? | Rocq identifies the origin projection’s owner; its position among stored projections gives the field index. Elpi retains the declared binder kinds and derives the identity list in stored-projection order. The check aligns ordinary binders and dependency identities and asks Rocq to compare the closed types by conversion. A set of input keys alone cannot distinguish swapped arguments. The host check ([descriptors.ml](../../plugin/descriptors.ml)) and the Elpi [`compatible`](../../theories/Component.v) apply the same judgment in different scopes: components of one identity are compatible when their dependencies have the same identities, in the same positions, and their types convert. `compatible` compares two uses inside one checked context; Key-Reuse compares a field of a new structure with the first declaration, closed over its own header and dependencies. Neither derives identity from types or names. |

Temporary queries against the compiled [command](../../tests/Commands.v) and
[Section](../../tests/Sections.v) fixtures distinguished three cases:

- Both `PairedFlags` and `ReorderedPair` expose the ordered inputs
  `[leftFlag, rightFlag]` for `flagComparison`, despite the field reordering.
- `copiedFlag` and the originating projection of `FlagA.sharedFlag` are
  different Rocq references with the same component identity.
  `FlagB.sharedFlag` has a different identity. Likewise, a child of the
  module functor application `BoolItems.Items` has a distinct projection
  selecting the same key as the applied module's projection.
- After `End PointedFamily`, the field type of `hasLabel` refers to the
  generalized parameter `B`, which `Minks.Inspect` prints as `param:B`.
  It is an ordinary parameter of the header, not another component key.

The projection-origin relation uses substitutable Rocq references and is
available during the declaring command as well as after import. Closed-module
lookup uses the same protected import mechanism as declaration metadata.
[Commands.v](../../tests/Commands.v) and [Sections.v](../../tests/Sections.v)
check origins across aliases, functor application, inheritance and discharge.
[Key inspection](../../theories/Inspect.v) resolves visible spellings, aliases
and projection paths through the same origin relation. It groups the paths by
origin and qualifies ambiguous names. For computations in Elpi,
[`key-descriptor`](../../theories/Spec.v) returns the first owner, canonical
key, ordinary binder modes, direct and transitive component identities, and
the current Rocq field type closed over those binders. The type is obtained
on demand, not stored in the database. Inspection and reuse checking pass
only registration entries to [OCaml](../../plugin/descriptors.ml), which
uses the same descriptor function to print or compare the native types
without sending them through Elpi.

The first declaration is recorded once, not replaced by a compatible reuse.
Later `Arguments` commands do not change its registered binder kinds.
Section discharge extends the header snapshot with the new prefix and rechecks
uses, including whole bases. When a module functor
is applied, Rocq's substitution hook carries only the structure reference;
Elpi checks the substituted layout against the actual argument's origins.
This matters even when the Rocq module signature matches: the actual record
can have different implicit parameters. See [Modules.v](../../tests/Modules.v)
and the nested Section tests in [Sections.v](../../tests/Sections.v).

The relative-export closure and the key descriptor use different orders.
For `ReorderedPair`, fixing `flagComparison` retains its prerequisites in
layout order (right, left), while the field application still takes (left,
right). Key reuse instead aligns dependency binders by component identity
before comparing the actual field types. Likewise, the discharged parameter
of `hasLabel` belongs in its ordinary header, not its component context.
The [descriptor](../../plugin/descriptors.ml) reads those references from
the constructor it must already reindex for Rocq conversion; it does not
need a second stored dependency graph.

## Relative interfaces

- **With-Assembly.** A diagonal pair selects the flag introduced in its batch
  even with two older flags in scope. A ring similarly selects addition.
  Argument diagnostics distinguish available fields from parameters and show
  competing selections under the names visible at the entry.
  [Commands.v](../../tests/Commands.v)
  [Sharing.v](../../tests/Sharing.v)
- **Export-Fix.** Fixing `hasMagma` fixes carrier, equivalence and multiplication
  in order. Fixing packed `Magma` gives a different telescope. Both recover
  the supplied point by reduction; repeated keys fail. [Sharing.v](../../tests/Sharing.v)
- **Fix-Compose.** For an arbitrary monoid, fixing its magma and then its
  selected point gives the same point, associativity witness and unit-law
  witness by conversion as fixing both directly. On an arbitrary ring, the
  two staged exports recover the stored additive and multiplicative unit laws;
  exchanging their point indices fails. The general statement for nested
  closed selections remains open. [AlgebraChecks.v](../../tests/AlgebraChecks.v)
- **Export-Common.** The bare export of a `LabelledSort` child fixes both
  inherited fields and fails because none remain; `[]` takes both as constructor arguments. A parentless
  structure has no inherited fields to fix. [NativeParents.v](../../tests/NativeParents.v)
- **Expansion.** At the same universe instance, `HasMonoid A` and the ordered
  parents `IsSemigroup A, IsUnitAt A` give convertible mixin parameter types.
  The struct constructors take convertible fields in the same order and
  recover the same witnesses. Reversing the parents puts the point and its
  laws before associativity. The fixed-magma case compares fields on its
  projected carrier. Each declaration retains its own type and parents.
  [Presentations.v](../../tests/Presentations.v)

## Rule coverage

| Rules | Implementation and evidence | Coverage or outstanding obligation |
| --- | --- | --- |
| WF-Decl, WF-Extends, Mixin-Ext, Parent-Scan | [Mixin grammar](../../plugin/grammar.mlg), [parent arguments](../../plugin/elaboration.ml), [Mixin planner](../../theories/Mixin.v), [Sections.v](../../tests/Sections.v) | Parent applications take Rocq terms. [Sharing.v](../../tests/Sharing.v) checks convertible applications in both commands and rejects ill-typed arguments. Mixin inheritance inserts witnesses. [NativeParents.v](../../tests/NativeParents.v) checks dependent and unused Struct header indices, named implicit parent arguments, function coercions, and the generated parent and relative maps. |
| Input-Name, Args-Check, WF-With, Args-Infer, WF-Omit | [Struct.v](../../theories/Struct.v), [Selection.v](../../theories/Selection.v), [Sections.v](../../tests/Sections.v) | Explicit arguments distinguish ambient inputs from field keys. Omitted tuples are enumerated over fields and checked by Rocq. The completed declaration is checked again. |
| Univ-Inst, Struct-Univ, Univ-Assemble | [native record declaration](../../plugin/records.ml), [Mixin planner](../../theories/Mixin.v), [Universes.v](../../tests/Universes.v) | Tests exercise open and closed mixin universe binders, shared levels and conflicting instances. Handwritten and generated records agree on an inferred field bound, an incompatible field instance, and a strict constraint supplied only by the header. |
| Witness-Share, Binder-Order | [Mixin.v](../../theories/Mixin.v), [Component.v](../../theories/Component.v), [Selection.v](../../theories/Selection.v), [Sharing.v](../../tests/Sharing.v), [Commands.v](../../tests/Commands.v) | The examples cover keyed and unkeyed sharing, repeated direct parents, and inherited exports indexed by convertible functions. Incompatible indices fail even when the body ignores the witnesses. Among ready witnesses the implementation prioritizes shared entries. All declared header binders precede the inherited entries. |
| Whole-Base, Key-New, Key-Reuse, Parent-Inst | [Spec.v](../../theories/Spec.v), [descriptors.ml](../../plugin/descriptors.ml), [replay.ml](../../plugin/replay.ml), [NativeParents.v](../../tests/NativeParents.v), [Sharing.v](../../tests/Sharing.v) | Named keys include their declaring module. [Commands.v](../../tests/Commands.v) exercises qualified lookup, reuse, and independent same-name witnesses. Key reuse checks the whole ordinary telescope and the selected dependency identities. Independent views preserve renamed fields by conversion. Repeating a parent argument keeps both selected points and the path based at the first. |
| Parent-Union, Ancestor-Agree, Struct-Pack | [Component.v](../../theories/Component.v), [Struct.v](../../theories/Struct.v), [Sections.v](../../tests/Sections.v) | Parent applications specialize inherited components. Rocq conversion checks the elaborated inputs of a shared ancestor. Merging the parent contexts identifies fields only by meeting identity classes; fields of different identity stay distinct even with equal types. A merged field must agree on its dependency identities and be convertible. After local bases, packing puts components shared by several direct parents first. Empty parents contribute zero fields. [NativeParents.v](../../tests/NativeParents.v) checks that branches using the same key for a native type and its transparent alias share one field, including for a polymorphic family at the same index. Distinct variable indices are rejected. |
| Expand-Field, With-Assembly | [Struct.v](../../theories/Struct.v), [Component.v](../../theories/Component.v), [Sharing.v](../../tests/Sharing.v) | Entries are processed in order. One resolution procedure serves mixin arguments and the fixed inputs of an export: a written list is checked by Rocq; an omitted list enumerates components with the required mixin head and dependency identities, and Rocq selects the unique well-typed assignment. Both export forms bind the remaining fields in order, substitute earlier selections and check the constructor application. Tests cover key and projection arity and duplicate keys. |
| Export-Fix, Export-Common, Export-Form, Export-To, Export-Of | [Relative.v](../../theories/Relative.v), [Algebra.v](../../examples/Algebra.v), [Sharing.v](../../tests/Sharing.v) | Selection closure and transparent extraction and packing work in the examples above. Packed-base exports register the same virtual mixin interface as field-key exports. The regressions extend and assemble `IsMonoid M`, check its selected point, and reject duplicate batch keys. [Sections.v](../../tests/Sections.v) also exercises projections of a parameterized packed base. [ViewMatch.v](../../tests/ViewMatch.v) checks an independent packed base with permuted indices and a renamed field. [Commands.v](../../tests/Commands.v) rejects distinct module keys with identical names and types. |
| Parent-To, Parent-Of, Projection-Name | [Flat.v](../../theories/Flat.v), [Resolve.v](../../theories/Resolve.v), [Struct.v](../../theories/Struct.v), [Algebra.v](../../examples/Algebra.v) | Declared ancestor maps rebuild selected fields. Declared ancestor packers take missing components. [Commands.v](../../tests/Commands.v) rejects repeated and inherited keys even with a projection alias, and checks that a fresh key stores a second witness of the same class. |
| WF-Compare, View-Match, View-Explicit | [Flat.v](../../theories/Flat.v), [Relative.v](../../theories/Relative.v), [Commands.v](../../tests/Commands.v) | Discovery checks strict component inclusion and checks the candidate term with Rocq. Export declarations generate no inter-interface views. Target fields are aligned with source components by identity class; target indices are then inferred from the aligned field types. [ViewMatch.v](../../tests/ViewMatch.v) checks both declaration orders for an independent three-key layout, reordered indices after parent instantiation, and a missing target index. A packed export and its view also mix a section assumption with a header parameter and drop the unused section assumption at discharge. The resulting views reduce to the original projections. The same test checks discovery after nested discharge, preservation of an occupied view name, and retry after a later export rejects the command. |
| Coerce-Parent, Inst-Field, Inst-Export, Inst-Assemble, Canon-View | [Resolve.v](../../theories/Resolve.v), [Relative.v](../../theories/Relative.v), [Commands.v](../../tests/Commands.v) | Direct parent views request coercions when they preserve the primary base. Every mixin projection is an instance. [ViewMatch.v](../../tests/ViewMatch.v) checks canonical registration for base-preserving covers, including late insertion, Section discharge and distinct target indices. Earlier registrations survive later insertion. [Modules.v](../../tests/Modules.v) checks qualified projection inference for an indirect ancestor and an independent subset without importing either module. [CanonicalPacking.v](../../tests/CanonicalPacking.v) checks the native table and tests indirect inference under both elaboration and `apply`, selecting a later key of the same class without changing the default instance. Packed fields and anchored exports try a determined source first. Only fields may introduce residual goals via the progress check, and relative projections and assembly retain their priorities. [NativeParents.v](../../tests/NativeParents.v) checks the dependent witness selected through explicit headers and discharged Sections. [ComponentInference.v](../../tests/ComponentInference.v) checks assembly from first component keys and cuts on the reverse projection path. Global inference coherence remains open. |
| Canon-Pack, Canon-Extend, Canon-Overlap, Inst-Progress | [Resolve.v](../../theories/Resolve.v), [Search.v](../../theories/Search.v), [CanonicalPacking.v](../../tests/CanonicalPacking.v) | The [Rocq hook](../../plugin/packing.ml) indexes eligible projections. Elpi resolves overlap from the current signatures and uses [one packer](../../theories/Flat.v) for both anonymous and named plans. Tests check both directions of a parameterized overlap after Section discharge and module aliasing, require staging for dependent holes, check transparent aliases and native precedence, compare both diamond paths, reject missing witnesses and distinguish a delegated projection from a user derivation. See [registration and search](canonical-packing.md). |
| Section-End | [mixin parameter roles](../../theories/Spec.v), [Sections.v](../../tests/Sections.v), [Commands.v](../../tests/Commands.v) | Nested discharge, import, applied parent views and relative reassembly have executable cases. Preservation for every input used only by hierarchy metadata still needs an argument. |

The `RenamedKeys` module checks both orders of the ring diamond, competing
explicit renames, a packed-base export after a second rename, retired-key
rejection and persistence after section discharge. [AlgebraChecks.v](../../tests/AlgebraChecks.v)

[Commands.v](../../tests/Commands.v) checks positional `@Parent` applications,
shared and extra witness positions, explicit and implicit class parameters,
and Rocq's generalization of a free index in an anonymous instance binder.

## Source declaration metadata

Native generated projections and range-bearing declarations have separate glob
entries. Authored names retain their ranges. Generated constructors, views,
packers and relative interfaces use the originating structure
name, including views inferred at Section discharge. Rocq-Elpi emits record
and projection entries for auxiliary records; Minks supplies their constructor
entries from the registered inductives.

[DeclarationAnchors.v](../../tests/DeclarationAnchors.v) and
[Glob.v](../../tests/Glob.v) cover native and Elpi-generated metadata.
The exporter shifts byte positions past inserted markup. HTML retains named
destinations; for LaTeX, references to declarations sharing a position link to
coqdoc's first destination there, without modifying the compiled glob files.

## Proof obligations and research directions

1. **Formation.** Assume Rocq resolves references, types user terms, checks
   conversion and admits the universe constraints. Generated names must be
   fresh. Minks establishes scope, dependency closure, unique selections
   and agreement along parent paths.
2. **Generation.** Derive the types of classes, records, projections and
   parent and relative maps from a checked signature. Correct typing of
   generated bodies and reduction to the selected components are conclusions
   of Gen-Preserve. Rechecking an example establishes one instance.
3. **Registration.** Minks decides eligibility; acceptance depends on Rocq
   and the environment. Later Canonical and instance searches need their
   own coherence argument. Relative decomposition and Fix-Compose can be
   stated as fieldwise substitution theorems independently of search.

A translation to dependent records would track the key selected by each
projection, including fields of the same type. The proposed CwF interpretation
studies closed sublayouts and relative interfaces under substitution. The
proof method remains open. [Language specification](https://github.com/Godalin/rocq-cats/issues/50) ·
[Categorical interpretation](https://github.com/Godalin/rocq-cats/issues/51)

## Registration and module scope

Each export records its Rocq class, packed base, fixed and remaining
components, constructor and origin projections. A fixed field or ancestor
view identifying the source enables an extraction instance. Remaining mixin
fields all provide instances. The caller names the reassembly function.
For a nonempty fixed selection, its final argument can be inferred or
supplied by position. [NativeParents.v](../../tests/NativeParents.v)
checks both forms under explicit headers and after Section discharge.
At `End`, the generator reapplies Rocq's generalized argument lists
so their arity bounds include the new explicit parameters.
Export-to-export views and the proposed Trans command are unimplemented.

[ComponentInference.v](../../tests/ComponentInference.v) checks generated
constructor instances and their search cuts for [#54](https://github.com/Godalin/rocq-cats/issues/54).
It covers overlapping exports, dependent fields, missing components, repeated
keys and recursion at smaller indices. Two exports with independently chosen
witnesses for the same pair of inputs exercise backtracking to a common pair
and rejection when their admissible pairs are disjoint. The monoidal consumer checks that a
symmetric interface supplies the exact choices used by the monoid category.
Cut each export projection followed by its own constructor. An extraction
requires a determined source. The repeated-field tests check packed and exported
projections, including a later law whose earlier counterpart is fixed.
The `PackedPoint` and `ExportedPoint` sections remove one hint at a time
and check the labels returned by `inspect-lines` against the selected
witnesses. [Modules.v](../../tests/Modules.v) checks the base and parent
view labels before and after importing the module.
The local restriction instance in the overlap test illustrates how adding a
direct interface-to-interface hint can introduce a separate search cycle.

Mixin headers, packed field names, relative interfaces and opened key names use
regular Elpi clauses. Component contexts are read from Rocq when needed and
are not stored. Inheritance, assembly and inspection share declaration
metadata indexed by Rocq reference, including after functor substitution.
Qualified lookup reads that data in a protected Rocq state. OCaml checks
contextual key descriptors by conversion and on Section discharge.
[Modules.v](../../tests/Modules.v) checks a qualified diamond before
import and after re-export.
