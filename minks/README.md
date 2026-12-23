# Minks

Minks generates flat, universe-polymorphic Rocq structures from registered
mixins. The independent Dune package is `rocq-minks`. Import
[`Minks.all`](theories/all.v) to use its commands.

A mixin adds operations or laws over selected dependencies. A structure
packs those components in a parameter context. An export fixes part of
the structure and presents the rest as a relative interface. Generated
declarations preserve the component selected for each dependency.

For the language model and its proof obligations, see the
[formal specification](doc/formal-semantics.pdf) ([source](doc/formal-semantics.tex)).
For implementation changes, start with the [source and test index](doc/implementation/README.md).

## Design principle: choose components once

A relative interface describes the selected components on a fixed base.
A complete bundle carries the base as well.

- **Building a model.** Define the individual operations and laws first.
  Register the intended defaults as ordinary Rocq instances. When Minks
  can already assemble a relative interface, use a transparent `Definition`
  if the assembled value needs a name.
- **Using a model.** Assume the smallest interface the theory needs.
  An existing relative interface can supply its fields directly. When
  several choices share a base, select the intended witnesses explicitly.

For example, in [Algebra](examples/Algebra.v), `IsRingOps` fixes both
multiplication and addition. An existing `IsRingOps` witness supplies
the additive inverse. If you are defining that inverse, provide its
`HasInverse` instance directly. Otherwise Rocq may search for a
multiplication just to recover an operation that depends only on the
additive structure.

[Design TODO: Minks Derive](https://github.com/Godalin/rocq-cats/issues/59)
tracks possible command support for this manual convention; no such command
is implemented.

## Quick start

```coq
From Minks Require Import all.

Minks.Mixin HasPoint {A : Type}
  :=
  { point : A }.

Minks.Mixin HasSecondPoint (A : Type)
  extends HasPoint (A := A)
  :=
  { second_point : A }.

Minks.Struct Pointed
  over carrier : Type
  with  hasPoint : HasPoint [carrier].

Minks.Struct TwoPoints
  extends Pointed
  with  hasSecondPoint : HasSecondPoint [carrier, hasPoint]
  exports HasTwoPoints [carrier],
          HasSecondPointOn [hasPoint].

Minks.Inspect TwoPoints.
```

`HasSecondPoint` takes `A` and an implicit `HasPoint` witness. `TwoPoints`
stores one carrier and those two selected mixins. `HasTwoPoints` fixes only
the carrier, while `HasSecondPointOn` fixes the carrier and the first point.

## Command reference

### Module scope

- `Require A` makes qualified declarations and keys available to
  `over`, `extends`, `with`, and `Minks.Inspect`. A qualified parent contributes
  its flattened fields and ancestor views. Looking it up preserves the
  caller's imports.
- `Import A` opens short names in the current scope. If `B` exports
  `A`, importing `B` also opens those names. The component identity
  rules below resolve collisions between imported keys.

### `Minks.Mixin`

```text
Minks.Mixin Name binders
  [extends ParentApplication, ...]
  [: ResultSort]
  := [Constructor] { fields }.
```

- **Declaration.** The command defines a Rocq typeclass and records its
  direct parent mixins, ordinary parameters, and the arguments of each
  inherited witness. The body uses Rocq class fields and their usual
  attributes. Both commands accept Rocq's backtick class binders, including
  implicit braces and explicit parentheses. Rocq names anonymous instances
  and generalizes eligible free indices. All of these are ordinary header
  parameters, even when the class itself is a registered mixin.
- **Parent applications.** Each parent must be a registered mixin or a
  relative interface exported by `Minks.Struct`. Declare
  the child's ordinary parameters in its header or the enclosing section.
  Supply any Rocq term of the expected type, using header binders, section
  variables, and witnesses or local views introduced by earlier parents.
  For example, in `extends HasPoint nat, AtValue point`, the second parent
  can use the point selected by the first. A later parent cannot supply an
  earlier argument. Pass explicit arguments by position
  and implicit ordinary arguments by name, as in
  `Parent (A := option A) (fun x => x)`. The child uses the explicitness of its own
  binders at call sites. `extends` accepts these parent applications with
  optional universe instances. In `extends @Parent A x`, pass every
  ordinary parameter by position, including implicit ones. Inherited
  witnesses are still supplied by Minks and take no argument here.
- **Inherited witnesses.** Minks inserts the direct and transitive parent
  witnesses as implicit typeclass parameters. Read parents from left to right. Repeating a direct
  parent and reaching it through several paths both share one compatible
  witness. Match by mixin and key, then let Rocq check the selected witness
  at every required application, including indices with transparent aliases.
  Distinct explicit keys keep distinct witnesses. Consider all parents when
  assigning bare requirements to keys. Keep an independent witness when no
  compatible key can supply it. If more than one maximal sharing assignment
  typechecks, reject the declaration rather than choosing by visit order.
  Repeated uses of one key must agree even when the body ignores them.
- **Relative parents.** Supply the fixed parameters of an exported class as
  ordinary arguments. Minks visits its remaining fields in constructor
  order and inserts their component witnesses. The selected dependency
  arguments and keys determine which other inherited witnesses are shared.
  Distinct component keys within the export remain distinct. A new parameter
  introduced by a key takes its spelling; a name collision is an error, not
  a request to add a numeric suffix. Sharing an existing parameter does
  not introduce another name. The class
  body can refer to the assembled value by the usual lower-initial parent
  name, such as `hasMonoid` for `HasMonoid`. This local definition uses the
  exported constructor and adds no argument at call sites.
- **Parameter order.**
  1. Emit all binders written in the child's header, in their declared order
     and with their original explicitness. If a header binder needs a chosen
     structure, declare that choice earlier in the header or enclosing section.
  2. Read parents from left to right. For each parent, visit its inherited
     witnesses and then its own witness. For a relative parent, visit its
     remaining components instead.
  3. Append each inherited entry once all its inherited dependencies are
     in scope. Among ready entries, prefer shared entries and break ties
     by first encounter.
- **Universes.** The declaration uses Rocq's universe-polymorphism setting
  and universe syntax. An explicit universe declaration on the child
  fixes its universe parameter order. An explicit parent instance, such as
  `HasEquiv@{u e} A`, supplies the levels to use for that parent. Explicit
  instances for a shared witness must agree wherever both paths specify a
  level. Rocq infers the remaining levels and constraints.
- **Sections.** Inside a section, a parent application can name a visible
  section assumption. At each `End`, Rocq generalizes the assumptions used
  by the class, including those used by its inherited witness types.
  They become ordinary parameters before the previous binders, including
  assumptions whose types are registered mixins. Only the declaration's
  `extends` clause supplies direct parents. Subsequent applications read
  the Rocq type and implicit arguments for all ordinary binders. For example, a section `Context {A : Type}` can introduce
  a parent argument that is later supplied as `(A := B)`. Nested sections
  discharge one at a time. Importing the module preserves this information.
- **Output.** Use `Minks.Inspect Name.` to see the direct dependencies and
  the full parameter order, one parameter per line under its binder name.

### `Minks.Struct`

```text
Minks.Struct Name binders
  [over key : baseType, ...]
  [extends Parent ordinaryArg ..., ...]
  [with entry, ...]
  [exports Interface [parameterKeyOrStructure, ...], ...].
```

Each clause is optional and accepts a comma-separated list. The clauses
appear in the order shown. The brackets around a clause above indicate
optional syntax. The key lists inside `with` and `exports` use literal
square brackets. [Reverse packing](doc/implementation/inference.md)
uses the declared parents and component keys. It requires no attributes.

#### Whole bases and flattened parents

Use `over` to keep a value intact. Use `extends` to inherit the components
of a registered structure. A native type and a Minks structure have the
same meaning after `over`. Each entry binds one ordinary component key.
It creates no extra wrapper, parent edge or packing function.

```coq
Minks.Struct LModule
  over vectors : AbGroup, scalars : Ring
  with  hasScalarAction : HasScalarAction [scalars, vectors]
  exports ModuleOn.

Minks.Struct VectorSpace
  extends LModule
  with  [scalarComm, scalarInverse] : IsField [scalars].
```

Here `M : LModule` can be used as an `AbGroup`. Write
`LModule_scalars M` to select its ring. The two values can have different
carriers. `VectorSpace` keeps the same ring and action and adds just the
missing field structure. See [Linear.v](examples/Linear.v).

#### Fields and dependencies

- **Base arguments.** Use `Type`, a named type with the argument syntax
  of `extends`, or a parenthesized Rocq type expression. Rocq elaborates
  the expression under the header. For example, `over member : (A → Type)`
  stores a predicate. When it is primary, `P x` applies the predicate of
  the packed value `P`. Dependent functions such as `(∀ x : A, B x)`
  work the same way. Each primary base, including the primary base of
  a generated key view, must admit a Rocq coercion. A bare parameter
  such as `(A)` with `A : Type` has no target class.
  Separate entries may use the same head and even the same arguments.
  Key identity, freshness and renaming follow the ordinary rules below.
  Use `with` for a registered primitive or exported mixin.
- **Parent arguments.** Use `extends @Parent A x` to pass all parameters
  of a registered structure positionally, including implicit ones.
  For example, `@CartFct C D TC PC` supplies both categories followed by
  the chosen terminal object and binary products of the source.
- **Parent layout.** Only a registered Minks structure can follow
  `extends`. It contributes its instantiated fields. To store a type or
  record directly, write `over carrier : Type` or `over category : Cat`.
  The base occupies one field. To share a base, reuse its key
  at a compatible type in the same parameter context, or inherit it
  from a common structure.
  Every registered structure records one identity entry per field.
  Inheritance and inspection reject missing or inconsistent entries. An empty structure records an empty table.
  An empty parent list contributes zero fields.
- **Component identity.** A named key belongs to its declaring Rocq module.
  An unqualified typed binding first reuses a key declared in the current module, then
  looks for a unique visible key of that name. `Import` and `Require
  Import` open a module's keys; `Require` alone leaves them qualified.
  If no key is visible, the binding declares one in the current module.
  Multiple visible origins require qualification. A type mismatch on a
  selected key is an error. Thus `A.hasEquiv` and `B.hasEquiv` may
  select independent components.
  Write `with A.hasEquiv : HasEquiv` to reuse that key explicitly;
  subsequent selections in the structure use its local spelling `hasEquiv`.
  Inheritance and expansion with the original export keys preserve identity.
  The first declaration of a key registers its
  complete ordinary parameter telescope, its selected field dependencies,
  and its field type. An independent structure can use the key in the same
  context. Binder names may change. Parameter order, binding kinds, and
  dependency keys must agree, and Rocq checks the field types by conversion.
  Unused header parameters count. Two roles of the same type can use
  different keys. For example, applying a two-point parent at `X X` keeps
  both point fields and every law's selection.
- **Existing keys.** Write `with isSemigroup` to request the registered
  component and all its dependencies. In [Algebra](examples/Algebra.v)
  this gives `carrier, hasEquiv, hasMagma, isSemigroup`. No parent or
  extra law is requested. Mix references with ordinary entries, for
  example `with hasMagma, hasMagma as op, isSemigroup, extra : HasPoint`.
  A reference must resolve to one visible origin. Several renames of that
  origin agree. Qualify ambiguous names with their module.
  The written header matches the final ordinary parameters in order,
  including binding kinds. A missing prefix must come from a unique
  ordered selection of Section assumptions. Open Section inputs retain
  their identities. If two variables fit, use a typed entry with explicit
  inputs, such as `selected : HasPoint [A]`.
- **Local freshness.** A written key must be fresh among inherited fields,
  retired names and earlier entries in the current declaration. Applying a
  parent specializes its existing fields. Writing a new `with` entry,
  including a batch from an export, checks the key in the current
  declaration context. Give the batch new keys when that context changes.
  Rocq finalizes the binding kinds of generalized Section variables at
  `End`; key registrations are checked again with the discharged telescope.
- **Projections.** The default name is `Name_key`. The form
  `key as projection : Mixin` names the projection of the new entry.
  Dependencies, exports and freshness checks use the original key.
- **Renaming a key.** `old as new` changes the public key of the same field.
  Later entries, exports and descendants use `new`. The old spelling is
  reserved on this branch. A parent view still reads the field through
  its original projection. When parents share a field, an explicitly
  renamed spelling wins over its original in either parent order. Among
  competing renamed spellings the first parent wins. All other spellings
  remain reserved. Unrelated fields cannot claim a renamed or retired key.
- **Field and constructor order.**
  1. Store each local `over` base once in source order.
  2. Visit direct parents from left to right. Traverse each parent's
     flattened fields in order and merge matching keys. Place components
     common to two or more direct parents before the other inherited
     components, keeping their first-encounter order within each group.
  3. Process `with` entries from left to right. For an existing key visit
     each dependency depth first, siblings in canonical key order, before
     the key itself. Reuse compatible fields by identity. A dependency
     inserted implicitly may itself be requested once later, without
     moving it. `MakeName` takes the fields in the resulting order.
- **Argument resolution.** At a typed `with` entry, the available fields are
  the `over` bases, inherited fields and preceding entries in `with`.
  A bracketed argument list can also name a declaration parameter or a
  visible section assumption.
  A name shared by an assumption and a field is ambiguous. Omitted lists
  search fields only. A bracketed argument list specifies every argument of the mixin in the
  order shown by `Minks.Inspect`, including implicit witnesses. An ordinary
  parameter can use any available field of the right type. A mixin witness
  must also match the registered mixin and the dependency keys selected for
  its earlier arguments. With brackets omitted, Minks checks the candidate
  lists in Rocq. It selects the unique well-typed list. With no match the
  diagnostic lists the expected Rocq binders in order, the available fields,
  and the in-scope parameters. With several matches it also shows two
  well-typed argument lists using the field names visible at that entry.
  An invalid explicit list is displayed alongside the expected binders.
  The same diagnostics apply to fixed inputs of exported mixins.
- **Instances.** Every written structure registers its mixin fields,
  including repeated occurrences of a class. Two shared hints try packed
  projections. Priority 1 requires a determined source. If ordinary
  matching fails, a stored projection in the goal can supply its pack.
  For example, a law for `S`'s operation can come from `S` even when
  the goal names the same base through a different structure. Rocq
  must still accept every argument of the law.
  When the goal indices identify one pack by its stored
  projections, Minks tries that structure's own fields in layout order
  before following views. For example, if `S : Large` has two points,
  declaring a smaller structure that shares only the second point leaves
  the first point as the default for `HasPoint S`. A later goal can still
  force another choice. Without a unique source, Minks keeps the usual
  class order. Priority 4 reduces the projected evidence.
  A user instance declared after loading Minks wins a tie with either
  hint, even if the structure is declared later. For example, priority 1
  can override direct selection, while priority 2 lets it run first.
  The fallback rejects a bare unresolved
  witness and leaves an active projection of an unknown interface to its
  own hint. Every hole in the resulting goal indices must also occur
  in the reduced evidence. Only that evidence introduces subgoals. Removing
  the named hint disables both routes.
  When the exact role matters, name the projection.
  Field selection during declaration still checks for ambiguity.
- **Universes.** Rocq declares a polymorphic record with the assembled
  fields. A written universe binder fixes the order of its named levels
  and supplies its constraints to Rocq. Without a binder, the levels,
  their order and constraints are inferred as for a handwritten record.

#### Minimal key views

Each fresh key `k` has a public type `ViewK` and a selector `ViewK_k`.
For example, in [Algebra](examples/Algebra.v), `ViewHasMagma` is a
transparent name for `Magma`. Renaming `hasMagma` to `hasMul` gives
`ViewHasMul` and `ViewHasMul_hasMul` the same record and projection.
The independent addition key `hasAdd` has its own view.

1. Take the key and all its dependencies in the first owner's layout
   order. Keep its written parameter modes and universe declaration.
   Rocq generalizes the Section inputs used by each record at `End`.
2. If this covers the owner, alias it and its stored projection.
   Otherwise generate a flat record with the selected fields and a
   `MakeViewK` constructor. Whole bases participate like all other keys.
   There is no recursive generation. Reuse and later equivalent
   structures leave the original view in place.
3. A rename publishes transparent names for the original view. The
   selector works even when the stored projection has a custom name.
   In `extends` and export selections a view denotes its backing record.
   Generated parent APIs use the backing record's name.
4. New records support ordinary discovery, primary-base coercion and
   forward inference. Their selectors add no typeclass hints, preserving
   the owner's instance order. They do not participate in overlap or
   bare-base packing. A multiplication alone cannot supply an addition
   of the same type. Aliases retain the original record's behavior.
5. Capitalize an initial ASCII lowercase letter after `View`. Names
   belong to the declaring module. If another origin's generated view
   already occupies the name, use Rocq's fresh suffix. A conflict with
   a user declaration fails the command. Use `Minks.Inspect` on the key
   or the public type to see the backing record and selector.

#### Ordinary parameters in headers and sections

Minks requests primitive projections for mixins, packed structures and
relative interfaces. On Rocq 9.3, native record and class
declarations inside a Section use
ordinary projections if their parameter list contains a local definition
(including a generated parent view). This avoids incorrect projection types
after section discharge ([Rocq #22761](https://github.com/rocq-prover/rocq/issues/22761))
without adding a constructor argument or dropping the view.

- The header gives the record's full parameter telescope in declaration
  order. For example, `Minks.Struct Tagged (A : Type)` retains `A`
  even when every field is independent of it. Parentheses declare explicit
  inputs and braces declare implicit inputs. Minks elaborates parent and
  field applications in this local binder context. Rocq generalizes used enclosing
  section assumptions before the header. A relative class takes the ambient
  inputs it uses; packing back into the record takes all its indices.
  `Minks.Inspect` reads the ordinary parameters and field arguments from
  the discharged constructor. In field lists, `param:B` refers to the
  ordinary binder `B`.
- Bracketed field inputs such as `[A]` name a parameter, a section
  variable or a component key by its spelling, so each spelling must denote
  one object. A Struct parameter therefore needs a name, distinct from the
  other parameters, the enclosing section variables and the component keys
  in scope. A Mixin header has no such inputs: its parameters occur only in
  Rocq terms, which follow Rocq's scoping rules, so a Mixin accepts the
  repeated or shadowing parameter names that Rocq accepts.
- In a later section, `extends LabelledPoint D` instantiates a discharged
  parent at the visible input `D`. Pass explicit parameters by position
  and implicit ones by name, as in `extends HeaderMap T x (A := X)`.
  Each argument can be a Rocq term, as in `extends Chosen (values L)`.
  The same argument syntax applies after `over`. Rocq elaborates the
  application with the expected argument types and available coercions.
  Direct and transitive parent views use the same substitution. Two paths
  to the same declared ancestor must agree on its inputs.
- A relative export can be reused after discharge. For example,
  `with [e, p, label] : LabelledOn [D, carrier]` takes the new ordinary argument
  before the original fixed field. In a mixin declaration the corresponding
  parent application is `extends LabelledOn D A`.

#### Conversions and packing

- **Declared ancestors.** Minks generates a transparent `NameToAncestor`
  for every distinct Minks ancestor, in depth-first order starting with the
  listed parents. Each function packs the ancestor from the child's stored
  components. The record also computes each distinct direct parent in an
  anonymous definition at its declared arguments. This preserves Section
  dependencies even for an empty parent layout. Only stored components
  contribute keys and constructor arguments. A public ancestor function can use
  a fresh target universe instance whenever its components typecheck there.
- **Constructing values.** Use the generated constructor or an ancestor
  packing function, such as `MakeMagma` or `SemigroupOfMagma`. In Rocq 9.3,
  a record literal (`{| ... |}`) is rejected when the record contains an
  anonymous definition, even if the literal supplies every stored field.
- **Coercions.** The first whole value in the final layout is primary.
  Its projection is `NameToHead` for a named head, or `Name_key` for
  sorts and function types. A function base coerces to `Funclass`. A primitive
  projection counts as a head. For example, `over element : Sorted_carrier S`
  in `Element` generates `ElementToSorted_carrier`. Only the primary base
  projection is a coercion. Further bases use `Name_key` explicitly.
  A relative interface retains the same choice even when the primary
  base is fixed. A direct parent view is a coercion only if it has no
  primary base or its primary key maps to the child's primary key.
  Otherwise its `To` and `Of` maps remain explicit, preventing a second
  implicit path. A primary base cannot also be a flattened ancestor.
- **Canonical Structures.** Consider all new named views together with
  the existing ones. A view must preserve the primary base and its target
  must have fields. Register it unless two such views through an
  intermediate structure reach the same target at convertible indices.
  This applies equally to declared and discovered views. Inserting a
  structure later leaves earlier registrations intact.
- **Views inferred from fields.** The command also compares the new
  structure with previously declared structures in the same module.
  Compatible layouts get a named view from the
  strictly larger component set to the smaller one when the conversion
  typechecks and the name is available. Either structure can have been
  declared first. At each section `End`, discovery runs again for the
  structures being generalized, using their new parameter lists. Such
  inferred views receive no automatic coercion.
- **Projection fallback.** If native lookup fails, Minks can recover an
  ancestor or a strictly smaller compatible layout. It copies fields by
  key without searching for instances. With qualified names after
  `Require`, it can construct a view anonymously across modules without
  opening their coercions or hints. See [projection inference](doc/implementation/inference.md)
  for the additional restriction on tactic unification in Rocq 9.3.
- **Packing from a parent.** Each distinct declared Minks ancestor gets
  a transparent `NameOfParent`. It takes the parent first, then the
  missing components in `MakeName` field order. Their types refer to
  that parent's projections. Whole bases are arguments of `MakeName`.
- **Reverse packing.** Native canonical solutions take precedence.
  A projection copied from a base-preserving declared ancestor selects
  `NameOfParent`. For written structures with one whole base and class fields,
  Minks can also use the following two forms of inference.
  - **Overlapping structures.** When each side contributes distinct keys,
    copy every common key, including the base. The projection in the
    equation must be one of these copies. The ordinary parameters must
    work positionally on both sides. Each missing field may depend only
    on copied fields and parameters. Otherwise supply an intermediate pack.
  - **Bare base.** A stable term at the base projection can select
    `MakeName`. This waits for alias reduction and yields to class heads,
    coercion projections and existing forward coercion paths.
  - Rocq searches for the missing class arguments and may reuse evidence
    of the same type for different keys. Use an explicit pack or a native
    canonical view to select particular witnesses. Inspect marks the
    constructor with `[base, overlap]` and eligible ancestor packers with
    `[exact]`. No pairwise conversion is declared for an overlap.
- **Universe arguments.** Generated conversion and packing functions are
  universe-polymorphic. Rocq infers their universe parameters and constraints
  from the function types and bodies. A parent conversion can therefore
  have an independent result level when repacking its components permits it.

#### Relative interfaces with `exports`

- **Selection.** Each listed interface is generated from the same packed
  field list, in `exports` declaration order. A bare export fixes the local
  `over` bases plus the keys shared by all direct parents. With one parent
  this includes its entire layout. With no parents only `over` is fixed.
  Brackets select the given keys and their transitive dependencies.
  An explicit `[]` fixes zero fields.
  At least one component must remain after dependency closure. An invalid
  export rejects the whole `Minks.Struct` command, including earlier
  exports in the same list.
- **Packed base.** A selection can include one Minks structure whose
  field keys, mixins, and dependencies match those of the exported
  structure. A declared ancestor or a structurally contained record can
  serve as this base. Its fields come from its projections.
  Field keys can appear before or after the base name. A field key already
  supplied by the base is an error. Dependencies of the additional fixed
  fields can use any of the base's projections.
- **Generated class and order.**
  1. Make the fixed fields explicit class parameters. Their order is the
     packed field order restricted to the fixed keys.
     With a packed base, its record is the first
     parameter and the fields it supplies are omitted from the parameter
     list. For example, `IsMonoidWithPoint [hasPoint, Magma]` takes a `Magma`
     followed by its selected point. The remaining fields provide associativity
     and the two unit laws for that point.
  2. Keep each remaining component as an individual field, in its original
     relative order. The constructor is `MakeInterface` and its arguments
     are the fixed parameters followed by these fields. The relative record
     uses primitive projections: rebuilding an interface from its own fields
     at the same parameters is definitionally the original interface. This
     does not identify independently chosen components.
  3. Register the record as a Rocq typeclass. Field projections have names
     `Interface_key` and infer the fixed parameters from the instance.
     If the field type mentions every individually fixed mixin, Rocq
     searches for the interface through the usual priority-2 projection.
     Otherwise the shared priority-1 hint requires a complete interface
     value. A local witness or a named exact instance suffices. Search
     will not guess an unrelated operation to build that interface.
     If a user rule needs premises, first request the interface at the
     intended inputs, e.g. `Let H : IsRingOps S E M A := _.`
     Coercions to mixin classes require an explicit
     registration. Only a remaining primary base retains its coercion.
- **Universes.** In a relative interface, the explicit header levels come
  first, followed by the local levels of its fixed base in their original
  order, with shared levels counted once. Rocq infers the remaining levels, their order, and constraints.
- **Extraction and reassembly.** `NameToInterface` takes a packed `Name`
  and reads its exact fields. `NameOfInterface` takes the fixed parameters
  in class parameter order and then the interface value. It uses both to
  reconstruct `Name`. Both functions are transparent. Extraction is also
  available at priority 1 from a determined source when a fixed index
  reads a field of the source
  or uses a declared ancestor view. An empty selection and a lone
  structurally matched, undeclared base leave extraction explicit.
  Call the reassembly function explicitly. When the interface fixes a
  packed base or at least one key, Rocq accepts two argument lists.
  For example, `MonoidOfHasMonoid A` uses typeclass search for the view,
  and `MonoidOfHasMonoid A H` selects `H` directly. The header keeps
  its declared implicit arguments. An export with no fixed inputs takes
  its view explicitly. For a callable result, parenthesize the shorter
  form before applying it, as in `(PackOfView f) x`. In `PackOfView f x`,
  Rocq reads `x` as the view.
  The resulting field projections reduce to the supplied choices. An
  equality of whole records may need a record case split. With a packed
  base, extraction uses the corresponding structure view and reassembly
  starts from that base's projections.
- **Assembly from components.** If every remaining field is the first
  mixin key for its class head in the complete layout, the interface
  constructor is an instance at priority 3. Rocq searches for each field
  at its declared type, including dependencies on preceding witnesses.
  For example, an available `HasABC X` can supply the two components of
  `HasAB X`. A projection immediately followed by its own interface
  constructor is cut from search. Extraction cannot introduce new
  component goals. An export with a later key or a
  remaining whole base uses its explicit constructor.
- **Composition metadata.** Every export also registers a virtual mixin.
  With a packed base, its first fixed input is the record itself, followed
  by any separately fixed components. Both `extends IsMonoid M` and
  `with : IsMonoid [M]` read the carrier, equivalence and operation
  from that same magma. The former binds the associativity, point and unit
  witnesses. The latter introduces those three fields in export order. Fixing the point as well leaves just the
  two law witnesses. Section parameters precede the fixed inputs after
  discharge.
- **Independent exports.** Declaring an interface registers its class and
  mixin metadata and its eligible projection, assembly and extraction instances.
  It generates no maps, instances or coercions between exports, including
  exports of a parent and child. A client can define a view using named
  projections and register the desired direction locally.
- **Binding an export in `with`.** The brackets after the interface name
  supply its fixed inputs in order. Omitting them requests unique inference.
  The brackets before the colon bind its remaining fields in export order:
  1. `: E` uses the original exported keys. `[a, b] : E` supplies new keys.
     Each must be fresh. Every remaining field gets one key, even for a
     one-field export.
  2. `[a, b] as [p, q] : E` also names the two Rocq projections. Omitting
     `as` gives `Name_a` and `Name_b`. Both lists have the length of the
     remainder. A single identifier before the colon is reserved for a
     primitive mixin.
  3. Later components of the batch depend on the corresponding new fields.
     For example, in `Rng` the commutativity witness of `HasAbGroup` uses
     the new addition even though multiplication has the same type.
     [Ring example](examples/Algebra.v)
- **Inspection.** `Minks.Inspect Name` lists its current field keys, retired
  spellings, parent views and relative interfaces.
  `Minks.Inspect Interface` shows the fixed keys and expanded components
  and generated views for a field-key export, or the packed base and
  its additional fixed and remaining components for a packed-base export.
  `Print Interface.` displays the generated record and `Print Typeclasses.`
  shows its typeclass registration.

### `Minks.Inspect`

- **Input.** Supply a registered mixin, structure, key view, or component key.
  When a declaration and a key share a name, both summaries are printed.
- **Qualified keys.** `Minks.Inspect A.hasEquiv.` selects the key of module
  `A`. A bare query reports the current module’s key or the matching visible keys
  together with their origins.
- **Key output.** `Minks.Inspect hasMagma.` shows the first declaring
  structure, ordinary parameter telescope, component context, direct
  dependency keys, and field type used to check reuse.
- **Aliases and projections.** After `hasMagma as hasMul` in `Rng`,
  `Minks.Inspect hasMul.` identifies `hasMagma` as the original key
  and names the structure that introduced the alias. Looking up
  a stored projection such as `Rng_hasMul` also identifies its key.
  An alias can have different meanings in independent structures. The
  command reports every matching identity, with one telescope per key.
- **Mixin output.** The command lists direct dependencies, then each class
  parameter in telescope order under its actual binder name. An ordinary
  parameter shows its Rocq type. A component witness shows its mixin and
  inputs as in Struct entries: a component by its binder name, an ordinary
  parameter or section variable as `param:A`, a projection applied to
  inputs in parentheses, and any other term in parentheses:

  ```
  Parameter order:
    A : Type
    hasPoint : HasPoint [param:A]
    hasChosen : HasChosen [param:A, hasPoint]
  ```

  For a field-key export, the fixed components are shown as components.
- **Structure output.** The summary lists the declared parents, fields in
  packed order, dependency keys, inherited sources, conversions, packing
  functions and relative interfaces.
- **Active registrations.** Field and conversion labels describe the current
  scope. A qualified name can show a view as `[explicit]` after `Require`
  and as `[Coercion, Canonical]` after `Import`. An `[instance]` label
  means the projection's named hint is active. Removing that hint locally
  changes its label to `[explicit]` until the section ends. A structure
  and its export have separate hints even when they share a component key.
  These labels do not predict which candidate will solve a particular goal.
- **Output.** Successful mixin and structure declarations are silent by default.
- **Effect.** The command reads the existing declarations and metadata.

### `Minks.Resolve` (experimental)

Ask which components are available and what Rocq actually infers.
The query declares no value, hint or conversion.

```coq
(* After the quick start above. *)
Section Choice.
Context (P : Pointed).
Minks.Resolve TwoPoints from (P).
Context (Q : HasSecondPoint P).
Minks.Resolve TwoPoints from (P).
Minks.Resolve (HasTwoPoints P).
End Choice.
```

The first query lacks the second point. The same query with `Q` in scope
finds it and checks the cast from `P`. The last query asks for a relative
interface using the ambient instances alone.

- **Sources.** After `from`, give one or more values or types. Parenthesize
  values and applications. A source type supplies a hypothetical value.
  An export contributes both its fixed inputs and its remaining fields.
- **Selection.** Append `using key (term)` to fix a choice. Otherwise
  matching projections take precedence. For a class with no offer, Rocq
  tries instance search once its dependencies are known. A projection
  registered under a different key requires explicit selection, even
  when its type fits. An incompatible choice stays visible.
- **Alternatives.** Convertible witnesses count once. Later fields can
  disambiguate earlier choices. Keep every plan whose unresolved set
  has no strict subset among the candidates. Independent ambiguities
  can yield many plans.
- **Reading the report.** `complete` means every key has a witness.
  `unresolved` includes missing, incompatible and blocked keys.
  When some are blocked, `need first` lists the inputs to address first.
- **Native result.** For a structure, Rocq checks a cast of each concrete
  source. For an export, it tries one class goal. This check sees the
  original context. Hypothetical sources and explicit choices install no
  hints. The report shows the selected fields or `unavailable` if any
  goal remains or elaboration fails.

## Build the examples and run the tests

The project switch uses Rocq 9.3, Rocq-Elpi 3.7.0, Elpi 4.1.1 and Dune
3.23.1. The OCaml plugin uses the Elpi 4.x conversion API. The examples
use Stdlib 9.2 or later. From this directory, build and test with the project
switch.

```sh
opam exec --switch=rocq-cats -- dune build
opam exec --switch=rocq-cats -- dune runtest
```

The local `dune-workspace` makes `minks/` a build root. The Cats workspace
can build the same package from the repository root. `dune build @install`
prepares the package artifacts, and `opam install --switch=rocq-cats .`
installs the package into the switch when run from this directory. The
examples and regression tests are built by `@runtest`. The private
`MinksTests` theory in `tests/` can import the demonstrations in
`MinksExamples` (`examples/`). Neither theory is installed.

For an editor session with an uninstalled local build, launch VsRocq from
the same workspace root so Dune supplies the local library path.

```sh
opam exec --switch=rocq-cats -- dune exec -- vsrocqtop
```

[`_CoqProject`](_CoqProject) maps the built theories and loads Elpi in the
editor session. The examples cover dependent components and generated
views in [Algebra](examples/Algebra.v) (magmas through fields),
[Closure](examples/Closure.v), and [Lattice](examples/Lattice.v), with focused tests in
[Commands](tests/Commands.v), [Sections](tests/Sections.v) and
[Universes](tests/Universes.v).
Use `Set Printing Universes.` before `Print` to examine inferred
universe instances and constraints.
