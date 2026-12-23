# Projection inference and reverse packing

[Implementation guide](README.md) · [Declaration flow](elaboration.md) ·
[Regression cases](coverage.md#views-and-search)

A projection equation can determine a missing structure. Rocq tries its
native canonical table first. Minks uses a [fallback hook](../../plugin/packing.ml)
to match individual projection pairs and retain the subject of a primitive
projection.

## Registration

For a missing name, first check `find-views` in [Flat.v](../../theories/Flat.v).
It considers both declaration orders in the current module. An imported
layout can supply a declared ancestor without joining that enumeration.

For a missing Canonical entry, follow `register-covers` and `factored-view`.
At declaration and Section discharge, [Resolve.v](../../theories/Resolve.v)
checks each new named view against the previous views and the entire new
batch. This includes views from older structures to the new one.

1. Use maps between layouts that preserve the primary base. Exclude
   whole-base projections and empty targets.
2. For a candidate `S → T`, look for `S → M` and `M → T`. Read all three
   applications in the parameter context of `S`. The intermediate path
   must reach the same target indices by Rocq conversion. Field identity
   already fixes the copied projections.
3. Register the candidate as canonical only when no such path exists.
   Keep prior registrations after inserting an intermediate structure.
   This computes covers among available named views incrementally.
   Only declared direct parents can add parent coercions.

## Minimal key views

[KeyView.v](../../theories/KeyView.v) publishes either a transparent
alias or a new record. An alias leaves the original inference rules
intact. For a new record, `pack-minimal` supplies `minimal-layout` to
`field-inference` in [Resolve.v](../../theories/Resolve.v).

- Keep the primary base coercion, layout lookup and forward views.
- Skip duplicate field hints. Otherwise a second point's view can
  change which point instance search prefers on the original record.
- Omit the reverse packing layout. Overlap requires two such layouts,
  and bare-base packing requires one for its target. In the
  [ring regression](../../../tests/algebra/Ring.v), this prevents the
  inner product of `x ⋅ y + 0` from supplying the outer addition through
  an unrelated `HasMagma` instance. A monoid alone has no additive key.

### Cost on the algebra chain

Compared with `dd960ff7`, the eight modules from `Magma/Core` through
`Ring/Division` have 490 top-level record, class, constructor, projection
and definition entries in their `.glob` files, up from 364. The extra
126 entries comprise 11 records, 11 constructors, 38 projections,
13 transparent names and 53 maps.

After importing `Algebra.Ring.Division`, filtering the Elpi tables by
the `Cats.Algebra` path gives the following local measurements.

| Entry | Before | With views |
| --- | ---: | ---: |
| Canonical projection entries | 140 | 208 |
| Distinct canonical declarations | 24 | 46 |
| Coercions | 39 | 50 |
| Named typeclass instances | 141 | 141 |

On Rocq 9.3.0, checking `x ⋅ y + 0` on a field against its stored
operations by `eq_refl` in the existing ring scope took 3.41 ms before
and 3.49 ms with views on average. This temporary probe used three
fresh processes per version, each with 30 timed declarations. The
times include elaboration and checking, with millisecond resolution.
They describe one expression and do not establish a general speed bound.

## RingOps

When [Ring/Core.v](../../../theories/Algebra/Ring/Core.v) introduces
`RingOps`, six ring structures and the generated `ViewIsAbsorbing`
already contain its keys.

```coq
Minks.Struct RingOps
  with  hasMul, hasZero.
```

The closure inserts `baseSet` before `hasMul` and `hasAdd` before
`hasZero`. Both operations have type `HasMagma baseSet`. The alias
`hasMul` retains the origin of `hasMagma`. The declaration has no
explicit parent and needs no handwritten Canonical registration.

| Direction | Active registration | Reason |
| --- | --- | --- |
| `RingOps → Magma` | Anonymous forward lookup | The imported magma layout matches multiplication. |
| `Rng → RingOps`, `ViewIsAbsorbing → RingOps` | Canonical | Both are discovered covers. Neither source explicitly extends `RingOps`. |
| `Semiring → RingOps` | Explicit map only | `Semiring → ViewIsAbsorbing → RingOps` already copies the same fields. |
| `Ring → RingOps`, `CommRng → RingOps`, `CommRing → RingOps` | Explicit map only | A path through `Rng` reaches the same target. |
| `CommSemiring → RingOps` | Explicit map only | The path through `Semiring` suffices. |
| `DivRing` or `Field` to `RingOps` | Anonymous forward lookup | [Division.v](../../../theories/Algebra/Ring/Division.v) declares them in another module. |

Run `Minks.Inspect Semiring.` and `Minks.Inspect ViewIsAbsorbing.` to
see both Canonical steps. The hook can still use the direct named map
`SemiringToRingOps`. Inspecting `RingOps` itself lists its outgoing views.
The local `additive` and `additive_group` registrations select addition
for group laws.

## Hook boundary

The layout replay token indexes projection owners and stored field
counts on `Require`, before any `Import`. For active packing layouts,
Elpi also supplies the resolved key origins at registration.

Before a forward query, `may_cover` rejects a source missing any target
key. The test applies only to copying a complete view. The same pair
can still support overlap or another route. When a layout is unavailable
or module substitution changes an origin, skip this filter. A formal
key may now refer to another reused key, as in
[ReusedOrigin](../../tests/Modules.v). Elpi follows the current chains.

Queries receive closed references and run independently of the caller's
evar map. Rocq instantiates a named view with `Evd.fresh_global`. For an
anonymous term the hook merges the query's sort context as flexible
levels. This keeps elaboration of the view from minimizing unrelated
universes in the caller's proof. The [cocycle regression](../../../tests/cocycle/map_recovery/Universes.v)
checks independent coefficient levels after a proof uses packed operations.

In Rocq 9.3 the tactic unifier used by `apply` checks
`CanonicalSolution.is_open_canonical_projection` before calling
`Evarconv.check_conv_record`. A target projection needs an active native
entry to reach the hook there. The two incoming [RingOps](#ringops)
entries provide this for `apply map_mul` and `apply map_add` in
[Ring.v](../../../tests/algebra/Ring.v). Ordinary elaboration can reach
the hook with an empty table.

[Resolve.v](../../theories/Resolve.v) pairs target variables with source
projections. [Flat.v](../../theories/Flat.v) uses the same `pack-fields`
operation for a named ancestor packer and an anonymous overlap. It copies
the selected projections and abstracts the remaining fields in order.

For each declared ancestor preserving the primary base, the hook indexes
only copied projection pairs. For a single whole base with class fields,
it also indexes the constructor and base projection by stored projection.
These references follow module substitution. `Minks.Inspect` reports the
eligible constructor and exact ancestor packers.

## Solving one equation

In [packing.ml](../../plugin/packing.ml), `solve` filters the subject,
`select` tries these cases in order, and `solution` reads the chosen
term's current telescope. The two dynamic queries call `minks.forward`
and `minks.overlap` in [Resolve.v](../../theories/Resolve.v).

1. **Exact ancestor.** A copied projection selects the corresponding
   parent packer. For example, a carrier projected from a monoid selects
   `GroupOfMonoid`. The packer fixes all the monoid's fields.
2. **Forward view.** Match the projected key by origin and preserve the
   primary base. Reuse a named view when available. A declared ancestor
   fixes its indices even when the layouts have equal size. For an
   anonymous view, `covers-keys` first rejects layouts without strict
   key inclusion. The remaining candidates undergo the usual base,
   field alignment and parameter checks for this equation alone.
   Forward lookup is the only fallback available for
   tactic metavariables, since it needs no missing components.
3. **Overlap.** Both single-base layouts must share the base and the
   requested key, and each must have a key absent from the other.
   For distinct eligible layouts with equal parameter counts, the hook
   sends the two projection references to Elpi. Elpi binds parameters
   positionally and opens only the target fields. `source-keys` resolves
   each source projection's current origin in constructor order. The
   projection copied into the target base must carry the source's bare
   constructor rule. Missing fields must be leaves. Rocq checks
   the anonymous packer at fresh universes for this equation. The extra
   query avoids storing a second dependency graph or declaring a conversion.
4. **Bare base.** Only the base projection can select the constructor
   directly. Defer to Rocq if unfolding an alias changes the head under
   weak-head beta, delta and zeta reduction. Reject class heads, coercion
   projections and existing forward coercion paths.

In [CrossPacking](../../tests/CanonicalPacking.v), converting `L : Left Y`
to `Right Y` copies `Left_mapping Y L` even with another mapping in scope.
The remaining goal is `@HasRight L Y (Left_mapping Y L)`. Reaching
`Larger Y` in one step fails because the next field depends on that
missing witness. The staged term `((L : Right Y) : Larger Y)` succeeds.

Converting a rng to a semiring copies both operations
and the additive zero. Instance search must supply the multiplicative
unit and absorption for those same operations. If one missing field
would determine another, first pack a smaller structure explicitly.
A bare base fixes no operations. Rocq may then reuse one witness at
several keys. A native canonical view can select a different assignment
of roles, such as using addition for the group operation of a ring.

## Search

Trace a class goal from `register-fields` in [Resolve.v](../../theories/Resolve.v)
or `emit-relative` in [Relative.v](../../theories/Relative.v), through
[projections.ml](../../plugin/projections.ml) to [Search.v](../../theories/Search.v).
These priorities decide when to try evidence. Component identity decides
which fields a view copies.

Two external hints in `typeclass_instances` serve every packed record.
They are installed when Search loads. A later user hint at the same
priority runs before the whole phase. Adding a record changes the
candidate list without moving either hint. Rocq still schedules ordinary
instances, including export projections and constructors.

`dispatch` looks up the goal's class head before calling Elpi. An
unrelated head costs a failed lookup. Each class has an ordered list
and a sublist per source structure. Elpi supplies the owner of each
field and export extraction. Import restores both lists. A module
functor substitutes owner, projection and class together. Section
discharge keeps their names while the telescope changes.

At priority 1, `unique_owner` reads the complete stored projections
at the heads of the goal arguments, both primitive and ordinary.
They must point to the same syntactic pack. A bare metavariable or
unassigned evar cannot identify a pack. Ranking never unfolds a view
or solves an equation. With no such projection or conflicting sources,
use class order. Otherwise try the owner's sublist first, in field order.
On backtracking, scan the class list in its original order, skipping
that owner. Priority 4 always uses class order.

Each candidate gets a fresh universe instance. `Proofview.tclOR`
lets a dependent failure roll back that choice and reach another
field or a different layout. No search outcomes are cached.
For example, a later view of a record's second point can still supply
it after the first point fails a dependent check and the second
field's own hint is disabled. See [Dispatch](../../tests/ComponentInference.v).

A canonical solution runs during unification, outside the trace used by
`Hint Cut`. For example, reading an inverse from a pack reconstructed
using an unknown inverse reduces to that very unknown.

- At priority 1, an available pack supplies its fields and anchored
  exports without new goals. An export is anchored when it fixes at
  least one individual component or its packed base is a declared ancestor.
- If ordinary matching and source selection fail, `direct-projection`
  tries the packs already named by stored projections in goal arguments,
  in argument order. For example, in `@Law P (Checked_operation S)`,
  trying `Checked_checked S` lets Rocq compare the base of `S` with
  `P` by conversion. Matching with an unknown source can fail on the
  base before reaching the operation. `index-source` requires a complete
  projection from the candidate's record and a pack without holes.
  Rocq checks the full result type. This does not reorder candidates.
- `relative-inference` checks each residual field type in the open
  layout. If it mentions every individually fixed mixin, the projection
  keeps priority 2. The packed base and header parameters are excluded.
  Otherwise only the shared priority-1 hint may project that field.
  For example, reading an additive inverse must not launch a search for
  the multiplication fixed by the same interface.
- For these direct projections, `select-source` also accepts a named
  exact instance of the interface. `interface_values` reads active
  `Give_exact` hints from Rocq. Elpi checks the type and requires all
  holes to close. Applying a user rule with premises here would hide
  that step from Rocq's path cuts. Ask for the interface at its fixed
  inputs first when such a rule is needed.
- An export constructor gets priority 3
  only if every residual field is the first occurrence of its class head
  in the full source layout. See `primary-field` in
  [Component.v](../../theories/Component.v). Cut an export projection
  followed by its own constructor.
- At priority 4, check the stored projection against the goal, then
  weak-head reduce its evidence. Reject an undetermined source or bare
  hole. Leave a primitive projection of an unknown interface with an
  active hint to that hint and its cuts.
- If the original goal had no holes and reduction yields a stored
  projection `q s` on a fully determined source, check the active direct
  hint for `q`. Skip the fallback only if the first source selected by
  that hint is syntactically the same `s`. This avoids rediscovering a
  parent's field by rebuilding its child. A different source, a removed
  hint or a goal with open indices keeps the fallback available.
- Every unresolved goal in the class indices must remain in the reduced
  evidence, including shelved goals. This prevents an index from retaining
  a hole that disappeared when the pack reduced. Refine with the reduced evidence
  so unrelated fields of intermediate packs introduce no obligations.
  An unregistered projection such as a user proof from another class can
  still introduce a useful subgoal.
- The named instance remains the switch for both external hints.
  Cutting its unguarded path prevents a second search without the check.
  Extraction only uses the determined-source route. Otherwise an export
  ineligible for class assembly could be synthesized through its pack.

## Limits

The progress check is local. Arbitrary third-party instances can
introduce new cycles. An export projection followed by its own
constructor is cut. This does not cover arbitrary direct hints between
exports. See [the search regressions](coverage.md#views-and-search).

### Dispatch cost

For [#68](https://github.com/Godalin/rocq-cats/issues/68), importing
`Algebra.Ring.Preadditive` on Rocq 9.3.0 exposed 130 direct and 123
guarded external hints at `5ca2521b`. Two shared hints now serve those
130 candidates. Named instances and cuts remain separate. A single
priority-4 hint lost direct selection to a priority-2 user instance.

Temporary probes timed the three declarations in
[Preadditive](../../../tests/algebra/Preadditive.v) in three fresh
processes per version. Times are medians in milliseconds. Separate
instrumented runs counted calls to the external hints, Elpi projection
tactic and unification hook.

| Goal | Time, old → shared | Hint calls | Elpi calls | Unification calls |
| --- | ---: | ---: | ---: | ---: |
| `no_bilinearity` | 19 → 20 | 9 → 6 | 9 → 9 | 14 → 14 |
| `missing_negative` | 2847 → 2863 | 1277 → 551 | 1277 → 1277 | 4749 → 4749 |
| `additive_components` | 451 → 445 | 360 → 180 | 360 → 360 | 512 → 517 |

The change bounds registrations. Failed search can still try every
candidate of one class. With 36 layouts sharing that class, finding
the oldest layout and then failing on a bare carrier took 108 Elpi
calls in both versions. With 36 roles in one layout it took 73.

Unrelated goals pay for dispatch. A loop of 5,000 failing
`typeclasses eauto` calls on a foreign class took 81 ms before and
118 ms with shared dispatch, with no Elpi calls. Restricting both
hints to a single mixin in a separate probe took 86 ms. That approach
would require more hints as the number of mixins grows.

### Forward query filter

The projection dispatcher and the unification hook count different
work. In the same three-run benchmark, filtering complete views by
origin before calling Elpi gave these results relative to `42b7e0dc`.

| Goal | Time (ms) | Forward queries | Overlap queries |
| --- | ---: | ---: | ---: |
| `missing_negative` | 2863 → 2256 | 1007 → 199 | 902 → 902 |
| `additive_components` | 445 → 399 | 177 → 79 | 98 → 98 |

The projection attempts stayed at 1,277 and 360 respectively. Adding
a dependency check to the overlap filter saved no further queries on
these probes. A separate trial that unified each closed goal before
running the projection tactic repeated work and slowed the missing
inverse search to 4.12 seconds.

### Source precedence

Temporary probes counted calls to the Elpi projection tactic with
1, 12, 36 and 72 candidates of one class. Each successful probe checked
the selected witness by reduction. Here $n$ is the number of candidates.

| Goal | Class order at `09e973fb` | Source first |
| --- | ---: | ---: |
| One field per layout, pack from the oldest layout | $n$ | 1 |
| One layout, only the final role satisfies a dependent goal | $n$ | $n$ |
| Bare carrier, no evidence, both phases | $2n$ | $2n$ |

The first row bounds attempts for that family. Lookup, checking active
hints, unification and recursive search still have their own costs.
When several witnesses work, the first choice can change. A later
canonical view no longer takes precedence over the source's own fields.

In the three-process timing probes above, the oldest layout among 36
went from 35 to 6 ms. On Cats, `additive_components` went from 399 to
137 ms. The negative cases changed little at 2,256 vs 2,243 ms for
`missing_negative` and 20 ms in both runs for `no_bilinearity`.

## Resolution queries

[Diagnostic.v](../../theories/Diagnostic.v) runs two independent checks
for the [Resolve-Plan rule](../formal-semantics.tex).

1. `offers` recovers the origins of stored fields and fixed export inputs.
   `check-slots` instantiates the constructor telescope once per distinct
   choice. Failed branches roll back Rocq constraints. A missing input is
   a fresh Elpi name, so only fields mentioning it are blocked.
   `inputs` fixes explicit choices before the scan. Only a class with no
   offer goes to native search. `inferred` checks a returned projection's
   registered origin before assigning it to the requested key.
2. `plans` collects only closed reports across backtracking in the same
   universe context. [Selection.v](../../theories/Selection.v) compares
   unresolved sets by inclusion, as for fresh heads in mixin planning.
3. After the temporary sources leave scope, `native` checks one class goal
   or a cast per concrete source. `evidence` reads the resulting constructor
   arguments or projects a neutral value. The query adds no hints.

[Resolution](../../tests/Resolution.v) checks both directions of the
distinction. Selected roles can fill every field without an automatic
instance. A cast may reuse one point twice, while the structural plan
requires explicit selection to reuse the first projection at the second key.
