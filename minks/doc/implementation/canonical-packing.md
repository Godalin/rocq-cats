# Projection inference and reverse packing

A projection equation can determine a missing structure. Rocq tries its
native canonical table first. Minks uses a [fallback hook](../../plugin/packing.ml)
to match individual projection pairs and retain the subject of a primitive
projection.

## Registration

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

For other forward equations, the hook needs only the
owner and stored field count of each projection. The layout replay token
maintains that index on `Require`, before any `Import`. The index contains
no component identities. Elpi resolves those from the original declarations.

Queries receive closed references and run independently of the caller's
evar map. Rocq instantiates a named view with `Evd.fresh_global`. For an
anonymous term the hook merges the query's sort context as flexible
levels. This keeps elaboration of the view from minimizing unrelated
universes in the caller's proof. The [cocycle regression](../../../tests/cocycle/map_recovery/Universes.v)
checks independent coefficient levels after a proof uses packed operations.

In Rocq 9.3 the tactic unifier used by `apply` checks
`CanonicalSolution.is_open_canonical_projection` before calling
`Evarconv.check_conv_record`. A target projection needs an active native
entry to reach the hook there. In [ring notation](../../../theories/Algebra/Ring/Core.v),
declaring `RingOps` discovers `RngToRingOps` and `SemiringToRingOps` as
covers. The path through `Rng` makes a native entry for `RingToRingOps`
unnecessary. Ordinary elaboration can reach the hook with an empty table.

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

1. **Exact ancestor.** A copied projection selects the corresponding
   parent packer. For example, a carrier projected from a monoid selects
   `GroupOfMonoid`. The packer fixes all the monoid's fields.
2. **Forward view.** Match the projected key by origin and preserve the
   primary base. A declared ancestor fixes its indices, even when the
   layouts have equal size. Otherwise require strict inclusion and use
   the field alignment and parameter inference of named structural views.
   Reuse an existing view when available. An anonymous view is checked
   for this equation alone. This is the only fallback available for
   tactic metavariables, since it needs no missing components.
3. **Overlap.** Both single-base layouts must share the base and the
   requested key, and each must have a key absent from the other.
   For distinct eligible layouts with equal parameter counts, the hook
   sends the two projection references to Elpi. Elpi reads their current
   signatures, binds parameters positionally and copies shared fields by
   origin. It rejects missing fields used by later field types. Rocq checks
   the anonymous packer at fresh universes for this equation. The extra
   query avoids storing a second dependency graph or declaring a conversion.
4. **Bare base.** Only the base projection can select the constructor
   directly. Defer to Rocq if unfolding an alias changes the head under
   weak-head beta, delta and zeta reduction. Reject class heads, coercion
   projections and existing forward coercion paths.

For instance, converting a rng to a semiring copies both operations
and the additive zero. Instance search must supply the multiplicative
unit and absorption for those same operations. If one missing field
would determine another, first pack a smaller structure explicitly.
A bare base fixes no operations. Rocq may then reuse one witness at
several keys. A native canonical view can select a different assignment
of roles, such as using addition for the group operation of a ring.

## Search

A canonical solution runs during unification, outside the trace used by
`Hint Cut`. For example, reading an inverse from a pack reconstructed
using an unknown inverse reduces to that very unknown.

- At priority 1, an available pack supplies its fields and anchored
  exports without new goals. This includes concrete canonical models.
- Export projections have priority 2. Eligible class constructors have
  priority 3. Cut an export projection followed by its own constructor.
- At priority 4, check the stored projection against the goal, then
  weak-head reduce its evidence. Reject an undetermined source or bare
  hole. Leave a primitive projection of an unknown interface with an
  active hint to that hint and its cuts. Every unresolved goal in the
  class indices must remain in the reduced evidence, including shelved
  goals. This prevents an index from retaining a hole that disappeared
  when the pack reduced. Refine with the reduced evidence
  so unrelated fields of intermediate packs introduce no obligations.
  An unregistered projection such as a user proof from another class can
  still introduce a useful subgoal.
- The named instance remains the switch for both external hints.
  Cutting its unguarded path prevents a second search without the check.
  Extraction only uses the determined-source route. Otherwise an export
  ineligible for class assembly could be synthesized through its pack.

## Scope and checks

The progress check is local. Arbitrary third-party instances can
introduce new cycles.

- [Plugin tests](../../tests/CanonicalPacking.v) check registration after
  discharge, projected evidence, diamonds, backtracking, negative goals,
  recursive product indices, concrete models and removal of hints.
- [Algebra](../../../tests/algebra/CanonicalPacking.v) checks the actual
  setoid hierarchy, two operations, homomorphisms and strict universes.
- [Symmetric monoidal categories](../../../tests/category/CanonicalMonoidal.v)
  check both parents and a relative interface sharing the same tensor.
