# Minks core refactor: plan and progress

This file records the plan for the `minks-core-60` refactor, its constraints,
and the measured result of each step. Update it in the same commit as each
step. [audit.md](audit.md) describes the resulting implementation; this
file tracks how it got there and what remains.

## Constraints

These hold for every step. A step that cannot meet them stops for a decision.

- Component identity is primary. It is never derived from types, binder
  names or convertibility.
- Identity, compatibility (Rocq conversion) and binding stay separate.
  Components of different identity and equal type are not merged; components
  of the same identity must pass the compatibility check.
- Whole bases follow ordinary key identity. In `NativeFamilyAlias`, the
  two branches explicitly select one key at convertible types.
- Identity atoms are typed: `origin P` for a registered projection and
  `bare H` for a requirement local to one declaration. A `bare` atom is never
  registered or stored. It joins an origin only through a sharing decision of
  the current plan. Keyed components never merge merely because they have the
  same mixin head.
- Mixin and Struct select through one step with a policy: a Mixin takes the
  unique inclusion-maximal sharing, a Struct the unique legal candidate.
- No symbolic dependency language: dependencies are read from checked terms.
- Do not weaken component-identity semantics to reduce code size.
- Replace old representations instead of wrapping them.
- `Minks.Inspect` output is preserved, except the mixin parameter summary,
  which the user allowed to become a readable format (2026-12-10).
- Documentation is committed with the code it describes.

## Acceptance for each step

- `dune build @minks/runtest` passes.
- The Minks golden dump is unchanged, or each difference is explained in the
  commit message. The dump prints every declaration, coercion, canonical
  projection and instance of the Minks examples and tests.
- The isolated failure cases keep their error messages, without anomalies.
- Report the net production change (`minks/plugin`, `minks/theories`).
  From the context unification onward, a step that does not reduce it is
  not committed.
- Before a push: `@check-library` and `@check-tests` at the exact commit,
  and the golden dump including the Cats modules that use Minks.

## Progress

Production size is the total line count (`wc -l`) of `minks/plugin/*.ml`,
`minks/plugin/*.mlg` and `minks/theories/*.v`, measured at each commit.

| Step | Commits | Production lines | Change | Full library |
| --- | --- | --- | --- | --- |
| Before A | `8985a9ea~1` | 3518 | | |
| A: Struct and Export core on identity-annotated contexts | `8985a9ea`..`9692398b` | 3404 | −114 | checked |
| B: Mixin planning in Elpi; OCaml keeps syntax and host bridges | `ee23ffb0`, `d4daba95` (tests) | 3314 | −90 | checked |
| C1: typed `origin`/`bare` identity atoms; Mixin binders use the Struct component | `dbc5294d` | 3344 | +30 | checked |
| C2: one entry for both commands; Struct inputs elaborated under the opened header | `844aaad6` | 3349 | +5 | checked |
| P0: a shared bare requirement records its identity regardless of order | `45f5ff6d` | 3350 | +1 | checked at `a968052a` |
| P1 (partial): one `share-comp` operation for compatibility and identity union | `81daa56d` | 3359 | +9 | checked at `a968052a` |
| P1: the Mixin plan holds a plain component list; Struct's telescope closing is shared | `a968052a` | 3329 | −30 | checked |
| P4 (part): one pending-declaration record; one helper for closed-module queries | `30d1aa6e` | 3318 | −11 | checked |
| P3: readable mixin Inspect output; the symbolic dependency language is removed | `b9e971b2` | 3296 | −22 | checked |
| Follow-up: one dependency-identity comparison (`same-dependencies`) | `d87c1b07` | 3297 | +1 | checked at `398a16b4` |
| Follow-up: `Minks.Inspect` in its own module | `7ebcb916` | 3305 | +8 | checked at `398a16b4` |
| Follow-up: `record-fact` and `beta` shared through Spec | `398a16b4` | 3306 | +1 | checked |
| Follow-up: one reader for the written arguments of Mixin and Struct parents | `e66ce7c1` | 3294 | −12 | checked |

Flat.v and Relative.v were reviewed for duplicated view and export
generation (2026-12-10) and left unchanged. Assembly, packing and index
inference already go through shared helpers (`self-env`, `field-env`,
`assemble`, `pack-missing`, `match-layout`). Records are declared in two
ways on purpose: a packed structure through the host, because its fields
include local definitions for parent views and it reuses the written
header; a relative interface through Elpi
`add-indt`, from a declaration Elpi builds. The remaining overlaps
(`bind-header`/`abstract-term`, the projection reads in `inferred-body`)
are a few lines each.

The follow-ups were approved for consistency and organization rather than
size. A shared reader for the two telescope-to-syntax walks (Mixin class
binders, packed record fields) was tried and dropped: it added 8 lines.

C1 and C2 unified representations and entry points without deleting
algorithms. The first P1 commit extracted the shared operation but kept both
surrounding merge procedures, a wrapper rather than a removal. The second
removed the Mixin `inherited` wrapper: the plan now holds the same `comp`
list as Struct, with binder names and shared marks beside it. Lookup uses
`class-comp`, dependencies `comp-deps`, and closing the Struct
`close-comps` moved to Spec. The written-key check runs when the selected
plan introduces a binder. Since B the net change is +15 lines.

## Work items

1. **Dependency ordering** (P2): investigated, not changed. Telescope
   closing is shared. The two orderings use different notions of sharing:
   a Struct component is shared when two direct parents contain it, a Mixin
   binder when a later requirement merges into it. A Struct shared
   component's dependencies are shared too, because merging requires equal
   dependency identities, so a stable partition (shared first) respects
   dependencies. A Mixin binder can instead be shared while its dependency
   is referenced only by a written argument. In `PointLaws` (tests/Sharing.v)
   the repeated `AtPoint hasPoint` is shared and `hasPoint` is not.
   Replacing the Mixin topological order by the partition makes that
   declaration fail; Struct using the topological order would only add code.
   Keep both.
2. **Inspect** (P3): done. The mixin summary printed the internal
   dependency structure (`mixin-val`, `mixin-dep`, `leaf (position N)`).
   By the user's decision (2026-12-10) the output changed: each class
   parameter is printed on its own line under its binder name, an ordinary
   parameter with its Rocq type and a component with its mixin and inputs,
   reusing the Struct field printer. The constraint that Inspect output be
   kept verbatim no longer applies to this summary.
3. **Host interface** (P4). Done: the five global refs that passed the
   declaration in progress to Elpi (Mixin parents and class declaration,
   Struct inputs, header and layout) are one `pending` record, and the four
   `minks.scoped-*` builtins share one closed-module query helper. They
   cannot be removed: command arguments cannot carry syntax to elaborate
   later under the opened header, and the native declarations need the
   written binders. `descriptors.ml` stays in OCaml (decided 2026-12-10). It
   closes native telescopes, reindexes de Bruijn variables and prints with
   the Rocq printer for Inspect, which are host operations. Only the
   Key-Reuse `check` could move, which would add Elpi code without removing
   the descriptor it shares with printing. It uses the same judgment as
   [`compatible`](../../theories/Component.v). See the [audit](audit.md).

At `e66ce7c1`, `@check-library`, `@minks/runtest` and `@check-tests` pass
and the full golden dump, including Cats modules, matches C2.

## File organization after reverse packing

[Issue #63](https://github.com/Godalin/rocq-cats/issues/63) separates the
Rocq bridge, component operations and selection policy. The [audit](audit.md#command-and-registration-order)
maps the command stages to their sources. Compared with `371cf9b0`,
production code grows from 3,604 to 3,644 lines across four additional
files. The public commands and the module boundary for view discovery
stay unchanged.

Temporary comparisons against that baseline matched all 19 example and
test modules under both `Require` and `Require Import`. They compared
module declarations, coercions, canonical projections and typeclass
hints. Six isolated failures kept the same diagnostics for ambiguity,
missing inputs, incompatible selections and repeated keys.
