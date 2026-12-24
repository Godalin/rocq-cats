# Working on Rocq-Cats

A constructive category theory learning library. Follow [issue #1](https://github.com/Godalin/rocq-cats/issues/1):
prefer small reusable components, readable mathematics, and incremental changes.
CCC/STLC, ETCS, and dependent type theory are independent directions.

See the [documentation index](docs/README.md) for the theory guides and development standards.

## Mathematical design

- For each new construction, check whether a reusable general theory applies.
  Reuse it, or extract shared arguments when useful, before specializing;
  avoid duplicating universal-property proofs in individual models.
- Define dual constructions through the original theory on opposite categories,
  then expose ordinary names, notation and laws as wrappers. Keep one underlying
  construction; do not independently rebuild its dual and prove a comparison.
- Preserve Type-valued relations and computational witnesses; do not replace
  them with Prop-only interfaces or introduce unproved assumptions.
- Sets mean setoids; strict laws use their specified equality. Rocq's `eq`
  is one concrete choice (e.g. for `nat`). Use categorical/setoid equality and
  prove operations respectful (`Proper`). Compare functors by natural isomorphism.
  Do not require equality of functions or proof fields when the mathematical
  interface only needs equivalence.
- Before requiring an operation's respectfulness (`Proper`) or analogous
  well-definedness/compatibility evidence, check whether it follows from
  the existing defining laws. When derivable, prove it under the weakest
  sufficient assumptions and expose a derived instance where appropriate,
  rather than adding a field or hypothesis for callers to supply. Use the
  specified equality and preserve required computational transparency and
  universe independence. This concerns operational admissibility; it does
  not require minimizing characteristic mathematical axioms or replacing
  ordinary theory development with interface requirements.
- Families require coherent transport. Distinguish strict equations from laws
  up to equivalence/isomorphism, and invertible higher cells from strict equality.
  Specify the coherence needed by each construction.
- Keep cell and equivalence-witness universes independent; put size bounds for
  laws in auxiliary universes. Check inferred types at distinct levels.
- Separate candidate universal properties (`is_*`) from chosen structures
  (`Has*`); use the weakest sufficient assumptions. Chosen model structures
  are explicitly enabled unless designated as defaults. The standard terminal
  object and binary products of SetCat are global instances in their own modules.
- Use Minks for all new and migrated Cats mathematical structures. Declare
  chosen data and laws with `Minks.Mixin` and complete objects with
  `Minks.Struct`. Keep operations and laws defined once. An `Is*`/`Has*` split
  is useful when data and properties have separate clients.
- Before a stable release, prefer a clean mathematical interface to historical
  source compatibility. Migrate actual clients together and remove obsolete
  compatibility layers; do not retain old signatures, constructors, implicit
  argument forms or universe argument positions solely for compatibility.
  Keep useful mathematical views and verify universe independence, selected
  witnesses and transparent computations. Earlier compatibility audits are
  historical evidence, not obligations for subsequent refactors.

## Structural hierarchies

- Follow the [mathematical interface guide](docs/development/HierarchyDevelopment.md)
  for Minks components and relative exports, shared parents, implicit class
  binders, coercions, selected instances and migration checks.
- For models and derived structures, implement components first. Name useful
  assembled views without registering a duplicate instance when Minks already
  assembles the interface. See [component-first construction](docs/development/HierarchyDevelopment.md#build-models-and-derived-structures-component-first).
- Complete bundles share one underlying carrier or category. Reuse generated
  parent views and tie dependent choices to the same components. For example,
  CCC exponentials use the products selected by the cartesian parent.
- Give each interface a primary view. A CwF exposes its type-and-term functor;
  a functor acts on objects by coercion and on arrows by `fmap`.

## Code and naming

- Write documentation and comments in English throughout the repository, including
  tests, build configuration and tools. Write bilingual coqdoc for the Cats
  library under `theories/`, which supplies the English and Chinese reading editions.
  Minks follows its own English-language [contributor guide](minks/AGENTS.md).

- Under `theories/`, write source documentation in coqdoc syntax: `(** ... *)`, `[term]` for
  code, and coqdoc headings, lists and blocks rather than Markdown. In every
  documentation item use separate comment blocks, English first and Chinese
  second. Document each definition and public lemma where practical,
  explaining its mathematical role and important assumptions; keep routine
  laws concise. Leave a blank line after every source comment before the
  following declaration or text, and between a record field and the next
  documentation block.
- Under `theories/`, introduce every `Section` with a bilingual coqdoc title or opening prose,
  following the [section-opening requirements](docs/development/ExportRequirements.md#section-openings).
  Explain its local assumptions and the theory developed next; do not rely on
  the Rocq section name to separate it from preceding code in reading editions.
- Follow the [source layout guide](docs/development/CodeStyle.md) for imports, binder
  groups, equation and proof line breaks, notation, and record layout.
  Preserve the hand-reviewed formatting of the surrounding source.
- Follow nearby notation, universe polymorphism, and typeclass conventions.
  Prefer existing public mathematical notation throughout declarations,
  construction bodies and proofs; use underlying names and explicit arguments
  where notation cannot express the needed information or resolve ambiguity.
  Design shared, exported notation alongside new operations; avoid local
  notation aliases. Prefer UTF-8 and pair/projection notation. Check scopes,
  precedence, and chaining. Use compact property/structure tags after `⦂`.
  Use `→` and `⇒` for ordinary arrows; extend them with `-` when needed,
  rather than using alternative long-arrow Unicode characters. Distinct
  symbols may express distinct meanings, such as `↣` for monomorphisms.
  Use `∏`/`∐` for indexed products/coproducts; reserve `Π` for Pi-types.
- Follow the [interface guide](docs/development/HierarchyDevelopment.md) for concise
  theorem applications and proofs using public laws. Check `Proper` through
  an actual setoid rewrite. When a Type-valued witness needs direct primitive
  applications for reduction, verify that computation in a consumer.
- For the multiplicative algebra chain, declare each notation once in the
  Core module that introduces its operation, share `algebra_scope` (`%alg`),
  and inherit declarations through `Require Export`. Child layers add only
  their new operations' notation, without per-layer scopes or Notations
  modules. Open the scope locally in each client. `Reserved Notation` /
  `Reserved Infix` fix grammar before interpretation when declaration order
  or shared syntax warrants it; they neither bind an operation nor export
  or open a scope. Keep numeral grammar unchanged and follow the
  [field notation rules](docs/development/CodeStyle.md#notation-and-records).
- Use `Program Definition`/`Program Instance`/`Program Canonical` with named
  record fields for data, then explicit `Next Obligation` proofs. For
  single-field wrappers, prefer a short named constructor such as `Lift x`.
  The default `cats_obligation` only introduces parameters and runs `cbn`;
  do not restore automatic destruction of dependent witnesses. For staged
  proofs, use named fields with `refine`, avoiding positional constructors.
- Close proof-only lemmas and individual `Program` obligations with `Qed`,
  including respectfulness, functor laws, naturality, and coherence.
  Keep operations, inverse maps, transports, and projected computational
  witnesses transparent. Use `Defined` when a caller needs reduction.
  Decide by use, regardless of whether the goal lives in `Prop` or `Type`.
  If dependent conversion or guardedness needs a proof body, record the
  dependency beside the proof and check a representative consumer.
  Keep the parent structure transparent when its operations compute.
  See [Proof transparency](docs/development/CodeStyle.md#proof-transparency).
  Never finish with `Admitted`, `Admit Obligations`, or new axioms.
  Make any additional assumptions explicit.
- Structures/constructions use capitalized names; helpers use `snake_case`.
  Use `is_*` for predicates, `Is*` for property classes, `Has*` for chosen
  structures and `*Eq` for equivalences. Name witnesses of a class on a
  subject `<subject>_<Class>` (e.g. `QuasiInv_HasTerminal`) for both
  `Definition` and `Instance`. Decide registration separately. Keep packed
  construction names such as `QuasiInvCCC` together.
- Use `Inv` / `inv` for inverse in identifiers, including `QuasiInv` /
  `quasi_inv`. Check both the stem and the class suffix during migrations.
- Preserve abbreviations: `S` = setoid, `C` = category, `F` = functor,
  `N` = natural transformation, `r`/`resp` = respectful, `v` = vertical.
  `_resp` names respectful maps; `_proper` names preservation laws.
- Use `Fct` for the functor type, `FctCat` for functor categories, and `Adj`
  / `adj` for the reviewed adjunction family; retain `adjunct` / `unadjunct`
  for the distinct Hom-transposition operations. Use `Diag` for `Diagonal`,
  `Gen` for `Generator`/`Generators`, `Obj` for `Object`/`Objects`,
  and `Vtx` for `Vertex`, retaining kind suffixes such as `S` for setoids.
  Maintain the exact public rename map and pending families in
  [the abbreviation guide](docs/development/Abbreviations.md),
  updating source coqdoc, English guides and clients with each batch. Keep module paths
  and descriptive helper names unless individually reviewed.
- Use `Clos` for generic closures and raw generated relations, with `*ClosOp`
  for packaged relation-closure operators. Use `Exp` for named exponential
  constructions, `Cart` for reviewed cartesian constructions, and `Prof` /
  `prof_` for the reviewed profunctor family, including public operations,
  laws and fields. Retain fixed-data `HasExponential`; module paths and
  existing notation stay unchanged.
- Name a category of structures `XCat` after its object kind `X`, as in
  `MonoidCat` and `ModuleCat R`. Distinguish internal objects (`MonoidObjCat C`)
  and constructions on a single structure (`MonoidOneObjCat M`). See the
  [category naming map](docs/development/Abbreviations.md#categories-of-structures).
- Use the direct natural-transformation constructions `IdN`, `CompN`,
  `InvN`, `WhiskerLN`, `WhiskerRN`, `HCompN` and `OpN`. Use `MakeNat` for
  the components and their naturality witness, or `NatOfComponents` when
  the family is already packed as `Components`. Keep `nt` for evaluation,
  `nat_*` for reviewed laws and `NatPrism*` for the prism family.
  Use `CartCat`, `CCC`, `Topos` and `ETCS` for complete records, with the
  single parent chain `ETCS → Topos → CCC → CartCat → Cat`. Name their
  views `ETCSToTopos`, `ToposToCCC`, `CCCToCartCat` and `CartCatToCat`.
  Use `MakeCartCat` over a category. Keep fixed-category choices as `Has*`.
  Freyd values select `hasValueTerminal` and `hasValueProduct` on their
  named category rather than storing another category bundle.
- Use `Comm` for reviewed `Commutative` names and `Ext` / `ext` for
  reviewed `Extension` / `extension` names. Use `Of` rather than `From`
  in names for constructing one presentation from supplied data, as in
  `MonoidOfSemigroup`. Migrate existing families in bounded steps; module paths,
  descriptive prose and Rocq's `From ... Require` command are unaffected.
- Use the generated `MakeTarget` constructor for stored components, including
  whole bases introduced by `over` as in `MakeMagma` and `MakeGpd`.
  For a direct `extends` parent, use the generated `TargetOfParent` packer
  such as `SemigroupOfMagma`, `MonoidOfSemigroup` or `GroupOfMonoid`.
  Use the corresponding `TargetToParent` view. Avoid repacking wrappers.
- Use `Gpd`, `IsGpd`, `isGpd` and `gpd_*` for the reviewed groupoid
  interface, laws and operations. Select the stored `isGpd` component
  through `Gpd_isGpd`. Use `_IsGpd` in related instance names.
  Keep one inverse operation on the fixed-category property interface;
  bundle clients pass their stored witness when selecting evidence explicitly.
  Module paths and descriptive prose retain `Groupoid` / groupoid.
- Use `DivRing` for division rings and keep the `Algebra/Ring/Division.v` path.
- Use `Div` / `div` for the reviewed division interface: `HasDivR`,
  `HasDivL` and `div_r`. Direction is the `R`/`L` or `_r`/`_l` suffix;
  respectful maps retain `_resp`. Left division stays the same right-division
  theory on the opposite category. Keep the `Division.v` module path.
- For a law about a [named construction](docs/development/HierarchyDevelopment.md#naming-laws-of-a-construction),
  use `<subject>_<law>`. Copy the exact identifier, including case and
  kind suffix, as in `RestrictScalarsF_fully_faithful`. Write the law
  in `snake_case` whether declared by `Lemma`, `Theorem` or `Definition`.
  Reuse descriptive endings (`_id`, `_comp`, `_inv`, `_iso`, `_unique`,
  `_β1`, `_η`). Avoid the prefix `axiom_`.
- Keep general laws in `snake_case`.
  Define an operation once at its weakest structure. Use role-neutral
  names from `HasMagma` onward, including `bop`, `bop_proper`, `bop_unit`,
  `assoc`, `comm`, `unit_l/r`, `inv_l/r` and `cancel_l/r`. Apply those laws
  directly in rings. Disambiguate with operands or the selected component.
  Keep role names for mixed laws such as `mul_add_l`. Do not generate
  structure-prefixed forwarding aliases at each inheritance level. Review
  collisions, qualification and selected evidence before shortening names.
  `_universal` denotes the full universal property; distinguish mediator
  uniqueness from object uniqueness. Follow local spelling; update references
  together when renaming, without unnecessary compatibility aliases.

## Organization and workflow

- For website and book export work, follow
  [the export requirements](docs/development/ExportRequirements.md). Keep future export
  presentation conventions in that file; use the documentation guide for
  commands, dependencies and implementation status.
- For mathematical illustrations, follow the
  [PDF diagram requirements](docs/development/ExportRequirements.md#learning-paths-and-mathematical-diagrams):
  use native TikZ-cd in coqdoc; defer webpage diagrams unless explicitly requested.
- Organize models by mathematical subject. Keep concrete carriers and
  their structures under `Data/<carrier>/`. Place universal properties
  with the theory they instantiate, as in `Algebra/Ring/Initial.v` for
  the initiality of the integer ring. Keep categories of structures
  with their theories, including `Algebra/Ring/Category.v` and `Set/Category/`.
  Foundational setoids and respectful maps must remain independent of
  categories. Keep `Set.Category.Core` dependent only on `Cat.Core` and
  import extensions individually.
- When a theory has a subdirectory for extensions, keep its foundational module
  in `<Theory>/Core.v`, rather than a same-name file beside the directory.
- Inspect Git status and preserve user work. When asked to save experiments,
  use a named stash including relevant untracked files, verify it, and report
  restoration instructions. Do not automatically reapply or discard it.
  Distinguish committed-baseline findings from experimental code.
- Keep related issues current after meaningful changes and commits:
  update checklists, link evidence, and note remaining work. Distinguish
  committed tests from temporary checks; close issues once acceptance criteria
  are met. Keep CI status out of issue comments.
- Use the project opam switch `rocq-cats` with Rocq 9.3.0, Stdlib 9.2.0 and
  Dune 3.23.1:
  `opam exec --switch=rocq-cats -- <command>`. Check tool resolution and versions
  before diagnosing failures. Do not change global shell settings or upgrade
  shared environments without explicit authorization.
- Follow [development checks](docs/development/Testing.md). Run the Cats regression
  suite with `@check-tests`, or build an individual test file's `.vo` target
  when checking a specific change. Build affected library modules and consumers.
- Stable task checkpoints normally require affected theory/test targets, not
  an automatic full build before every local commit. For broad foundational/API
  changes, settle interfaces, names and formatting before one full library
  check plus relevant regressions; run `@check-tests` when many test families
  are affected or the consumer boundary is uncertain. Integration requires
  `@check-library` plus relevant regressions at the exact candidate SHA;
  complete tests remain in CI. `@all` includes tests and is not library-only.
- Repeat checks only for changed relevant inputs, failures or unresolved
  concerns; reuse results when source/dependencies, toolchain and check inputs
  are unchanged. Do not add routine formatting during expensive validation.
  Build required dependencies before temporary audits. Use `Print Assumptions`,
  strict-universe and computation checks where the change can affect them,
  without mechanically rerunning every historical audit. Report actual coverage.
- Prefer general proofs and temporary checks to redundant tests. Retain tests
  only for concrete interface regressions; keep reusable mathematics in theory
  modules and routine assumption output out of compiled sources.
- Do not edit generated `_build/` files or `rocq-cats.opam` (edit `dune-project`).
  Avoid cleaning without evidence of stale artifacts. Report actual checks,
  toolchain, and remaining limitations; local success does not establish CI.

## Parallel worktrees

- All participating sessions already exist; the user designates their roles,
  including integrator/coordinator and workers. No session creates, spawns or
  clones sessions, enrolls other sessions on its own, or assigns/changes session
  roles. Missing participants or role changes go back to the user; task
  coordination stays within the user-designated roles.
- A user-designated worker starts its assigned task directly in its own branch
  and worktree. At a committed, validated checkpoint, it sends an integration
  request to the designated integrator; no startup handshake or preliminary
  availability check is required. If delivery fails, the worker preserves its
  checkpoint and pauses rather than integrating itself.
- This section states mandatory rules; the Rocq-Cats-specific experimental
  [parallel development protocol](docs/development/ParallelDevelopment.md) specifies their
  execution and recovery, subordinate to these rules. Defer reusable skill
  extraction until the concrete protocol has been tested.
- Start each bounded task on a short branch in the assigned worktree.
  Always branch from **that worktree's latest commit**, even when the
  preceding task awaits integration.
  Verify that `HEAD` is that commit before running `git switch -c <branch> HEAD`.
  If the checkout is stale, recover the latest local tip first. Never switch
  back to `typeprop` or `origin/typeprop` just to create a branch.
  Only the designated integrator updates `typeprop`. Workers commit and push
  their own branches in their assigned worktrees.
- Agree on shared interfaces before parallel implementation. Assign each shared
  foundation to one prerequisite task; integrate it independently, without waiting
  for the rest of that feature. When another worktree owns a prerequisite,
  wait for its integration before dependent edits. Synchronize while preserving
  this worktree's own commits. Never implement the same foundation twice.
  Give global renames and reorganizations one owner and integrate them
  before other worktrees depend on them.
  Before parallel work starts, record the owning session/task, branch and
  prerequisite issue links in the relevant issue so ownership and waiting tasks
  are explicit.
- For a shared migration, give the foundation and its directly propagated client
  adaptations one owner. Review explicit universe arguments by semantic role,
  including shared ambient levels and derived arities, rather than truncating slots by
  count. Other workers continue independent work; dependent edits resume only
  against the accepted interface, with affected consumers validated.
- Submit coherent, independently reviewable mathematical milestones: core
  construction, principal laws/coherence and meaningful consumers or models
  where available. Do not split solely for auxiliary lemmas or thin wrappers,
  or impose file/commit quotas. Shared prerequisites still integrate promptly.
  A staged Minks migration accepts only its submitted unit and actual clients;
  an older frozen batch is not an accepted baseline or implicitly released work.
- Keep `_build/` and generated outputs separate per worktree. Reuse the initialized
  toolchain without modifying shared opam environments during parallel work.
  Branches, remotes and stash are shared Git state, not private to each worktree.
- Accept worker integration requests in full, one frozen submission at a time.
  The integrator is responsible for bringing all submitted progress into
  `typeprop`. On detached HEAD in its own reusable validation worktree, rebase
  as needed, verify and omit only changes already integrated, resolve overlaps,
  and adapt interfaces, proofs and actual consumers to the current baseline
  without losing the submitted behavior. Do not create a validation branch or
  change the worker's source branch/worktree. Compare the submitted scope with
  the result, including equivalent work already on `typeprop` and adaptations.
  Do not reject, narrow, or close a request after accepting only part of it.
  If preserving both sides requires a substantive user decision, report the
  exact conflict to the user and tell the submitting worker and workers whose
  work depends on this handoff to pause and preserve their checkpoints. Keep
  the full request pending. Do not push a partial result or direct the
  submitting worker to start its next task. The integrator may investigate and
  repair independent parts in the validation worktree while waiting. Resume
  the affected work only after the decision is resolved and the full result
  is validated, pushed and communicated, unless the user explicitly directs
  otherwise. Only the user may withdraw or narrow the scope. Validate the
  exact result and affected dependents, then
  fast-forward and push `typeprop`. If the baseline advances, rebase and
  revalidate first. Do not create merge commits or rewrite `typeprop`. Any
  worker-owned published history rewrite still requires coordination and
  `--force-with-lease`; avoid repeated cherry-picks.
- Update source coqdoc with the code. Integration acceptance requires
  a successful `@check-library` build and relevant regressions with the project
  toolchain at the exact candidate SHA. Full tests remain in CI. HTML/PDF
  exports are separate documentation tasks, performed when requested; they are
  not routine integration or batch acceptance requirements.
- Git commits and branch refs record integration state. Coordinate ongoing work
  through direct session messages; keep no separate coordination issue or runtime
  registry. Workers alone write their assigned source branches/worktrees;
  integrator rebases use detached HEAD in its own validation worktree. Resolve overlapping
  ownership before edits. Coordinator takeover requires user designation of an
  existing session, explicit release or stopping the old coordinator, and
  checking Git refs and pending work;
  timeout or peer agreement alone does not grant authority.
- A stable part may integrate before issue completion. Use an ordinary integration
  request stating branch/SHA and summary, validation, and impact on other work.
  No proposal/event IDs, fixed schema or message state machine is needed. The
  submitted SHA need not contain the latest `typeprop`. Keep the source branch
  unchanged while it is processed; agree replacements with the integrator and
  report fresh validation. Reply with the integrated SHA and, after rebase, its
  source SHA, or a pause reason and next action. A follow-up branch can
  continue from the frozen tip. Integrate predecessors first. When synchronizing,
  carry forward all later work and omit only verified, already integrated patches.
- When replacing a frozen submission, explicitly withdraw the old candidate
  from acceptance and identify the replacement branch/SHA and validation.
  Coordinate the replacement with the integrator; preserve the old source ref
  and experiments. Compare only unaccepted patches with their source/result
  mapping, and report adaptation changes separately from equivalent patches.
- As part of closing a completed worker task, its owner must promptly delete
  the local and remote task branches once the integrator confirms all changes
  are accepted, source/result SHAs are recorded, and no pending handoff,
  dependent work or retention need remains. Do not wait for a periodic cleanup.
  For rebased submissions, check the source/result mapping and equivalent
  patches, not only `git branch --merged`. Keep a durable ref when original
  commits must remain available; recorded SHAs alone do not preserve them.
  Check worktree attachments and preserve reusable worktrees/build caches;
  retain branches whenever their status is uncertain.
- While the integrator validates a frozen submission, other workers continue in
  their own worktrees, including during breaking API changes. After verifying
  the pushed result, send it once per recipient according to the reviewed
  impact. The submitting worker synchronizes with the accepted result and
  continues its assigned work unless the user has directed a pause. L0 covers
  the submitting worker, L1 also covers affected consumers, and L2 covers all
  active workers. Include the integrated SHA, affected interface and action.
  Major integration results may also be broadcast to all participating workspaces
  when authorized by the user; wider delivery does not change semantic impact,
  resume paused work, or require unrelated synchronization/builds.
- Integration notices are one-way. Affected workers preserve local work at a
  safe checkpoint, synchronize and validate before continuing dependent edits.
  Reply only for a blocker or a decision requiring coordination. A failed
  handoff pauses the work that depends on it.
- Before changing a shared toolchain, wait for explicit confirmation from each
  affected session that it has stopped using it.

## Learnings

- Name concrete Applicative values with an `A` suffix, such as `ReaderA`.
  Use `Applicative` for the packed structure and `HasApplicative` for its mixin; underlying functor values
  retain the `F` suffix.
- Name concrete model modules after the model, such as `Set/Computational/Reader.v`.
  Keep shared interface theory in its theory modules, such as `Cat/Applicative/`.
- For sequencing laws, use contextual equations such as `monad_pair_pre`
  before unfolding computations stored as ordinary context. Unrestricted
  unfolding can copy entire computations during substitution. Keep any
  proof-only opacity local, restore transparency before exposing clients,
  and verify concrete reductions after import.
- Expose pointwise inverse laws with an abstract value before applying
  them to large lifted computations, as in
  [static_recovery_inv_l](theories/Set/Computational/StaticArrow.v).
  Apply these lemmas and explicitly instantiated functor laws to the computed
  values; extracting inverse-witness equations directly can normalize the
  entire computation. Keep the maps transparent.
- Pin ambient carrier/equality levels in concrete model transformations as
  well as their underlying functors, as in `StatePureN`. Inferred downstream
  signatures can otherwise identify levels which the functor kept separate;
  probe the completed structure at strict levels.
- Native Hom isomorphisms in one `SetCat` use a common carrier/equality
  bound. For general fully faithful inverses, use the Type-valued fullness
  preimages, as in `Functor.FullyFaithful`, to retain independent category
  hom levels; raise both setoids explicitly when a common ambient Hom
  isomorphism is needed. Check strict category levels before specializing.
- Separate ordinary monoidal context action from its cartesian operations,
  as in `Computational.Arrow.Core` and `Cartesian`. Introduce products,
  exchange, projection and duplication only at the layer that uses them;
  carrying a tensor context does not require symmetry or effect interchange.
- Reconstructing a tensor bifunctor from separate actions recovers a supplied
  bimap up to `HomEq`, not generally by conversion. Use comparisons such as
  `cartesian_tensor_map` or `endomorphism_tensor_map` before specializing
  natural-transformation equations to components; keep tensorator endpoints
  on that same derived tensor functor. When preservation predicates change,
  rebuild subset morphisms with transported law witnesses and the same
  underlying arrow, without equality of law records.
  In contextual liftings, pin composition's intermediate object to the
  chosen product. Apply general laws by `HomEq` when inferred tensor
  boundaries prevent rewriting, rather than unfolding those structures.
- Use `InducedF` for identity-on-objects pure inclusions. When value and
  computation objects share a type, pin the ambient category in structural
  and context clients; object arguments alone do not determine the hom-sets.
  Pin category arguments on laws too, and use the pure functor into the
  indexed category when working there.
  For strict preservation, use the same chosen object-equality boundaries
  throughout the arrow laws, without identifying equality witnesses.
- Represent coherent context boundaries as natural transformations and
  natural isomorphisms. Derive transported naturality with
  `nt_naturality_boundary`; its incoming boundary only needs naturality,
  while its outgoing boundary must be invertible.
