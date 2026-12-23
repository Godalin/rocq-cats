# Parallel development with communicating sessions

[AGENTS.md](../../AGENTS.md#parallel-worktrees) states the mandatory rules;
this document explains their execution. Git commits and branch refs record
integration state. Coordinate ongoing work through direct session messages,
without a separate coordination issue or runtime status table.

## 1. Roles and starting work

All sessions already exist, and the user designates their roles. No session
creates other sessions or assigns/changes session roles. Only the designated
integrator advances `typeprop`; workers own their source branches and independent
worktrees. The integrator rebases submitted commits with a detached HEAD in its own
reusable validation worktree; it does not create a validation branch. No session edits another's worktree.

A designated worker starts its task directly. When a stable part is committed
and validated, it sends an integration request. No startup handshake is needed.

### Starting a branch in an existing worktree

Always branch from this worktree's latest commit, including local commits
that have not been pushed or integrated. Check `git status -sb` and
`git log -1 --oneline` against the last task checkpoint. If a checkout
moved away from it, use the previous branch and `git reflog show HEAD` to
locate the latest work. Preserve edits before switching. Once verified, run
`git switch -c <branch> HEAD` and confirm the commit stayed the same.

For example, if this worktree advanced from `A` to `B` while `typeprop`
stayed at `A`, the next branch starts at `B`. This also applies while
`B` is frozen for integration. Leave the submitted branch untouched and
commit new work on the new branch. Submit the tasks in dependency order.

Shared foundations and global renames have one owner. Wait for another
worktree's prerequisite to integrate before using it. Preserve local
progress when synchronizing with that result.

### Choosing a milestone

Choose a coherent, independently reviewable milestone: the core construction,
principal laws or coherence, and meaningful consumers or models where available.
Finish adjacent steps in the same mathematical unit rather than handing off each
helper lemma or thin wrapper. There is no file/commit quota or requirement to
finish an entire theory. Shared prerequisites and genuine interface decisions,
ownership conflicts or blockers still require timely coordination. Do not enlarge
an already frozen submission to meet this guidance.

For a cross-library migration, one owner handles the shared prerequisite and
its directly propagated client adaptations. With explicit universe arguments,
count all levels (including shared ambient ones) and compare old/new semantic roles,
constraints and derived arities. A slot-count change is not a license for blind
truncation or textual replacement. Select strict-level and computational checks
for actual consumers under the existing mathematical interface requirements.
Other workers preserve checkpoints and continue independent mathematics; they
do not duplicate the prerequisite or adapt to an unaccepted candidate interface.

During editing, build concrete affected targets and representative consumers.
For broad foundational/API refactors, settle design and naming before running
the necessary full validation for the stable submission; do not rerun
`@all @runtest @install` after each small edit. Reuse passed checks when their
source/dependencies, toolchain and check inputs are unchanged; rerun for relevant
changes, failures or unresolved concerns. Build dependencies before temporary
audits. Select assumption, strict-universe and computation checks by impact,
without mechanically repeating every historical audit. The integrator still
validates the exact resulting SHA under the acceptance rule below.

## 2. Integration request and reply

Use an ordinary message containing three things:

1. **Change:** branch, commit SHA and a short summary.
2. **Validation:** checks run and their results for that commit.
3. **Impact:** affected interfaces/consumers, whether the change is breaking,
   and who may need to synchronize. State uncertainty when impact is unclear.

A worker may submit a specified stable part of a larger task. The integrator
must accept the full submitted scope; accepting another smaller request does not
close it. The submitted SHA need not contain the latest `typeprop`; the
integrator handles that rebase.
Keep the source branch at the reported SHA while it is being processed.
Other workers continue working in their own worktrees, including during
breaking API migrations. If it
needs further edits, agree with the integrator before replacing the request,
then send the new SHA and validation. No separate proposal, event number or
fixed schema is required.

After checking Git, the integrator replies **“integrated” with the resulting
SHA** (and source SHA if rebased), or reports the exact unresolved conflict
and next action while keeping the full request pending. A failed delivery leaves
the worker paused with its work preserved; it must not integrate itself. When a
substantive decision is needed, tell the submitting worker and workers who
depend on the handoff to pause and preserve their checkpoints. A partial result
does not release that pause. Resume only after the decision is resolved and the
full result is validated, pushed and communicated, unless the user explicitly
directs otherwise.

If synchronization or repair requires a replacement frozen candidate, explicitly
withdraw the old candidate from acceptance and agree the replacement with the
integrator. Report the replacement branch/SHA, its accepted baseline and actual
validation. Preserve the original source ref and experiments. Compare the
unaccepted patches with their source/result mapping; distinguish equivalent
rebased patches from additional client adaptations. The integrator processes
only the agreed replacement, not both copies. Use ordinary messages, without a
new confirmation protocol or registry.

Staged Minks migrations are accepted per submitted mathematical unit, including
its actual clients. Neither publication nor validation of an older whole batch
makes its remaining engine, interface or naming changes part of the baseline.
Use accepted source/result mappings when extracting the next unit; do not replay
already accepted prerequisites. State any remaining dependency or user approval
boundary explicitly rather than treating partial acceptance as a blanket release.

After integration, verify the source and result SHAs before synchronizing.
If the integrator rebased `B` to `B'` and the worktree has since reached
`C`, carry only the commits after `B` onto `B'`. Keep the resulting tip
as the starting point for the next branch. Moving straight to `B'` is safe
only when there is no later work. Coordinate any published history rewrite
as required by [AGENTS.md](../../AGENTS.md#parallel-worktrees).

As part of closing a completed task, the worker who owns it must promptly
delete its local and remote branches once the integrator confirms that all
changes are accepted, the source/result SHAs are recorded, and no pending
handoff, dependent work or retention need remains. Do not wait for a periodic
cleanup. Retain branches still needed for audit or recovery, or whose status is
uncertain. For rebased integration, verify the source/result mapping and patch
equivalence; `git branch --merged` alone is insufficient. If the exact original
commits must remain available, retain a durable Git ref: recording their SHAs
alone does not keep them reachable. Check worktree attachments before deleting
branches, switching only your own clean worktree when needed. Branch cleanup
does not require removing worktrees or clearing their reusable build caches.

## 3. Serial integration

1. Check the requested commit, task scope and prerequisites. Confirm affected
   consumers from the actual declarations/imports and session discussion;
   include implicit parameters, instances, coercions, notation and universes.
2. In the integrator-owned reusable validation worktree, run
   `git switch --detach <submitted-sha>`. Do not create a branch for validation.
   Rebase onto the latest `typeprop` when needed, leaving the worker's source
   branch and worktree unchanged. The integrator verifies equivalent changes
   already on the mainline, omits duplicate patches, resolves overlaps, and
   makes the interface, proof and consumer adaptations needed to preserve the
   submitted behavior. Compare the full request against the result and explain
   both deduplication and adaptations. Never treat partial acceptance as closure
   or narrow the request without the user. If both sides cannot be preserved
   without a substantive choice, report the exact conflict to the user, pause
   the submitting worker and affected dependent work, and keep the full request
   pending. The integrator may continue independent repairs in the validation
   worktree; do not push a partial result or direct the submitter to start its
   next task.
3. Validate the exact resulting candidate and affected dependents with the project
   `rocq-cats` switch. Apply the existing mathematical and source coqdoc
   requirements, checking `Print Assumptions` when appropriate. Keep build
   outputs separate per worktree; do not modify shared toolchains.
4. Before advancing, confirm the candidate
   and `typeprop` still match the validated SHAs and the integration checkout is
   clean. Fast-forward one branch at a time with `git merge --ff-only <sha>`;
   allow no merge commits or rewriting of `typeprop`. If the baseline advances,
   the integrator rebases again in its worktree and renews validation. Any other
   candidate SHA change also requires renewed validation.
5. Verify the resulting Git ref and send the scoped result described below.
   Failure before advancement leaves `typeprop` unchanged. If notification or
   push fails after advancement, inspect refs before retrying; do not integrate
   the same change twice or claim remote publication without verifying it.

Integration acceptance requires the library to build successfully with the
project toolchain: `opam exec --switch=rocq-cats -- dune build @check-library`,
plus relevant regressions selected by [the testing guide](Testing.md).
Task checkpoints use affected targets; complete tests remain in CI. A library
build failure blocks acceptance until repaired. HTML/PDF exports are separate
documentation tasks, performed when requested according to
[the documentation guide](Documentation.md); they are not routine integration
or batch acceptance requirements. Preserve integrated history and distinguish
local validation from CI.

## 4. Notifications and synchronization

Route by semantic impact on active work. The worker reports likely impact;
the integrator confirms it. If uncertain, ask the relevant sessions or widen
notification scope. A changed file count or directory alone cannot determine it.

| Scope | Recipients | Typical effect |
| --- | --- | --- |
| L0 Local | Origin worker | Private proof/implementation, unchanged public behavior |
| L1 Targeted | Origin and affected consumers | Shared API or dependency used by particular tasks |
| L2 Global | All active workers | Foundational contracts, global notation/instances, toolchain or workflow |

After verifying the pushed fast-forward, the integrator sends the integrated
SHA, the affected interface and any required action once to each recipient.
The result sent to the submitting worker also serves as its notice: synchronize
with that result and continue the assigned work unless the user has directed a
pause. Include the source SHA when the submission was rebased.

When the user authorizes broader delivery, major integration results may be
broadcast to all participating workspaces, including paused ones. State semantic
impact and required action separately from recipient scope: an additive result
does not become L2 merely because it is widely broadcast. A notice alone does
not resume paused work, require unrelated synchronization/builds, or approve an
unaccepted candidate. An explicit user instruction to resume work takes precedence.

Recipients do not acknowledge receipt. For a breaking API change, each
affected worker preserves local work at a safe checkpoint, synchronizes with
the integrated revision and validates its affected consumers before resuming
dependent edits. For a compatible change, synchronize before using the new
interface. Reply only if a conflict, failed check or coordination decision
blocks progress.

Changing a shared toolchain requires an explicit stop confirmation from each
affected session before the change begins. For example, “Stopped using the
shared switch” is sufficient.

## 5. Problems and recovery

| Situation | Action |
| --- | --- |
| Dirty worktree or running build | Reach a safe checkpoint and preserve work before Git operations; never discard user edits |
| Conflict or failed validation | The integrator repairs overlaps, interfaces, proofs and consumers in the validation worktree and revalidates the exact result. If both sides cannot be preserved as specified, ask the user to decide, pause the submitter and affected dependent work, and keep the full request pending without pushing a partial result. |
| Missing, repeated or late message | Check Git history and source/result SHAs in replies; rebased source SHAs may not be ancestors, so confirm equivalent patches before replaying |
| Unreachable session | Preserve work and pause the affected task/handoff until contact resumes |
| Restart or uncertain push result | Inspect actual local/remote refs, then confirm unfinished actions through normal messages |
| Coordinator replacement or overlapping ownership | Pause disputed work; the user designates any replacement session, and the old coordinator must release authority or stop before the new one integrates |

For experimental preservation, follow the existing named-stash requirements;
never automatically stash, reapply, discard or clean work. Recovery uses Git and
direct messages, without a startup handshake or an additional state database.

## 6. Checking the workflow

Evaluate ordinary integration, a requested pause, each notification scope,
breaking synchronization, and stale/failed requests. Use Git history, actual
build results and session messages to check outcomes, including missed/repeated
messages and recovery. This document prescribes the workflow, not current tasks
or trial results. Keep lasting task conclusions in the relevant issue under
the existing rules; do not include CI status in issue comments. Defer reusable
skill extraction until the concrete workflow has been tested.
