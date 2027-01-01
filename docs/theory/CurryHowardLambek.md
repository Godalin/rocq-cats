# Curry–Howard–Lambek for simple types

The comparison covers truth, conjunction and implication, with unit,
products and functions on the term side. An open proof records which
occurrence of a repeated premise it uses. A proof of provability alone
does not determine that choice.

The choice of type constructors determines the scope of `CHL/Simple`.
Its `Theory` subdirectory lets the primitive operations and equations
vary while keeping the same simple types.

## Where to start

| Question | Entry point |
| --- | --- |
| How does cut act on proofs? | [IPC substitution](../../theories/Logic/IPC/CCC/Substitution.v) |
| Which proofs count as equal? | [IPC equations](../../theories/Logic/IPC/CCC/Equation.v) |
| What represents an open term? | [Term presheaves](../../theories/STLC/TermPresheaf/Core.v) |
| Why are the proof and term models isomorphic? | [Initial models](../../theories/CHL/Simple/CurryHoward.v) |
| How do I compute a translation on trees? | [Syntax translation](../../theories/CHL/Simple/Core.v) |
| Which full IPC trees come from the fragment? | [Inclusion](../../theories/Logic/IPC/CCC/Inclusion.v) |
| Where do operations and equations enter? | [CCC presentations](../../theories/Cat/CCC/Presentation/Syntax.v) |

## Two independent constructions

The [fragment calculus](../../theories/Logic/IPC/CCC/Core.v) restricts
all formulas in a derivation by construction. The arrows of
[`ProofCCC`](../../theories/Logic/IPC/CCC/Category.v) are single-premise
proofs with the generated proof equations. Cut gives composition.
[Interpretation](../../theories/Logic/IPC/CCC/Interpretation.v) evaluates
the rules directly in a CCC. [`ProofModel_initial`](../../theories/Logic/IPC/CCC/Universal.v)
proves the universal property by comparing an arbitrary interpretation
with this evaluation. This route needs no term calculus.

[STLC](../../theories/STLC/Syntax.v) uses typed variables and terms.
[`TyModel` and `CtxModel`](../../theories/STLC/Model.v) present the
same free CCC by types and by finite contexts. A type maps to a
singleton context. Packing a context forms an iterated product starting
at the terminal object, so a packed singleton has a terminal factor.
`HowardLambekModelIso` accounts for that factor on each generator.

For fixed labels $B$, [`CCCModelCat B`](../../theories/Cat/CCC/Model.v)
remembers the objects assigned to the labels. A model map preserves
CCC structure and supplies a comparison isomorphism at each label.
Equality of model maps requires a natural isomorphism compatible with
those comparisons. The [free object formulation](../../theories/Cat/CCC/Free.v)
expresses the same universal mapping problem using a discrete diagram.

[CurryHoward](../../theories/CHL/Simple/CurryHoward.v) compares these
models at successively weaker interfaces. [Presheaf](../../theories/CHL/Simple/Presheaf.v)
then recovers the comparison on open proofs.

| Interface | Witness | Construction |
| --- | --- | --- |
| `CCCModelCat B` | `IPCTypeModelIso` | Uniqueness of the two initial models |
| `CCCModelCat B` | `IPCContextModelIso` | Compose with `HowardLambekModelIso` |
| `CCCCat` | `IPCContextCCCIso` | Forget the named generators |
| `CatCat` | `IPCContextCatIso` | Forget preservation of CCC structure |
| `Psh (CtxCat B)` | `IPCRepresentablePshIso` | Pull the proof Hom presheaf back along the inverse comparison |

The last row uses full faithfulness and singleton representability.
All presheaves there live over the same context category. In `CatCat`
and `CCCCat`, functor equality is natural isomorphism. The inverse
laws therefore express categorical equivalence in the usual terminology.

## Computing with proofs

[Core](../../theories/CHL/Simple/Core.v) translates trees in both
directions and proves the raw round trips. [Translation](../../theories/CHL/Simple/Translation.v)
packages the results as isomorphisms. `IPCRawIso` compares raw derivations and
terms after translating their indices. `IPCProofTermIso` uses independent
equations on the two sides. The translation commutes with renaming
and simultaneous substitution. This gives a concrete algorithm even
when a comparison by initiality would suffice for existence.

[Inclusion](../../theories/Logic/IPC/CCC/Inclusion.v) embeds the fragment
in [full IPC](../../theories/Logic/IPC/Core.v). `InFragment p` supplies
a derivation whose embedding is exactly the tree `p`. Injectivity of
the embedding makes this preimage unique. `FragmentTreeIso` compares
the image with fragment derivations under raw equality. `FragmentProofIso`
uses the fragment's own proof equations on those preimages. Both
comparisons live entirely in IPC. [FullIPC](../../theories/CHL/Simple/FullIPC.v)
composes the embedding with the term translation. Its partial inverse
on formulas, `read_ty`, recognizes exactly the simple types.
The [shadowing test](../../tests/CHL/Translation.v)
checks that the raw round trip retains a redex and an older premise.

[The syntactic functors](../../theories/CHL/Simple/CurryHoward.v) act
directly on the independently constructed proof and type categories.
A single-premise derivation maps to a singleton substitution containing
its translated term. The inverse translates the substitution's sole
component. Initiality proves the inverse laws of `CurryHowardModelIso`
and compares the two routes in both directions.

- `IPCTypeModelIso_forward` and `IPCTypeModelIso_inverse` compare the
  universal and syntactic maps from proofs to types and back.
- `IPCContextModelIso_forward` and `IPCContextModelIso_inverse` compare
  their composites with the context presentation.

These equalities give natural isomorphisms compatible with the
generators. Only the syntactic maps specify how to compute on a tree.

For arbitrary contexts the [proof presheaf](../../theories/CHL/Simple/Presheaf.v)
uses `ProofS` at the translated premises and conclusion. Its action
uses IPC simultaneous substitution. `open_arrow_coherence`
shows that translating a packed single-premise proof and precomposing
with packing agrees with the presheaf representation.
[Interpreter agreement](../../theories/CHL/Simple/Semantics.v) compares
IPC evaluation in a proof environment with term evaluation in any CCC.

## Reachability and provability

[Reachability](../../theories/Order/Reachability/Core.v) orders objects
by arrows and equates them when there are arrows both ways. It forgets
which arrow was taken. Functors to a poset factor through this order.
[Finite bounds](../../theories/Order/Reachability/Structure.v) come
from terminal objects, products and their duals. [Currying](../../theories/Order/Reachability/CCC.v)
yields the implication adjunction

$$
z \wedge x \le y \quad\Longleftrightarrow\quad z \le (x \Rightarrow y).
$$

[`ReachModelAdj`](../../theories/Order/Reachability/Model.v) lifts the
reflection to models with named generators. It carries an initial CCC
model to an initial implicative meet-semilattice model.
[The IPC Lindenbaum comparison](../../theories/Logic/IPC/CCC/Lindenbaum.v)
identifies proof reachability with fragment formulas under mutual
entailment in full IPC. [The term and context comparisons](../../theories/CHL/Simple/Lindenbaum.v)
commute with the model maps. All three forget proof identity.

## Recovering a term from unrestricted IPC

For a finite context $\Gamma$ and simple conclusion $A$,
each of the following witnesses is equivalent to validity in all
implicative meet-semilattices at a sufficient universe bound.
[Inhabitation](../../theories/STLC/Inhabitation.v) proves the term
case independently. [Provability](../../theories/CHL/Simple/Provability.v)
relates it to proofs and substitutions.

| Witness | Comparison |
| --- | --- |
| IPC fragment derivation | `proof_valid_iff` |
| Typed term | `term_valid_iff` |
| Substitution from $\Gamma$ to the singleton context of $A$ | `arrow_valid_iff` |

Validity means that every valuation sends the meet of the premises
to a lower bound of the conclusion. To read back a term, specialize
to the reachability order of the type category. The resulting bound
is a substitution. The comparison along the unit and the context
packing map recover its component in the original context.

Why does an unrestricted IPC proof suffice? Given a valuation in
$P$, use $P^{\mathrm{op}}$ as a Kripke frame. A world $x$ forces an
atom $b$ when $x \le v(b)$ in $P$.
[`principal_forcing`](../../theories/Logic/IPC/CCC/Lindenbaum.v)
proves the following by induction on fragment formulas. The bridge
`principal_type` specializes the result to translated types.

$$
x \Vdash A \quad\Longleftrightarrow\quad x \le \llbracket A\rrbracket_v.
$$

For implication, test the successor $x \wedge \llbracket A\rrbracket_v$.
Conversely every successor forcing $A$ lies below this meet in $P$.
At the world interpreting the context, every premise holds. Kripke
soundness therefore gives the required bound even if the proof used
disjunction or falsity internally.

For an actual full IPC derivation, `term_of_tree` uses
[IPC conservativity](../../theories/Logic/IPC/CCC/Conservativity.v)
to recover a fragment proof of the same sequent, then translates it.
The tree may change. The [regression](../../tests/CHL/Provability.v)
reads a disjunction detour back to the variable and its abstraction
to the identity.
The comparisons with Heyting validity, Kripke consequence and
topological consequence require no decision procedure for atoms.
For the topological converse, Alexandrov spaces already suffice.
With decidable equality of atoms, `term_or_countermodel` additionally
returns either a typed term or a finite Kripke countermodel.
`tm_inhabitation_decision` keeps the term on success and turns
the countermodel into a refutation of every candidate on failure.

For a CCC with finite coproducts, `ReachHeyting` also interprets
bottom and join. Extending the proof-tree correspondence to full IPC
still requires sum and empty types, their eliminations, commuting
conversions and a bicartesian closed syntax category.

## Normalization and equality

[Normal substitution](../../theories/STLC/Normal/Substitution.v)
substitutes into a long normal form and normalizes again.
`term_normal_iso` expresses this operation naturally on all context
maps. [Substitution equality](../../theories/STLC/Normal/Substitution.v)
is decided componentwise when equality of base labels is decidable.
[`initial_map_eq`](../../theories/STLC/InitialDecision.v) reflects
equality along the comparison with the context model. This yields
`initial_map_decision` for an initial model of the specified generators.
It gives no decision procedure for arbitrary additional equations.

[Proof normalization](../../theories/CHL/Simple/Normalization.v)
compares two algorithms. One transports term normalization through
the isomorphism. The other evaluates the IPC derivation directly
in a presheaf CCC before quoting it.
`proof_readback_agrees` compares the chosen trees and
`proof_readback_iff` characterizes proof equality by raw equality of
the outputs.

## Presentations, internal languages and weak translations

A [CCC presentation](../../theories/Cat/CCC/Presentation/Syntax.v)
starts with type labels and typed primitive arrows. An `Expr X Y`
has one input, with composition, products and evaluation explicit.
An iterated product can represent several inputs. A `LambdaTheory`
adds generating equations. Its [interpretation](../../theories/Cat/CCC/Presentation/Interpretation.v)
must respect those equations. [Comparison](../../theories/Cat/CCC/Presentation/Comparison.v)
extends comparisons of generators compatible with the primitives.
Removing all primitives and equations gives the [free presentation](../../theories/Cat/CCC/Presentation/Free.v).

[InternalLanguage](../../theories/Cat/CCC/Presentation/Language.v)
takes objects as labels, includes arrows as primitives and equates
expressions with equal interpretations. Evaluation and quotation
recover the original CCC up to isomorphism in `CCCCat`.

The [deductive presentation](../../theories/Cat/CCC/Presentation/Deduction.v)
adds explicit elimination rules. `InducedDeductionEq` compares two
deductions by expanding them into expressions and using `ExprEq` for
the translated axioms. This convention differs from the independently
generated equations of the IPC fragment.

`WeakLambdaTheoryCat` and `WeakDeductiveSystemCat`
are induced from `CCCCat`. An arrow acts on the whole syntactic category.
It preserves the chosen structure up to comparison isomorphisms and
may take a primitive to a composite. Equality is natural isomorphism.
[`TheoryCHLIso`](../../theories/CHL/Simple/Theory/Core.v) uses [change of presentation](../../theories/Cat/Induced.v)
for this choice of arrows. A theory of strict maps of signatures
would require a separate comparison. The [fixed-generator square](../../theories/CHL/Simple/Theory/Free.v)
specializes the constructions to bare presentations.

## Relative normalization

[Relative normalization (#75)](https://github.com/Godalin/rocq-cats/issues/75)
uses three categories with the same contexts.

| Category | Arrows | Equality |
| --- | --- | --- |
| `RenamingCat` | variable assignments | pointwise variable equality |
| `RawCtxCat` | simultaneous substitutions | pointwise tree equality |
| `CtxCat` | simultaneous substitutions | pointwise βη derivations |

[Raw](../../theories/STLC/Relative/Raw.v) factors the variable assignment
functor through the raw category. The second functor is full. A raw
projection of a pair is still a redex, so the raw syntax has no assumed
CCC laws for its type constructors.

### What is relative

The formulation adapts [Berry and Fiore, §§5–6](https://arxiv.org/abs/2505.07780)
to total setoid maps. It uses the data visible on the renaming
restriction. The raw family $R$ supplies constructor and observation
maps for each compound type in a target CCC. Write $V$ for ordinary
CCC interpretation at the same atoms. At arrows the two comparisons
obey

$$
q_{A \to B} = \mathsf{lam} \circ (q_B)^{u_A},
\qquad
u_{A \to B} = (u_B)^{q_A} \circ \mathsf{app}.
$$

The product equations use pairing and splitting. At unit quotation
chooses the raw unit and reflection uses terminality. Both maps fix
atomic types. These equations determine the components by induction
for any set of atoms. Contexts present tuples of entries. Naturality
at each variable selection determines the whole transformation from
its singleton components. See [Tuples](../../theories/STLC/Relative/Tuples.v)
and [Comparison](../../theories/STLC/Relative/Comparison.v).
This characterization requires neither inverse laws nor substitution
naturality for the two comparisons. It does not formalize the full
PER-based notion of a Cartesian-pre-closed functor.

### Computation and proofs

[Yoneda](../../theories/STLC/Relative/Yoneda.v) instantiates the raw
family with terms on **all raw substitution worlds**. A context is
represented by its raw substitutions. In
[Algorithm](../../theories/STLC/Relative/Algorithm.v) the computation is

$$
N(\sigma) = q_\Delta(\llbracket\sigma\rrbracket
               (u_\Gamma(\mathrm{id}_\Gamma))).
$$

- `relative_nf_sub_unique` shows that substituting any pair of
  natural transformations satisfying the mixed laws leaves every
  output tree unchanged.
- `relative_nf_sub_complete` gives pointwise tree equality for
  βη-equal substitutions by respectfulness in the presheaf CCC.
- [Gluing](../../theories/STLC/Relative/Gluing.v) relates the quotient
  term to the raw semantic value at each renaming world. At atoms
  it retains a neutral head. At arrow types it tests every related
  argument after every renaming. This is a logical relation with
  computational witnesses.
- [Correctness](../../theories/STLC/Relative/Correctness.v) proves the
  fundamental lemma and gives a long normal tree, its exact raw
  embedding and a βη derivation from the input. The presheaf
  computation uses a common internal size bound. Conversion witnesses
  may inhabit a larger universe.
- [Agreement](../../theories/STLC/Relative/Agreement.v) compares with
  the earlier normalizer. The two realizability relations have the
  same readback on values realizing one term (`quote_reify`).
  This covers arbitrary environments realizing the same substitution
  (`quote_eval`) and reflection of neutrals (`quote_reflect_ne`).
  In reflected identity environments this gives
  `relative_nf t = embed_nf (nf t)`. The same equality holds
  componentwise for substitutions and through the open proof
  comparison. This is equality of the chosen representatives, with
  no assertion about every path of directed reductions.

[Readback on quotient worlds](../../theories/STLC/Relative/Sound.v)
uses the free interpretation into representables. It recovers the
input up to βη. `free_relative_agreement` compares this result with
raw-world normalization in substitution equality.
[`initial_map_nf`](../../theories/STLC/Relative/Initial.v) detects
equality in an initial model by the relative normal forms of its
images in the context model.

## General recursion

The same type has different consequences in the three settings.

- [Full IPC](../../theories/Logic/IPC/Recursion.v) admits a derivation
  of every $A$ from the schema $(A \Rightarrow A) \Rightarrow A$ by
  applying it to the identity. Instantiating $A$ with falsity gives
  `fix_false` in the extension. `fix_not_ipc` refutes that instance in
  ordinary IPC using a single world.
- [In any CCC](../../theories/Cat/CCC/FixedPoint.v), arrows
  $A^A \to A$ supply a global point of every object and hence an arrow
  between every pair. This collapses reachability without using any
  unfolding equation.
- [The recursive presentation](../../theories/Cat/CCC/Presentation/Recursion.v)
  imposes unfolding. Its [Scott interpretation](../../theories/DomainTheory/Recursion.v)
  uses the [continuous least fixed point](../../theories/DomainTheory/DCPO/FixedPoint.v).
  The identity's least fixed point is bottom. On a domain with two
  distinguishable points the projections remain distinct, as checked
  in the [concrete regression](../../tests/CHL/Recursion.v).

[Reading expressions as proofs](../../theories/CHL/Simple/Theory/Recursion.v)
interprets primitives as rules admissible in any context. The translation
acts on raw expressions. Pure STLC cannot supply this operator at a
base type. Falsity belongs to full IPC and has no corresponding type
in this STLC.

## Further reading

- [Fixed generators and proof identity, #73](https://github.com/Godalin/rocq-cats/issues/73)
- [Theory translations, #74](https://github.com/Godalin/rocq-cats/issues/74)
- [Relative normalization, #75](https://github.com/Godalin/rocq-cats/issues/75)
- [Universal arrows, #34](https://github.com/Godalin/rocq-cats/issues/34)
