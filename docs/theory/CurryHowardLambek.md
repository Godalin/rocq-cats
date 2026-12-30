# Curry–Howard–Lambek for simple types

[Tracking issue #73](https://github.com/Godalin/rocq-cats/issues/73)

For atoms in $B$, truth, conjunction and implication, the library
constructs two isomorphisms and their composite in
[CCCCat](../../theories/Cat/CCC/Category.v).

```coq
CurryHowardIso B
  : ProofCat_CCC B ≅[CCCCat] TyCat_CCC B
HowardLambekIso B
  : TyCat_CCC B ≅[CCCCat] CtxCat_CCC B
CurryHowardLambekIso B
  : ProofCat_CCC B ≅[CCCCat] CtxCat_CCC B
```

The arrows preserve terminal objects, products and exponentials up to
the specified comparisons. Inverse laws in this category are natural
isomorphisms. For instance, a context is isomorphic to the singleton
context containing its iterated product. They can have different lengths.

## Five levels of the correspondence

| Ambient category | What the isomorphism records |
| --- | --- |
| `SetCat` | Individual proofs and terms, first as raw trees and then with βη equality |
| `Psh (CtxCat B)` | The same correspondence for open proofs, natural in substitutions |
| `CatCat` | Cut and substitution as composition |
| `CCCCat` | Preservation of the chosen cartesian closed structure |
| `CCCModelCat B` | A common free model with specified comparisons on generators |

## An independent proof calculus

[Logic.IPC.CCC](../../theories/Logic/IPC/CCC/Core.v) defines the
fragment directly. Its formulas, proof equations, CCC and initiality
are independent of STLC. The earlier `ProofCat_CCC` instead uses
full IPC trees certified to stay in the fragment.

Two comparisons start from the independent calculus.

- [Translation](../../theories/CHL/Simple/Translation.v) maps premise
  lists to term contexts. `IPCRawIso` preserves hypothesis positions
  and unreduced trees. `IPCProofTermIso` uses the same maps with proof
  equations and term βη equality.
- [Independent](../../theories/CHL/Simple/Independent.v) compares the
  initial models via `IPCTypeModelIso` and `IPCContextModelIso`.
  Going through the certified proof model gives equal model maps
  in both directions. Forgetting structure gives `IPCContextCCCIso`
  and `IPCContextCatIso`. Pulling the representable proof presheaf
  back to term contexts gives `IPCProofPshIso`.

The model comparison uses uniqueness of initial arrows. Identifying
its action on proofs with the direct syntax translation requires a
separate comparison.

## The free model

In [CCC.Model](../../theories/Cat/CCC/Model.v), an object $X$ consists of
a CCC and a family $I_X$ interpreting the generators $B$. A map from
$X$ to $Y$ consists of a CCC functor $F$ and isomorphisms
$\beta_b : I_Y(b) \cong F(I_X(b))$. Equality with a second map
$(G,\gamma)$ requires a natural isomorphism $\alpha : F \cong G$
that respects those choices at every generator.

$$
\alpha_{I_X(b)} \circ \beta_b \approx \gamma_b.
$$

[Initial.v](../../theories/CHL/Simple/Initial.v) brings together three
initiality statements at common universe bounds.

```coq
TyModel_initial B    : @is_initial (CCCModelCat B) (TyModel B)
ProofModel_initial B : @is_initial (CCCModelCat B) (ProofModel B)
CtxModel_initial B   : @is_initial (CCCModelCat B) (CtxModel B)
```

1. The [free CCC comparison](../../theories/STLC/Free.v) extends
   prescribed generator isomorphisms. For the type model this gives
   uniqueness of the recursive interpretation into every model.
2. [Universal.v](../../theories/CHL/Simple/Universal.v) constructs
   `ProofModelMap` by evaluating IPC rules. To prove uniqueness,
   `compare_proof` compares two environments by induction on the
   certified derivation. At implication introduction it extends both
   environments and changes the source by the product comparison.
   This proves `ProofModel_initial` without using `TyModel_initial` or
   transporting along `CurryHowardIso`. The functor laws still reuse
   the comparison with term evaluation, substitution and soundness.
3. Initiality now gives `CurryHowardInitialIso`. Its forward and
   inverse arrows agree with the explicit `CurryHowardModelIso`
   by uniqueness in the model category, including the triangles on
   generators. For contexts, transport initiality from the type model
   along `HowardLambekModelIso`. Packing a singleton context introduces
   a terminal factor, accounted for by the packing isomorphism.

The lemmas `CHLInitialIso_forward` and `CHLInitialIso_inverse`
compare the resulting proof/context maps with `CHLModelIso`.
Forgetting generators with `CCCModelForgetF` recovers the composite
in `CCCCat`. Forgetting the chosen operations with `CCCForgetF` gives
the two arrows of [CHLCategoryIso](../../theories/CHL/Simple/Coherence.v)
in `CatCat`.

The universal map also has a computational interpretation.
`ProofModelMap_eval` identifies its action on a proof with direct
evaluation of that proof in the target model, assigning the identity
to its single assumption.

## What the arrows compute

| Category | Objects | Arrows | Composition |
| --- | --- | --- | --- |
| [ProofCat](../../theories/CHL/Simple/ProofCategory.v) | Formulas coded by simple types | Certified IPC derivations from one premise, modulo proof equations | IPC cut |
| [TyCat](../../theories/STLC/TypeCategory.v) | Simple types | Substitutions between singleton contexts, modulo pointwise βη | Substitution |
| [CtxCat](../../theories/STLC/Category.v) | Finite typed contexts | Simultaneous substitutions, modulo pointwise βη | Substitution |

Take a proof of $A \land A \vdash A$. Its translation assigns the
decoded term to the only variable of the target context. Projecting on
the left gives the first projection of the source variable. Projecting
on the right gives the second. For atomic $A$ the two arrows remain
distinct, as the [regression](../../tests/CHL/Simple.v) shows by
normalization. The inverse reads the assigned term and translates it
back into an IPC derivation.

[ProofCategory.v](../../theories/CHL/Simple/ProofCategory.v) proves
the functor laws and inverse laws for proofs and types.
[CurryHoward.v](../../theories/CHL/Simple/CurryHoward.v) constructs
terminal, product and exponential witnesses directly from the IPC
rules. Currying splits a conjunctive premise and discharges the last
assumption. Merging the premises substitutes the projections. The
two operations cancel by the conjunction equations. The generic
[EquivalenceCCCIso](../../theories/Cat/Equivalence/CCC.v) lifts both
this equivalence and the [type/context equivalence](../../theories/STLC/ContextEquivalence.v).
[Lambek.v](../../theories/CHL/Simple/Lambek.v) composes the results.

When the three CCCs are already fixed by separate local definitions,
checking the composite directly against those endpoints can be slow.
The [strict universe test](../../tests/CHL/Simple.v) checks each
factor against the chosen middle category first.

```coq
Let ch : P ≅[CCCCat] T := CurryHowardIso V.
Let hl : T ≅[CCCCat] C := HowardLambekIso V.

Example staged_comparison
  : P ≅[CCCCat] C
  := iso_trans ch hl.
```

## Proof identity

1. [Core.v](../../theories/CHL/Simple/Core.v) translates types,
   contexts, variable positions and terms to existing IPC syntax.
   [Fragment.v](../../theories/CHL/Simple/Fragment.v) checks every rule
   and intermediate formula. Even the argument formula hidden by
   implication elimination must belong to the fragment.
2. [Raw.v](../../theories/CHL/Simple/Raw.v) gives
   `raw_curry_howard_iso Γ A` in `SetCat`. Raw proofs compare their
   underlying trees. Different certificates of one tree decode to the
   same term. Redexes survive both translations.
3. [Substitution.v](../../theories/CHL/Simple/Substitution.v) proves
   that decoding commutes with simultaneous substitution. Under a
   binder, replacements are weakened and the new assumption maps to
   itself. The underlying tree of `proof_cut` computes to IPC cut.
   The fragment certificates for renaming and substitution are
   rebuilt by induction on the original certificate. This makes
   evaluation after weakening or substitution compute under binders.
4. [Equivalence.v](../../theories/CHL/Simple/Equivalence.v) generates
   `ProofEq` directly from tree identity, symmetry, transitivity,
   congruence, uniqueness at truth and the βη laws. The two translations
   preserve and reflect these equations. The resulting
   `proof_term_iso Γ A` compares the proof and term setoids.

## Arbitrary contexts

For $C = \mathrm{CtxCat}(B)$ the following isomorphisms in
[Presheaf.v](../../theories/CHL/Simple/Presheaf.v) express naturality
in the context. Substitution acts on proofs by replacing assumptions
with the IPC proofs of the assigned terms. It acts on the representable
presheaf by precomposition.

```coq
proof_term_psh_iso A
  : ProofPsh A ≅[Psh C] TmSubstitutionPsh A
term_representation_iso A
  : TmSubstitutionPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
proof_representation_iso A
  : ProofPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
```

The second map reverses the existing [singleton representation](../../theories/STLC/TermPresheaf.v).
For a single premise, `singleton_coherence` proves by reflexivity
that the presheaf and CCC routes compute the same substitution.

[Coherence.v](../../theories/CHL/Simple/Coherence.v) extends this
agreement to every context. For $p : \Gamma \vdash A$, substitute the
projections out of the packed product to get a single-premise proof.
Translate it by the CCC functor, then precompose with packing.
The result is a natural transformation `OpenArrowN A`.
Its equality with the forward map of `proof_representation_iso A`
follows by naturality along unpacking and the packing inverse law.
Both presheaves use the same base, so no change of base is needed.

## Models and scope

[Semantics.v](../../theories/CHL/Simple/Semantics.v) interprets each
proof rule directly in any CCC equipped with an assignment of atoms.
By `proof_interp_decode` this agrees with interpreting the decoded
term. [Term completeness](../../theories/STLC/Equational.v) then gives

```coq
proof_soundness_iff_completeness p q
  : ProofEq p q ↔ ProofModelEq p q
```

The right side quantifies over all assignments in all CCCs at a bound
containing the syntactic model. The two implications are Type-valued.
The tests separate the syntax, equality and law universes. No decision
procedure for equality of atoms is required.

## From proof identity to provability

Take the two projections of $A \land A \vdash A$ again. If we ask
only whether $A$ follows, either projection suffices. The
[reachability order](../../theories/Order/Reachability.v) makes this
change precise. In $R(C)$ a witness of $X \le Y$ is an arrow
$X \to Y$ in $C$. The thin category on this order identifies all
parallel witnesses. Objects agree when arrows exist both ways,
even if those arrows fail the inverse laws in $C$.

For a CCC, the terminal object gives top, products give meets and
currying gives the defining equivalence for implication.

$$
Z \wedge X \le Y \quad\Longleftrightarrow\quad Z \le (X \Rightarrow Y).
$$

With fixed generators $B$, the construction is a reflection.

```coq
ReachModelAdj B : ReachModelF B ⊣ ImpMeetInclusionF B
```

The right adjoint embeds implicative meet-semilattices with an
assignment of $B$ as thin CCC models. The unit keeps each arrow.
A model map into a thin target factors through it by reusing the
action on arrows and the generator comparisons. Two factorizations
agree exactly when their object maps agree pointwise.

The left adjoint preserves initial objects. Each of the three free
CCC models thus gives a free implicative meet-semilattice on $B$.
[Lindenbaum.v](../../theories/CHL/Simple/Lindenbaum.v) also constructs
one directly. Its elements are simple formula codes and its order
allows **all** IPC derivations between those codes. Interpretation
extends any generator assignment uniquely by induction on the codes.

| Reflected model | Isomorphism to `SimpleFormulaModel B` |
| --- | --- |
| Proofs | `ProofLindenbaumIso` |
| Types | `FreeImpMeetIso` |
| Contexts | `CtxLindenbaumIso` |

The explicit `ProofFormulaIso` forgets the fragment certificate.
Its inverse reconstructs a certified proof of the same sequent.
Both directions agree with the initiality comparison in
`ImpMeetModelCat B`. The two coherence lemmas show that translating
proofs to types or types to contexts before reflection gives the
same comparison. The [tests](../../tests/CHL/Provability.v) apply
these lemmas to the actual CHL maps.

## Recovering a term from unrestricted IPC

For a finite context $\Gamma$ and simple conclusion $A$,
[Provability.v](../../theories/CHL/Simple/Provability.v) gives maps
in both directions between each of the following and validity in
all implicative meet-semilattices at a sufficient universe bound.

| Witness | Comparison |
| --- | --- |
| Certified proof | `proof_valid_iff` |
| Typed term | `term_valid_iff` |
| Substitution from $\Gamma$ to the singleton context of $A$ | `arrow_valid_iff` |

Validity means that every valuation sends the meet of the premises
to a lower bound of the conclusion. To read back a term, specialize
to the reachability order of the type category. The resulting bound
is a substitution. The comparison along the unit and the context
packing map recover its component in the original context.

Why does an unrestricted IPC proof suffice? Given a valuation in
$P$, use $P^{\mathrm{op}}$ as a Kripke frame. A world $x$ forces an
atom $b$ when $x \le v(b)$ in $P$. Induction gives

$$
x \Vdash A \quad\Longleftrightarrow\quad x \le \llbracket A\rrbracket_v.
$$

For implication, test the successor $x \wedge \llbracket A\rrbracket_v$.
Conversely every successor forcing $A$ lies below this meet in $P$.
At the world interpreting the context, every premise holds. Kripke
soundness therefore gives the required bound even if the proof used
disjunction or falsity internally.

Thus `fragment_conservative` recovers a simple proof of the same
sequent. The tree may change. The regression reads a disjunction
detour back to the variable and its abstraction to the identity.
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

## Normal forms across the correspondence

[NormalForms.v](../../theories/CHL/Simple/NormalForms.v) transports
the existing normalization algorithm across the CHL comparisons.
Ordinary substitution can put an abstraction at the head of an
application. On a normal tree $n$ the action of a substitution
$\sigma$ therefore computes

$$
n[\sigma]_{\mathrm{nf}} =
\mathrm{nf}(\mathrm{embed}(n)[\sigma]).
$$

Soundness of normalization and invariance under βη equality give
the presheaf laws as structural equalities of trees. Restriction to
renamings recovers the original normal-form presheaf by identity
maps. Over all substitutions the three comparisons in `Psh (CtxCat B)`
are `proof_normal_iso`, `term_normal_iso` and `arrow_normal_iso`.
The lemma `open_arrow_normal` shows that translating an open proof
through the CCCs and then normalizing yields exactly the same tree
as decoding and normalizing it directly.

With decidable atom equality, `proof_eq_decision` decides the proof
equations and `sub_tm_eq_decision` decides arrow equality in both
syntactic categories of types and contexts. The
[tests](../../tests/CHL/NormalForms.v) distinguish repeated inputs
and compute across a newly created redex. These decisions concern
the free syntax. They make no claim about arbitrary additional axioms.

## Presentations and weak translations

[Theory translations (#74)](https://github.com/Godalin/rocq-cats/issues/74)
vary the labels, operations and equations. The input of an operation
can be a product or the terminal type. A typed expression has a single
input and explicit substitution. Its [equations](../../theories/CHL/Theory/Syntax.v)
are generated by the specified axioms, category laws and universal
properties. [Interpretation](../../theories/CHL/Theory/Interpretation.v)
sends primitive symbols to arrows in any CCC satisfying the axioms.
The resulting functor preserves the chosen structure.

[Deduction](../../theories/CHL/Theory/Deduction.v) has its own proof
trees, including cut and elimination rules. Proof equality is defined
by expanding elimination into combinators and taking the congruence
generated by the translated proof axioms. Both translations preserve
the given generators. Transporting an equational presentation to
deductions and back preserves and reflects its consequences.

A weak translation is a CCC functor between the syntactic categories.
It acts on every code and every arrow. It preserves substitution and
equations, and the canonical comparisons for the three connectives
are invertible. Equality of translations is natural isomorphism.
These choices give [two isomorphisms and their composite](../../theories/CHL/Theory/Correspondence.v).

```coq
TheoryCurryHowardIso : DeductiveSystemCat ≅[CatCat] LambdaTheoryCat
TheoryLanguageIso    : LambdaTheoryCat ≅[CatCat] CCCCat
TheoryCHLIso         : DeductiveSystemCat ≅[CatCat] CCCCat
```

The [internal language](../../theories/CHL/Theory/Language.v) names
every object and arrow and includes every true equation. Evaluation
reflects equality by construction. Quotation after evaluation replaces
a composite code by the name of its interpretation. The comparison
with the original code names the identity in the model. This explains
why strict translations on chosen syntax would need a different argument.
The [regression](../../tests/CHL/Theory.v) uses distinct bounds for
objects, arrows, arrow equality and laws, and an idempotent operation.

### Recovering the fixed generators

[Comparison](../../theories/CHL/Theory/Comparison.v) constructs a
natural isomorphism from a recursive interpretation to a weak
translation, given isomorphisms on labels commuting with each
primitive. In the [bare presentation](../../theories/CHL/Theory/Free.v)
there are no primitive arrows or axioms, so the condition is vacuous.
The resulting initial objects in `CCCModelCat B` are `ExprModel B` and
`DeductionModel B`. The comparison `curry_howard_square` identifies
the translation on presented proofs with the original proof-to-term
translation after changing presentations. The theorem `chl_triangle`
extends this equality through context packing. Both equalities
include the comparison triangles on generators.

### Free objects for discrete generators

[GenDiagramF](../../theories/Cat/CCC/Free.v) maps a chosen
interpretation of $B$ to the corresponding structured arrow from
`DiscreteCat B` to `CCCForgetF`. Each model map supplies exactly
the components of the comparison on this discrete source.
`GenDiagramF_initial` sends an initial model to an initial
structured arrow. The [test](../../tests/CHL/Theory.v) identifies
the image of the explicit CHL map with the arrow supplied by
initiality in that comma category.

This gives the universal arrows of [#34](https://github.com/Godalin/rocq-cats/issues/34)
on discrete inputs. Constructing a global left adjoint to
`CCCForgetF` would require them for every category.

## Categorical normalization

[Relative normalization (#75)](https://github.com/Godalin/rocq-cats/issues/75)
uses three categories with the same contexts.

| Category | Arrows | Equality |
| --- | --- | --- |
| `RenamingCat` | variable assignments | pointwise variable equality |
| `RawCtxCat` | simultaneous substitutions | pointwise tree equality |
| `CtxCat` | simultaneous substitutions | pointwise βη derivations |

[Raw](../../theories/CHL/Relative/Raw.v) factors the variable assignment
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
its singleton components. See [Tuples](../../theories/CHL/Relative/Tuples.v)
and [Comparison](../../theories/CHL/Relative/Comparison.v).
This characterization requires neither inverse laws nor substitution
naturality for the two comparisons. It does not formalize the full
PER-based notion of a Cartesian-pre-closed functor.

### Computation and proofs

[Yoneda](../../theories/CHL/Relative/Yoneda.v) instantiates the raw
family with terms on **all raw substitution worlds**. A context is
represented by its raw substitutions. In
[Algorithm](../../theories/CHL/Relative/Algorithm.v) the computation is

$$
N(\sigma) = q_\Delta(\llbracket\sigma\rrbracket
               (u_\Gamma(\mathrm{id}_\Gamma))).
$$

- `relative_nf_sub_unique` shows that substituting any pair of
  natural transformations satisfying the mixed laws leaves every
  output tree unchanged.
- `relative_nf_sub_complete` gives pointwise tree equality for
  βη-equal substitutions by respectfulness in the presheaf CCC.
- [Gluing](../../theories/CHL/Relative/Gluing.v) relates the quotient
  term to the raw semantic value at each renaming world. At atoms
  it retains a neutral head. At arrow types it tests every related
  argument after every renaming. This is a logical relation with
  computational witnesses.
- [Correctness](../../theories/CHL/Relative/Correctness.v) proves the
  fundamental lemma and gives a long normal tree, its exact raw
  embedding and a βη derivation from the input. The presheaf
  computation uses a common internal size bound. Conversion witnesses
  may inhabit a larger universe.
- [Agreement](../../theories/CHL/Relative/Agreement.v) compares with
  the earlier normalizer. The two realizability relations have the
  same readback on values realizing one term (`quote_reify`).
  This covers arbitrary environments realizing the same substitution
  (`quote_eval`) and reflection of neutrals (`quote_reflect_ne`).
  In reflected identity environments this gives
  `relative_nf t = embed_nf (nf t)`. The same equality holds
  componentwise for substitutions and through the open proof
  comparison. This is equality of the chosen representatives, with
  no assertion about every path of directed reductions.

[Readback](../../theories/CHL/Relative/Readback.v) evaluates certified
IPC rules directly at the reflected identity environment and quotes
the result. The computation builds no intermediate STLC term.
`proof_readback_agrees` identifies its output with the embedded long
normal form of the decoded term. `proof_readback_arrow` identifies it
with readback of the corresponding open arrow. By `proof_readback_iff`,
the resulting trees coincide exactly for proofs related by `ProofEq`.
[Examples](../../tests/CHL/Relative.v) compute by conversion, including
substitution under implication introduction and repeated assumptions.

### Free interpretation on quotient worlds

[CartesianClosed](../../theories/Cat/Presheaf/CartesianClosed.v)
proves that Yoneda preserves the chosen CCC structure when
representables fit the common presheaf value bound. The inverse
exponential comparison probes a family at the projections of a
product and curries the result. The general readback lemma only
needs a natural isomorphism to Yoneda.

[Sound](../../theories/CHL/Relative/Sound.v) applies the ordinary
free-CCC theorem to the Yoneda embedding of the quotient syntax
after singleton inclusion. Context packing and the counit of
`HowardLambekIso` extend this comparison to every context.
This branch uses a common size for syntax and conversion.
Readback gives the input up to βη. It need not select a long tree.
Before quotation, `free_relative_glued` relates each readback
component to the semantic value on raw worlds. Quoting this pair
gives `free_relative_agreement` in substitution equality. Neither
branch needs correctness of the earlier Kripke normalizer.

### Deciding equations in other free presentations

[Decision](../../theories/CHL/Theory/Decision.v) uses a specified
initiality witness for any model on $B$. Its comparison with the
context model reflects hom equality. The theorem `initial_map_nf`
identifies that equality with pointwise tree equality after relative
normalization. Given decidable equality on $B$, `initial_map_decision`
decides it by the existing substitution procedure. In particular,
this works for the bare deductive and equational presentations.
[Computation tests](../../tests/CHL/Theory.v) distinguish the two
projections at a repeated type and accept the product β equation.
Arbitrary axioms provide no such initiality witness in the category
of all models on $B$.

## General recursion and the limits of provability

[Recursion](../../theories/CHL/Theory/Recursion.v) adds a primitive
$\mathsf{fix}_A : (A \Rightarrow A) \to A$ at each type and the
equation $\mathsf{fix}_A(f) = f(\mathsf{fix}_A(f))$. Consider the
closed expression $\Omega_A = \mathsf{fix}_A(\mathrm{id}_A)$.

- **Proofs.** Reading the operator type as an IPC axiom already
  derives every formula by implication elimination. The unfolding
  equation plays no role. The full IPC extension derives falsity.
  The simple fragment has no falsity constructor, but every atomic
  type becomes inhabited. `expr_deriv` reads the raw program as an
  extended IPC derivation. `fix_omega_deriv` computes its exact tree,
  including a conjunction introduction followed by projection.
- **Truth values.** In a Heyting algebra the value of the schema
  at $a$ is $a$. Validity at falsity forces top and bottom to coincide.
  Every Kripke world and every point of a space with a basis refutes
  the falsity instance. A one-world model suffices to refute its
  provability in unextended IPC.
- **Arrows.** In any CCC with such operators, every object has a
  point. Thus all objects coincide in the reachability order.
  Parallel arrows can still differ. [ScottFix](../../theories/DomainTheory/FixedPoint.v)
  chooses least fixed points continuously. Assigning pointed domains
  to atoms gives a model in `DCPOCCC` satisfying the unfolding law.
  Here $\Omega_A$ denotes the least element. The
  [natural number domain test](../../tests/CHL/Recursion.v)
  separates the two projections even in the extended equational theory.
