# Library guide

Start with sets and respectful maps, then categories, functors and natural
transformations. The library has three independent directions beyond that
foundation: cartesian closed categories and typed syntax, toposes and ETCS,
and dependent type theory.

| To study | Start here | Continue with |
| --- | --- | --- |
| Equality and universal properties | [Sets](FoundationalSets.md) and [categories](../../theories/Cat/Core.v) | [Limits](Limits.md) and [concrete models](SetModels.md) |
| Shared algebraic structure | [Magma](../../theories/Algebra/Magma/Core.v) | [Groups](../../theories/Algebra/Group/Core.v) and [symmetric monoidal categories](../../theories/Cat/Monoidal/Symmetric.v) |
| Computational effects | [Choosing a structure](ComputationalEffects.md) | [Recovery](ComputationalEffects.md#what-recovery-preserves) and [interchange](#commutativity-and-interchange) |
| Syntax and interpretation | [Cartesian closed structure](CCCStructure.md) | [The free CCC and STLC](CCCAndSTLC.md) |
| Categorical logic | [Elementary toposes](../../theories/Topos/Core.v) | [ETCS](../../theories/Topos/ETCS.v) |
| Substitution and comprehension | [Families and slices](FamiliesAndSlices.md) | [CwFs](CwFDesign.md) and [representation](CwFRecovery.md) |

## Finding models

Look under [Data](../../theories/Data) for structures on a particular
carrier. For example, [natural numbers](../../theories/Data/Nat/Core.v)
support a [semiring](../../theories/Data/Nat/Semiring.v) and a
[lattice](../../theories/Data/Nat/Lattice.v) independently. Their
[natural-numbers object](../../theories/Set/Category/Nat.v) lives with
the category of setoids.

Categories of structures live with their subject, including
[rings](../../theories/Algebra/Ring/Category.v),
[preorders](../../theories/Order/Category.v) and
[relation families](../../theories/Set/Relation/Category/Core.v).
Import `SetCat` with `From Cats.Set.Category Require Import Core.`
Its [computational models](../../theories/Set/Computational),
[families](../../theories/Set/Fam), [simplicial sets](../../theories/Set/Simplicial)
and [vertex constructions](../../theories/Set/Vertex) have separate modules.

## Selected constructions

### Topology

[Open sets](../../theories/Topology/Core.v) respect the specified equality
of points. Membership witnesses and openness witnesses have independent
universes. [Continuous maps](../../theories/Topology/Continuous.v) preserve
opens by inverse image. In [TopCat](../../theories/Topology/Category.v)
they compare pointwise.

The [discrete and indiscrete functors](../../theories/Topology/Adjunction.v)
give `DiscreteF ⊣ TopForgetF ⊣ IndiscreteF`. The right adjoint uses unions
indexed by points. The [Alexandrov adjunction](../../theories/Topology/Specialization.v)
relates preorders to spaces by `AlexF ⊣ SpecF`. Principal upper sets recover
the original order when comparison witnesses fit in the membership universe.
[Neighborhood filters](../../theories/Topology/Neighborhood.v) give the
same specialization order by inclusion. In an Alexandrov space the
principal upper set is the smallest neighborhood under the same size bound.

The [frame of opens](../../theories/Topology/Open.v) has finite
intersections and small unions. Inverse image preserves both, giving
[`OpenF : Fct TopCat LocaleCat`](../../theories/Topology/Locale.v),
where `LocaleCat` is the opposite of [`FrameCat`](../../theories/Order/Frame.v).
For a T0 target, inverse images determine a map up to pointwise equality.
For an Alexandrov space, `alex_open_iso` identifies its frame of opens
with the frame of upper sets, preserving membership witnesses.

[Initial and final topologies](../../theories/Topology/Lift.v) test
continuity by composing with the specified family of maps. The singleton
cases give subspaces and quotients. Applying the tests to cone and
cocone legs [lifts limits and colimits](../../theories/Topology/Limit.v)
from setoids. Products, coproducts, equalizers and coequalizers reuse
the corresponding diagram shapes. Enable the chosen instances locally.

With a [small basis](../../theories/Topology/Basis.v) and points small
enough to index unions, interior is right adjoint to the open inclusion.
Taking the interior of pointwise implication gives the Heyting operation.
Positive closure tests intersection with every neighborhood.
The [Sierpiński space](../../theories/Topology/Point.v) uses small types
as truth values. Pulling back its generic open classifies opens without
deciding membership. Sobriety means each frame point is evaluation at a
unique point up to the specified equality.

### From Rings to Spaces

The [prime ideals](../../theories/Algebra/Ring/Prime.v) of a commutative
ring form a poset under inclusion. Contraction along a ring map preserves
inclusion. The [Zariski spectrum](../../theories/Topology/Spectrum.v)
turns contraction into a continuous map in the opposite direction,
giving `SpectrumF` from the opposite of `CommRingCat` to `TopCat`.

The basic open $D(a)$ consists of the primes avoiding $a$.
`DistinguishedMap` is a monoid homomorphism from multiplication
to the [meet monoid](../../theories/Order/Semilattice.v) of opens.
Thus $D(ab) = D(a) \cap D(b)$ and $a \mid b$ implies $D(b) \subseteq D(a)$.
The specialization comparison $P \leq Q$ means that every basic open
containing $P$ contains $Q$. It follows from $Q \subseteq P$. The
converse recovers membership in $P$ up to double negation, and gives
inclusion when membership in $P$ is stable.

The [quotient map](../../theories/Algebra/Ring/Quotient.v) identifies
$\operatorname{Spec}(R/I)$ with the primes containing $I$, ordered by
inclusion. The same maps give a [homeomorphism](../../theories/Topology/Vanishing.v)
onto the subspace $V(I)$. Neither comparison requires decidable membership.

Intersecting a family of primes gives its vanishing ideal. This operation
and $V$ form an antitone Galois connection. Their composites give
`PrimeClos` and `VanishingClos`, whose fixed points are order anti-isomorphic.
Positive topological closure requires a witness in every basic neighborhood.
Stable prime membership gives inclusion in `VanishingClos`. The converse
uses a way to exhibit a point avoiding any element outside the vanishing
ideal.

The [radical](../../theories/Algebra/Ring/Radical.v) is another closure
on ideals. A witness for $x \in \sqrt I$ gives an exponent $n$ with
$x^n \in I$. It follows that $\sqrt I$ lies in every prime containing
$I$. Hence $V(\sqrt I) = V(I)$ and the spectra of the two quotients
are homeomorphic. The proof does not identify the radical with the
intersection of all such primes.

For [localization](../../theories/Algebra/Ring/Localization.v), a monoid
map supplies the denominators. The universal property extends ring maps
equipped with inverses for their images. On
[spectra](../../theories/Topology/Localization.v), contraction identifies
the localized spectrum with the subspace of primes avoiding every
denominator. Taking powers of $f$ gives $D(f)$. Taking the quotient
first gives

$$
\operatorname{Spec}((R/I)_{\bar f}) \cong V(I) \cap D(f).
$$

The localized quotient is the zero ring exactly when $f \in \sqrt I$.
In that case the intersection has no points.

In the [integer spectrum](../../theories/Data/Integer/Spectrum.v),
the zero ideal is a generic point. Every open containing $(2)$ contains
$(0)$, while $D(2)$ contains $(0)$ and excludes $(2)$. The locus $V((2))$
consists of $(2)$ alone, so the spectrum of $\mathbb Z/2\mathbb Z$ has
exactly one point. Since $\sqrt{(4)}=(2)$, the spectrum modulo four
is homeomorphic to the spectrum modulo two. Inverting two in the ring
modulo four collapses it to the zero ring. Inverting three retains a point.

### Logic at a glance

Start with a finite list of premises and a conclusion. Each procedure
below takes a decision for equality of atom labels and returns either
a natural deduction tree or a countermodel for that sequent.

| Calculus | Proof or countermodel | Countermodel |
| --- | --- | --- |
| IPC | [`proof_or_countermodel`](../../theories/Logic/IPC/Countermodel.v) | A finite poset, a persistent valuation and a world |
| CPC | [`classical_proof_or_countermodel`](../../theories/Logic/CPC/Decision.v) | A Boolean valuation |
| K, T, K4, S4 | [`modal_proof_or_countermodel`](../../theories/Logic/Modal/Completeness.v) | A finite frame satisfying the chosen schemes, a valuation and a world |

Three translations connect the calculi. [Glivenko's theorem](../../theories/Logic/CPC/Core.v)
relates CPC to IPC by double negation. The [box-free embedding](../../theories/Logic/CPC/Modal.v)
places CPC in K. The [Gödel translation](../../theories/Logic/Modal/Godel.v)
places IPC in S4 by boxing atoms and implications.

### Structural rules

A [single-conclusion judgment](../../theories/Logic/Core.v) assigns
a type of evidence to each finite context and conclusion.
[Structural rules](../../theories/Logic/Structural.v) work with that
judgment independently of the connectives or the shape of a proof.

- `HasHypothesis` selects a premise by position.
- `HasRenaming` maps premise positions. This gives weakening, exchange
  and contraction. The modal calculus uses these rules without
  requiring simultaneous substitution.
- `HasSubstitution` replaces each premise by a proof. It gives `cut`
  for a single premise. With the hypothesis rule, `cut_head` retains
  a shared context and `cut_append` combines two contexts.

IPC, its cartesian closed fragment and semantic consequence provide
all three operations. Each syntax defines the action on its own trees.

### Satisfaction and consequence

Fix a language of formulas. A [semantics](../../theories/Logic/Consequence.v)
equips a setoid of models with a satisfaction relation. A sequent holds
when every model of the finite list of premises satisfies the conclusion.
Two sound and complete semantics for the same calculus yield the same
consequence relation up to mutual inclusion.

[Model translations](../../theories/Logic/Translation.v) preserve and
reflect satisfaction. They carry countermodels forward and valid sequents
backward. [ConsequenceF](../../theories/Logic/Category.v) expresses this
reversal as a functor from the opposite category of semantics to the
poset of consequence relations.

### Kripke frames

A [Kripke frame](../../theories/Logic/Kripke/Core.v) equips a setoid
of worlds with an accessibility relation. A model adds a predicate
for each atom. Neither reflexivity nor persistence is assumed.
For a preorder, `UpperModel` supplies a persistent valuation from
upper sets.

The [modal operators](../../theories/Logic/Kripke/Modality.v) quantify
over successors. The diamond of the converse relation is left adjoint
to the box of the original relation. The laws $\Box P \le P$ and
$\Box P \le \Box\Box P$ characterize reflexivity and transitivity.
Inverse images along [bounded morphisms](../../theories/Logic/Kripke/Morphism.v)
commute with both operators. [KripkeFrameCat](../../theories/Logic/Kripke/Category.v)
uses these morphisms and compares maps pointwise.

On a [finite frame](../../theories/Logic/Kripke/Finite.v), a finite
cover and decisions for accessibility and predicate membership suffice
to test both modalities. A failed box returns a counterexample successor.

### Intuitionistic propositional logic

[Formulas and natural deduction](../../theories/Logic/IPC/Core.v) use
finite lists of hypotheses. A derivation records which occurrence of
an assumption it uses. [Substitution](../../theories/Logic/IPC/Deduction.v)
replaces these occurrences by derivations and gives the cut rule.
The family `L` in `Γ ⊢ₚ[L] A` specifies extra axioms of the object
language. IPC uses the empty family, written `Γ ⊢ᵢ A`.

The [substitution laws](../../theories/Logic/IPC/Substitution.v) hold
on these trees for any family of extra axioms. The
[cartesian closed fragment](../../theories/Logic/IPC/CCC/Core.v)
has its own grammar for truth, conjunction and implication. Its seven
deduction rules admit only formulas of this grammar, including at
intermediate steps. [Substitution](../../theories/Logic/IPC/CCC/Substitution.v)
acts directly on these trees. The
[proof equations](../../theories/Logic/IPC/CCC/Equation.v) make
cut into composition in [`ProofCCC`](../../theories/Logic/IPC/CCC/Category.v).
[Evaluation](../../theories/Logic/IPC/CCC/Interpretation.v) follows
the deduction rules in any cartesian closed category. With the atoms
fixed, [`ProofModel_initial`](../../theories/Logic/IPC/CCC/Universal.v)
proves the universal property directly. For single-premise proofs,
`proof_complete` reflects equality in all such models back to proof
equality. This development is independent of the term calculus.

[Conservativity](../../theories/Logic/IPC/CCC/Conservativity.v) connects
the two languages. For premises and a conclusion in the fragment,
`ipc_conservative` recovers a fragment proof even if the full derivation
used disjunction or falsity. It uses a Kripke model of contexts.
The recovered proof can differ from the original tree.

The [direct translation](../../theories/CHL/Simple/Core.v)
between fragment proofs and simply typed terms preserves assumption
positions. It [respects substitution and proof equations](../../theories/CHL/Simple/Translation.v).
[The free model comparison](../../theories/CHL/Simple/CurryHoward.v)
identifies the proof, type and context models with their generators
and shows that the syntactic functors agree with the universal maps. [Inclusion](../../theories/Logic/IPC/CCC/Inclusion.v)
identifies the exact image of the fragment in full IPC.
For premises and conclusion in
the fragment, [conservativity](CurryHowardLambek.md#recovering-a-term-from-unrestricted-ipc)
recovers a term even from an unrestricted proof. With decidable atom
equality, `term_or_countermodel` also decides inhabitation.

In the [Heyting interpretation](../../theories/Logic/IPC/Heyting.v),
the conjunction of the premises lies below the conclusion. Implication
introduction uses the right adjoint to meet. For the converse,
the [Lindenbaum algebra](../../theories/Logic/IPC/Completeness.v)
orders formulas by derivability and identifies interderivable formulas.
Evaluating a valid sequent in this algebra gives a derivation.

The [open-set interpretation](../../theories/Logic/IPC/Topology.v)
tests implication throughout a neighborhood. On an Alexandrov space,
the least neighborhood consists of all accessible worlds. This gives
the [Kripke clause](../../theories/Logic/IPC/Kripke.v) for implication
by applying box to pointwise implication.

The [three semantic systems](../../theories/Logic/IPC/Semantics.v)
share one interface. An algebraic model designates a filter of truth
values. Testing all filters recovers the original order judgment by
taking the principal filter generated by the meet of the premises.
A world gives an Alexandrov point, and a point gives the filter of opens
containing it. These translations transfer soundness from Heyting
algebras to spaces and worlds, and completeness from worlds to spaces.

For a given finite preorder and valuation, the
[model checker](../../theories/Logic/IPC/Finite.v) uses the
[finite family search](../../theories/Logic/Finite.v) to prove a
sequent at every world or return a world satisfying the premises and
refuting the conclusion. It needs decisions for comparisons and atomic
truth.

With decidable equality of atoms, [proof search](../../theories/Logic/IPC/Saturation.v)
constructs a natural deduction or a finite countermodel directly from a
sequent. Each recursive call adds a missing formula from the
[subformula closure](../../theories/Logic/IPC/Subformula.v). A missing
implication needs a world containing its antecedent but omitting its
consequent. Combining these witnesses yields a finite family of labels
ordered by inclusion.

The [truth lemma](../../theories/Logic/IPC/Countermodel.v) identifies
membership in a label with forcing for every formula in the closure.
`proof_or_countermodel` returns the labels and a refuting position on
failure. Run `label_check` to check the same sequent independently.
For example, refuting $(p \to q) \lor (q \to p)$ requires two
incomparable successors. The [computation tests](../../tests/Logic.v)
exercise both branches of the search.

For finite contexts and decidable atom equality, derivability agrees
with validity in finite Kripke models, all Kripke models, spaces with
a chosen basis, and Heyting algebras. The algebraic equivalence alone
does not require decidable atom equality.

On the [integer spectrum](../../theories/Data/Integer/Logic.v), let
$p$ denote $D(2)$. At $(2)$ neither $p$ nor $\neg p$ is forced, yet
$\neg\neg p$ is forced everywhere. This refutes both excluded middle
and double-negation elimination in one model.

The [disjunction property](../../theories/Logic/IPC/Disjunction.v)
extracts a proof of one disjunct from a closed proof of $A \lor B$
when atom equality is decidable. If both searches failed, we could
[attach the two countermodels to a new root](../../theories/Logic/Kripke/Root.v).
Each branch inclusion is a bounded morphism, so truth at the old
worlds is unchanged. By persistence neither disjunct can hold at the
new root.

### Classical propositional logic

[CPC](../../theories/Logic/CPC/Core.v) shares formulas and natural
deduction with IPC and adds excluded middle. Write `Γ ⊢ᶜ A` in
the same `ipc_scope`.
For the same finite list of premises, Glivenko's theorem gives

$$
\Gamma \vdash_{\mathrm{CPC}} A
\quad\Longleftrightarrow\quad
\Gamma \vdash_{\mathrm{IPC}} \neg\neg A.
$$

The forward translation recurses on the derivation. The converse
embeds the IPC proof and eliminates double negation in CPC.
Neither direction needs decidable equality of atoms.

The [classical Lindenbaum algebra](../../theories/Logic/CPC/Boolean.v)
is Boolean. It gives completeness for Boolean algebras with a
designated filter. Two constant Boolean valuations also explain
why CPC lacks the disjunction property. It proves $p \lor \neg p$,
although each disjunct has a countervaluation.

With decidable atom equality, the
[truth table](../../theories/Logic/CPC/Decision.v) splits once per
distinct atom along each branch. Each row uses IPC to derive the
formula or its negation from the literals. Classical case analysis
combines branches. `classical_proof_or_countermodel` returns a proof
or a valuation satisfying every premise and falsifying the conclusion.
This gives two-valued completeness. The [tests](../../tests/Classical.v)
recompute the truth values at the returned valuation.

### Classical modal logic and the Gödel translation

The [modal calculus](../../theories/Logic/Modal/Core.v) extends K
by a family of axiom schemes. Write a scheme as a formula over
numbered variables, select it with `Here`, and combine systems
with `modal_union`. For example, `S4` is `modal_union T K4`.
`m_axiom` instantiates all variables simultaneously. The box rule
lifts a derivation only when every premise has a boxed proof.
For example, $p$ alone does not entail $\Box p$, even in S4.

The [box-free embedding](../../theories/Logic/CPC/Modal.v) preserves
CPC derivations in every extension of K. In K it also reflects
derivability. Erasing boxes turns the lift rule into substitution.
Both translations operate directly on proof trees.

The [frame components](../../theories/Logic/Modal/Frame.v) share
one accessibility relation. Minks combines the two parents of
`S4Frame` and of `S5Frame`. Instance search combines their validity
proofs. The reverse implications are explicit correspondence theorems.

| System | Additional scheme | Frame condition |
| --- | --- | --- |
| K | None | Arbitrary accessibility |
| T | $\Box A \to A$ | Reflexivity |
| K4 | $\Box A \to \Box\Box A$ | Transitivity |
| S4 | T and 4 | Reflexivity and transitivity |
| KD | $\Box A \to \Diamond A$ | Seriality |
| KB | $A \to \Box\Diamond A$ | Symmetry |
| K5 | $\Diamond A \to \Box\Diamond A$ | Euclidean relation |
| S5 | T and 5 | Reflexivity and the Euclidean law |

Here $\Diamond A$ abbreviates $\neg\Box\neg A$. Recovering seriality
from D uses a decision for the existence of a successor at each world.
The converses for B, 5 and S5 use decidable accessibility.

The [semantics](../../theories/Logic/Modal/Semantics.v) separates
frame correspondence from classical case analysis. The latter is
a rule of the object logic. Soundness uses a decision for formula
truth at each world. A finite cover and decisions for accessibility
and atomic truth suffice to compute it.

The [tableau](../../theories/Logic/Modal/Tableau.v) requires
`HasBoxTableau`, which decides membership of T and 4 and proves
that they exhaust the extra schemes. K, T and K4 supply the evidence
directly. Unions inherit it, including S4. The other systems above
have soundness and frame correspondence only.
With decidable atom equality, the algorithm
branches once per distinct subformula. Each deletion produces a
derivation of absurdity from that row. In a stable tableau every
missing box has a successor refuting its body. The
[decision procedure](../../theories/Logic/Modal/Completeness.v)
returns either a derivation or a finite pointed countermodel.
The [regressions](../../tests/Modal.v) evaluate the returned models
independently. Enumeration can require exponentially many rows.

The [Gödel translation](../../theories/Logic/Modal/Godel.v) boxes
atoms and implications and translates the premises pointwise.
For finite contexts and decidable atom equality it gives

$$
\Gamma \vdash_{\mathrm{IPC}} A
\quad\Longleftrightarrow\quad
g(\Gamma) \vdash_{\mathrm{S4}} g(A).
$$

On a [space with a basis](../../theories/Logic/Modal/Topology.v),
interpret box as interior. Given decisions for modal truth at
each point, the translated formula agrees pointwise with the IPC
interpretation that assigns each atom the interior of its valuation.
On Alexandrov spaces, interior tests every accessible world.
This transports finite S4 countermodels to topological ones.

### Domain theory

#### ωCPOs

- [Countable chains](../../theories/DomainTheory/Omega/Core.v) are
  nondecreasing sequences indexed by natural numbers. `OmegaCPO`
  chooses their joins.
  `OmegaCPPO` adds bottom. `OmegaMap` preserves chain joins and need
  not preserve bottom.
- [Function spaces](../../theories/DomainTheory/Omega/Function.v)
  take joins pointwise. Joint evaluation uses the diagonal chain.
  This gives the [cartesian closed category](../../theories/DomainTheory/Omega/CCC.v)
  `OmegaCPOCCC` of ωCPOs and continuous maps.
- [Kleene iteration](../../theories/DomainTheory/Omega/FixedPoint.v)
  takes the join of the iterates of bottom. `OmegaFix` is itself
  ω-continuous. A [strict map](../../theories/DomainTheory/Omega/Strict.v)
  that commutes with two endomaps carries one least fixed point to the
  other (`omega_kleene_fusion`). `StrictOmegaSetF` forgets the structure
  of pointed ωCPOs and strict continuous maps down to setoids.

#### DCPOs

- [Directed completeness](../../theories/DomainTheory/DCPO/Core.v) uses inhabited
  families with a common upper stage for any two members. The index
  universe is independent of the dcpo carrier. `DCPOForgetF` forgets
  Scott continuity down to monotonicity in `PosetCat`.
  `DCPOToOmegaCPOF` retains the original joins on increasing chains
  and the underlying functions of Scott maps.
- [Function domains](../../theories/DomainTheory/DCPO/Function.v) carry
  pointwise directed joins. Jointly continuous evaluation and currying
  give the [cartesian closed category](../../theories/DomainTheory/DCPO/CCC.v)
  `DCPOCCC`. The universe of directed indices is strictly below the
  common bound on points and comparisons.
- [Ideal completion](../../theories/DomainTheory/DCPO/Ideal.v) orders inhabited
  directed lower sets by inclusion. Directed joins are unions. When points
  and comparisons fit the membership universe, the compact elements are
  exactly the principal ideals. Every monotone map into a dcpo with
  joins of that size has a unique Scott continuous extension.
- [Scott opens](../../theories/DomainTheory/DCPO/Scott.v) are upper sets
  inaccessible by directed joins. `ScottF` sends Scott maps to continuous
  maps. For algebraic targets with small comparisons, continuity also
  recovers monotonicity and preservation of directed joins.
- [Sobriety of the completion](../../theories/DomainTheory/DCPO/Sobriety.v)
  follows by recovering an ideal from the basic membership tests selected
  by a frame point. Pullback along the principal ideal map identifies the
  Scott opens of the completion with the Alexandrov opens of the preorder.
- [Scott continuity of the fixed point operator](../../theories/DomainTheory/DCPO/FixedPoint.v)
  strengthens the ωCPO result to preservation of directed joins.
  In the [natural number example](../../theories/Data/Nat/Domain.v),
  the least fixed point of extended successor is infinity. Every Scott
  open containing infinity contains a finite stage.
- [Typed recursion](../../theories/DomainTheory/Recursion.v) interprets
  fixed points in the Scott model. Each atomic type needs a pointed
  dcpo. Products and function spaces inherit bottom.

#### Recursive domains and untyped terms

- [Embedding–projection pairs](../../theories/DomainTheory/Recursive/Embedding.v)
  act on self-map domains by projecting the input and embedding the output.
  [Compatible sequences](../../theories/DomainTheory/Recursive/Tower.v) form a
  [bilimit](../../theories/DomainTheory/Recursive/Bilimit.v), a limit of projections
  and a colimit of embeddings.
- [Scott's recursive domain](../../theories/DomainTheory/Recursive/Infinity.v)
  starts with a pointed dcpo and iterates the self-map construction.
  Dropping the first stage gives the tower of self-map domains.
  Uniqueness of its bilimit gives the isomorphism `DInfinity_iso`.
  To apply a function at stage $n$, read it at stage $n+1$ and its
  argument at stage $n$, then take the join of the embedded results.
- [Untyped lambda terms](../../theories/DomainTheory/Recursive/Lambda.v)
  interpret application by evaluation and abstraction by currying.
  The interpretation respects substitution and the beta and eta laws.
  The [natural number model](../../theories/Data/Nat/ScottModel.v)
  distinguishes the two Church booleans.

### Category Theory

- [Categories](../../theories/Cat/Core.v) carry setoids of morphisms. Composition respects their specified equality.

- Optional [endomorphism iteration](../../theories/Cat/Iteration.v) uses the
  original identity and left composition transparently. A given arrow
  intertwining two endomorphisms also intertwines all their iterates, even
  between different objects, using only specified Hom equality. No inverse,
  chosen structure or order between Hom universes is required.

- [CCC](../../theories/Cat/CCC/Core.v), [Topos](../../theories/Topos/Core.v) and
  [ETCS](../../theories/Topos/ETCS.v) extend the theory with chosen universal constructions.

- [Universes of structured categories](StructureUniverses.md):
  cartesian categories form a cartesian category, and groupoids with
  equivalences form a groupoid, with self-membership across universe levels.

- In the [category of sets](../../theories/Set/Category/Core.v), objects are setoids and arrows are respectful maps.

- The [Yoneda lemma](../../theories/Cat/Yoneda.v) gives a setoid isomorphism
  natural in the representing object and the setoid-valued functor.
  The [presheaf category](../../theories/Cat/Presheaf/Core.v) carries the
  fully faithful Yoneda embedding. Further constructions include the
  [category of elements](../../theories/Cat/Presheaf/Elements.v),
  [presheaf exponentials](../../theories/Cat/Presheaf/Exponential.v) and
  [descent along representable generators](../../theories/Cat/Presheaf/Descent.v).

- Explicit setoid models cover binary/indexed products and coproducts,
  equalizers/coequalizers, pullbacks/pushouts and finite, finitely generated,
  graph-generated and size-bounded general diagram limits/colimits.
  See [the models and their universe bounds](SetModels.md).

- [CCC structural theory](CCCStructure.md) provides canonical exponential
  isomorphisms and their naturality, limit preservation, cartesian closed functor
  composition, internal hom equations and native hom-setoid correspondences.

- [Preorders and posets](../../theories/Order/Core.v) keep setoid equality
  and order witnesses separate. Open `order_scope` locally for `≤`.
  [PreorderCat](../../theories/Order/Category.v) has preorders as objects
  and monotone maps as arrows. `OrderCat P` gives the thin category of
  one preorder `P`. In a poset, isomorphic objects are equal in the specified
  setoid. This gives a fully faithful functor `PosetCatF` from `PosetCat` to
  `CatCat`. With [specified object equality](../../theories/Cat/ObjectEquality.v),
  this comparison restricts to an [equivalence of categories](../../theories/Order/Presentation.v)
  between posets and [skeletal thin categories](../../theories/Cat/Thin.v).
  In the reverse direction the hom types are the comparisons. Thinness
  makes opposite arrows inverse and skeletality recovers the chosen
  equality of their endpoints.
  The [poset reflection](../../theories/Order/Reflection.v) takes
  mutual comparison as equality and keeps the comparison witnesses.
  Its universal arrows give the left adjoint to `PosetForgetF`.
  For [divisibility](../../theories/Order/Divisibility.v), a comparison
  stores a right factor. In a commutative monoid, multiplication
  descends to the reflection. Every monoid map into a monoid with
  antisymmetric divisibility factors uniquely through the projection.
  [Arithmetic examples](../../theories/Data/Nat/Divisibility.v)
  compute a difference for natural addition and a quotient for positive
  multiplication. An idempotent operation recovers the join comparison.
  In a group every pair compares in both directions.
  An [ordered group](../../theories/Order/Algebra.v) instead carries
  a chosen partial order preserved by translations. For abelian groups,
  the [positive cone](../../theories/Order/PositiveCone.v) of nonnegative
  elements recovers the order by testing whether $-x+y$ belongs to the
  cone. An additive map is monotone exactly when it preserves the cone.
  For [integer addition](../../theories/Data/Integer/Order.v), a
  comparison stores a natural distance. Composing comparisons adds
  those distances without evaluating the inequality proofs.
  For [natural numbers](../../theories/Data/Nat/Lattice.v),
  `MonotoneF succ_monotone` acts on `NatOrderCat` and preserves each
  computational comparison witness unchanged.
  [Lattices](../../theories/Order/Lattice.v) combine two semilattices
  over one poset. The [algebraic presentation](../../theories/Order/Semilattice.v)
  recovers the order from $x \sqcup y = y$. Join semilattices with
  join-preserving maps and meet semilattices with meet-preserving
  maps are each equivalent to commutative idempotent semigroups.
  In [equational lattices](../../theories/Order/EquationalLattice.v),
  absorption makes the two induced orders agree. Maps preserving
  both operations give the equivalence `lattice_equiv` with ordered
  lattices. The round trips retain the operations and the action of
  maps by computation and recover comparisons in both directions.
  [Universal quantification](../../theories/Order/Predicate.v)
  over a Boolean variable is monotone but can fail to preserve joins.
  [Finite bounds](../../theories/Order/Bounds.v) transfer
  meets, joins, greatest and least elements to products, coproducts,
  terminal and initial objects in either direction. The choices are
  explicit. On natural numbers the two binary operations compute to
  minimum and maximum.
  [Small meets and joins](../../theories/Order/Complete.v) recover
  the finite choices from Boolean and empty families. They also give
  limits and colimits of diagrams whose object families fit the index
  universe. The fixed-point construction for a monotone endomap needs
  the index universe to contain both representatives and comparison
  witnesses. The equality universe is independent.
  [Pointwise joins](../../theories/Order/Join.v) and cofinal diagonals
  give the order arguments shared by the two function-space constructions
  in domain theory.
  The dual preorder `P^od` reverses comparisons on the same setoid.
  Use `DualPoset P` to retain antisymmetry.
  [Upper and lower sets](../../theories/Order/Upper.v) form complete
  lattices under entailment. Meets and joins compute to pointwise
  intersections and unions. If points and comparisons fit the membership
  universe, every lower set is the union of the principal lower sets
  of its members. A cover of a principal lower set by a small union
  already contains a single member covering it.
  A [filter](../../theories/Order/Filter.v)
  is an inhabited, downward directed upper set. An order ideal is a
  filter in the dual preorder. In a semilattice the directedness
  condition amounts to closure under binary meets or joins, respectively.
  [Galois connections](../../theories/Order/Galois.v) induce adjunctions
  and closures. [Monads on preorders](../../theories/Order/Closure.v)
  give closures in turn, and their multiplication is invertible.
  For [families of types](../../theories/Order/Predicate.v),
  existential and universal quantification are the two adjoints of
  weakening along a projection.
  [Heyting implication](../../theories/Order/Heyting.v) is right
  adjoint to meet. In the thin category, implication gives the
  exponential and transposition keeps the comparison witness.
  Distributivity follows from this adjunction. Double negation
  elimination adds the Boolean law of excluded middle, as in the
  [two-element algebra](../../theories/Data/Bool/Order.v).

- [Forgetting structure](Monoids.md#forgetting-structure) follows
  homomorphisms from magmas through semigroups, monoids and groups.
  It explains when a map preserving multiplication must preserve the unit.

- [Magmas](../../theories/Algebra/Magma/Bounds.v) and
  [semigroups](../../theories/Algebra/Semigroup/Bounds.v) admit an empty
  initial object and a singleton terminal object. For
  [monoids](../../theories/Algebra/Monoid/Zero.v), preservation of the unit
  makes the singleton initial too. [Groups](../../theories/Algebra/Group/Zero.v)
  inherit both arrows, and [modules](../../theories/Algebra/Linear/Zero.v)
  use the unique scalar action on the singleton. Importing these zero
  object modules supplies both choices through
  [`HasZeroObj`](../../theories/Cat/Zero.v). The map `zero_arrow` factors
  through that object and absorbs composition on either side.

- [Semirings, rngs and rings](../../theories/Algebra/Ring/Core.v) share
  one setoid with distinct additive and multiplicative operations.
  In `ring_scope`, addition and multiplication share the same general laws.
  For example, `rewrite unit_l, unit_r` reduces `(0 + x) ⋅ 1` to `x` in a semiring.
  [Natural numbers](../../theories/Data/Nat/Semiring.v) supply the
  semiring laws directly. In a rng, distributivity and additive
  cancellation imply both zero laws.
  [Ring homomorphisms](../../theories/Algebra/Ring/Morphism.v) are
  multiplicative monoid maps that also preserve sums.
  The [integer ring](../../theories/Data/Integer/Ring.v) is
  [initial in `RingCat`](../../theories/Algebra/Ring/Initial.v).
  The unique arrow `IntegerRing_map R` sends each integer to its
  multiple of one, even when multiplication in `R` is noncommutative.
  Importing `Algebra.Ring.Initial` registers `RingCat_HasInitial`
  so that `init` computes this map.
  The [zero ring](../../theories/Algebra/Ring/Terminal.v) is terminal.
  A unital map from it to a ring forces every target element to equal zero.
  [Subrings](../../theories/Algebra/Ring/Subring.v) and
  [two-sided ideals](../../theories/Algebra/Ring/Ideal.v) share the
  additive subgroup structure. A subring contains the ambient unit
  and is closed under products. An ideal absorbs multiplication by
  arbitrary ambient elements on either side.
  [Division rings and fields](../../theories/Algebra/Ring/Division.v)
  choose a right inverse given a witness that the input differs from
  zero. The other inverse law follows. The nonzero elements form a
  [group isomorphic to the automorphism group](../../theories/Algebra/Ring/Category.v)
  of the sole object of the multiplicative category. In the
  [two-element field](../../theories/Data/Bool/Field.v), addition
  is xor and multiplication is conjunction.

- [Additive categories](../../theories/Cat/Additive.v) combine a
  preadditive structure and finite products on the same category.
  The terminal object is a zero object, and each binary product
  is also a coproduct. In [`ModuleAdditiveCat R`](../../theories/Algebra/Linear/Product.v)
  the resulting copairing sends `(x, y)` to `f x + g y`.

- [Left modules and vector spaces](../../theories/Algebra/Linear/Core.v)
  fix the scalar ring or field. [Linear maps](../../theories/Algebra/Linear/Morphism.v)
  are the arrows of the preadditive category
  [`ModuleCat R`](../../theories/Algebra/Linear/Category.v). For a field
  `K`, the same construction gives `VectorSpaceCat K`.
  The [two equivalences](Monoids.md#rings-and-modules)
  interpret rings as one-object preadditive categories and modules as
  additive functors. The [plane](../../theories/Algebra/Linear/Product.v)
  gives a noncommutative endomorphism ring over any field.

- [Enriched categories](../../theories/Cat/Enriched/Core.v) take their
  hom objects in a monoidal category.
  [`UnderlyingCat`](../../theories/Cat/Enriched/Underlying.v)
  recovers ordinary arrows as maps from the tensor unit. For
  [enrichment over setoids](../../theories/Set/Category/Enriched.v),
  evaluating those maps at `tt` recovers the original arrows.
  [Endomorphisms](../../theories/Cat/Enriched/Monoid.v) form a monoid
  object in the base, and any monoid object gives a one-object enrichment.

- [Three views of a monoid](Monoids.md) compares setoid monoids, cartesian
  monoid objects and strict one-object categories. The comparison explains
  which natural isomorphisms express equality of homomorphisms.
  [Restricting the comparisons to groups](Monoids.md#restricting-the-comparisons-to-groups)
  recovers internal groups and strict one-object groupoids. The same
  homomorphisms automatically preserve inverses.

- [Groupoids](../../theories/Cat/Groupoid/Core.v) extend existing categories by
  invertibility of every arrow. Inverse coherence is derived from uniqueness;
  [functor and equivalence laws](../../theories/Cat/Groupoid/Functor.v) and the
  [thin equality groupoid of a setoid](../../theories/Set/Category/Groupoid.v)
  retain specified equality and independent carrier/witness universes.
  [Setoid groups](../../theories/Algebra/Group/Core.v) give
  [single-object groupoids](../../theories/Algebra/Group/Category.v).
  For a homomorphism `f`, the [image subgroup](../../theories/Algebra/Group/Subgroup.v)
  stores a preimage with each element. The [first isomorphism theorem](../../theories/Algebra/Group/Quotient.v)
  gives `G ⧸ ker[f] ≅[GroupCat] im[f]` in `algebra_scope`.
  Its inverse takes the coset of the stored preimage.
  The [ring theorem](../../theories/Algebra/Ring/Quotient.v) reuses
  these additive maps to give `R ⧸ ker[f] ≅[RingCat] im[f]` in `ring_scope`.
  [Conjugation of endomorphism monoids](../../theories/Algebra/Monoid/Conjugation.v)
  transports arrows along a specified object isomorphism using its stored
  inverse. The inverse, identity, composition and equal-arrow comparisons
  all use [`monoid_fct_iso`](../../theories/Algebra/Monoid/Presentation.v).
  Their components and inverses are units. The coherence laws account for
  the base associativity, functor associator and both functor unitors.
  Changing from $i$ to a parallel isomorphism $j$ gives a comparison with
  component $j \circ i^{-1}$. It composes coherently and agrees with the
  unit comparison when the forward arrows agree.
  [The actual Boolean comparison](../../theories/Data/Bool/CocycleConjugationChange.v)
  exhibits inner transport naturally isomorphic to the identity while its
  comparison is not a unit and its native action is not identity transport.
  Thus natural isomorphism does not assert equality of conjugation actions.
  [The group specialization](../../theories/Algebra/Group/Conjugation.v)
  keeps the same operation and derives preservation of independently chosen
  endpoint inverses from the general groupoid-functor law. The ambient
  category itself need not be a groupoid. Its computational regressions
  include conjugation in the actual noncommutative cocycle automorphism group.
  In the same module, `GpdEndMonoidFamF` assembles these operations
  as a functor to CatCat, with transparent
  natural-isomorphism equality and identity/composition witnesses. Its target
  categories have the original single unit object; it does not rebind
  arbitrary categories to common object universes or package a pseudofunctor.
  [Commutative coefficient shears](../../theories/Algebra/Group/Shear.v)
  use the existing product endomorphism monoid: forward shear requires only
  a commutative monoid, while its explicit reverse uses the selected group
  inverse. Interchange and the original group inverse laws supply all laws.
  The [boolean xor group and its action](../../theories/Data/Bool/Action.v)
  provide a non-thin example whose nonidentity loop swaps boolean elements;
  its regular action reuses the covariant Hom functor.
  [Coherent families are equivalent to equality-groupoid actions](../../theories/Set/Fam/Groupoid.v),
  with reindexing corresponding to precomposition. Composing this comparison
  with Family-Slice gives an
  [equivalence between actions and slices](../../theories/Set/Fam/GroupoidSlice.v)
  under the existing Family-Slice size bound.

- The [simplex category](../../theories/Cat/Shape/Simplex/Core.v) reuses finite
  ordinal categories and the induced-category construction. Natural-isomorphism
  equality of its arrows is equivalent to pointwise equality of positions.
  [Cofaces and codegeneracies](../../theories/Cat/Shape/Simplex/Operators.v) use
  bounded finite indices and satisfy the simplicial identities.
  [Simplicial setoids](../../theories/Set/Simplicial/Core.v) reuse the
  presheaf category; their
  [faces and degeneracies](../../theories/Set/Simplicial/Operators.v)
  inherit these identities by restriction.
  [Standard simplices](../../theories/Set/Simplicial/Standard.v) form a
  fully faithful Yoneda embedding, with maps from the standard n-simplex
  corresponding naturally to n-simplices. Explicit universe lifts keep small
  simplex operators compatible with larger setoid values.
  The [ordinal vertex comparison](../../theories/Set/Simplicial/Vertex/Ordinal.v)
  also realizes `Δ[n]` as the vertex nerve of the finite ordinal with
  specified position equality. The transparent natural isomorphism commutes
  with all simplex operators and identifies the two chosen interval points
  with the existing simplicial endpoints.

  [Sieve filling](../../theories/Cat/Presheaf/Sieve/Filling.v) transports
  actual extension witnesses and unique fibers along specified natural
  retractions and pointwise products. Its
  [simplicial specialization](../../theories/Set/Simplicial/Filling.v)
  gives Kan and coskeletal closure, including natural-isomorphism transport.
  Arbitrary horn choices remain independent; unique boundary filling gives
  pointwise comparisons between different coskeletal choices. The actual
  [Boolean cocycle–nerve product](../../theories/Data/Bool/CocycleNerveProduct.v)
  retains the cocycle's nonzero sphere class and the nerve's distinct loops.
  Its cocycle projection has a section, while the reverse composite loses
  the nontrivial nerve loop, so the filling transport uses only a one-sided
  retraction.

  [Cocycle coskeletality](../../theories/Set/Simplicial/Cocycle/Coskeletal.v)
  reconstructs every complete boundary above dimension three from its
  triangle labels and tetrahedron equations, over any coefficient monoid.
  The [boundary coverage lemma](../../theories/Set/Simplicial/BoundaryCoverage.v)
  retains an explicit omitted-position factorization. The
  [Boolean model](../../theories/Data/Bool/CocycleCoskeletal.v) has this
  selected 3-coskeletal structure, but is not 2-coskeletal: four triangles
  with compatible edges can violate the tetrahedron equation. Its actual
  obstructed boundary has no filler. This boundary obstruction is distinct
  from horn filling and does not contradict the model's Kan structure.

  [Coefficient change](../../theories/Cat/Diagram/CocycleMap.v) maps labels
  by a functor between the existing single-object monoid categories. It
  commutes with shape pullback and satisfies identity/composition laws.
  The [actual model map](../../theories/Set/Simplicial/Cocycle/Coefficients.v)
  is natural in all simplex operators; unique high-dimensional boundary
  filling commutes with it in specified equality. Triangle evaluation
  detects equality of these maps through their coefficient arrow actions,
  without identifying naturally isomorphic coefficient functors. The
  [Boolean collapse](../../theories/Data/Bool/CocycleCoefficients.v)
  is distinguished from identity even by the entire generated homotopy
  relation, using the existing nonzero sphere invariant.

  [Coefficient-map rigidity](../../theories/Set/Simplicial/Cocycle/CoefficientHomotopy.v)
  proves that generated homotopy identifies two coefficient-induced maps
  exactly when their arrow actions agree. The
  [Boolean coefficient classes](../../theories/Data/Bool/CocycleCoefficientClasses.v)
  classify the homotopy-saturated image of coefficient endomorphisms by
  an explicit setoid isomorphism with Boolean coefficients. Membership
  retains an inducing functor and an actual generated homotopy witness;
  equality ignores those witnesses. Identity and collapse are selected
  representatives, and sphere evaluation gives the inverse. On its own this
  classifies the saturated image; recovery below proves it exhaustive.

  [Generated map composition](../../theories/Set/Simplicial/Cocycle/MapComposition.v)
  descends pre/postcomposition along actual homotopy generators and gives
  an explicitly selected monoid on all cocycle-model self-maps. The
  [Boolean coefficient-class monoid](../../theories/Data/Bool/CocycleClassComposition.v)
  retains actual composite representatives and inducing composite functors.
  Its sphere-value classifier sends multiplication to conjunction and its
  unit to true; collapse is absorbing, and these two classes are commutative
  and idempotent. The general self-map monoid need not be commutative:
  projection and exchange on the two-Boolean coefficient model distinguish
  the two composition orders even under generated homotopy.

  [Map recovery](../../theories/Set/Simplicial/Cocycle/MapRecovery.v)
  recovers a coefficient functor from every actual natural transformation
  between cocycle models. Degeneracy forces its unit law, and a tetrahedron
  with labels `x,y,xy,1` forces multiplication. The model round trip is a
  natural equality; the coefficient round trip has unit-component natural
  isomorphism. Generated homotopy and natural equality consequently agree
  for all such maps, over arbitrary coefficient monoids. The
  [full Boolean classification](../../theories/Data/Bool/CocycleAllMaps.v)
  now applies to every self-map, preserving its original representative
  and explicitly recovering its inducing functor. Its two-class isomorphism
  and conjunction composition law reuse the earlier image classification.

  [Cocycle equivalences](../../theories/Set/Simplicial/Cocycle/Equivalence.v)
  compare actual two-sided simplicial homotopy inverses with natural
  inverses. Rigidity turns the two given cylinders into inverse equations;
  endpoint replacement constructs actual cylinders from those equations.
  Both conversions retain the chosen inverse data. The
  [Boolean invertibility criterion](../../theories/Data/Bool/CocycleEquivalences.v)
  is exactly classifier value true, with an explicit identity inverse and
  actual constant cylinders. Collapse has neither a natural inverse nor a
  two-sided actual homotopy inverse. This is a theorem for these cocycle
  models, not a claim about arbitrary weak equivalences.

  [Selected coefficient inverses](../../theories/Set/Simplicial/Cocycle/CoefficientInverses.v)
  recover mutually inverse coefficient actions from any specified actual
  two-sided homotopy inverse. Conversely, specified coefficient functors with
  inverse action laws induce an actual model inverse and both inverse cylinders.
  The same selected maps are retained; equations compare setoid actions, not
  natural-isomorphism classes of the single-object coefficient functors.

  [The fixed-pair triangle criterion](../../theories/Set/Simplicial/Cocycle/InverseCriterion.v)
  detects a specified inverse equation by recovered coefficient actions and
  constructs both actual inverse cylinders without replacing the reverse map.
  [Two-Boolean coefficient swap](../../theories/Data/Bool/CocycleSwap.v)
  is a concrete involutive self-equivalence with a nonidentity generated
  homotopy class, detected by an asymmetric triangle.

  [Three-Boolean coefficient permutations](../../theories/Data/Bool/CocyclePermutations.v)
  supply two adjacent involutive self-equivalences and the reverse-order
  chosen inverse of their composite. Actual maps satisfy the braid and
  composite-cube relations; an asymmetric triangle separates the two
  composite orders even under generated homotopy. This does not classify
  the full self-equivalence family.

  [General coordinate cocycles](../../theories/Cat/Diagram/CocycleProduct.v)
  pair labels over any shape, with projection beta/eta and pullback laws.
  [The product comparison](../../theories/Set/Simplicial/Cocycle/Product.v)
  is a natural isomorphism from product coefficients to the pointwise product
  of the two actual models, retaining the selected split and join.
  [The Boolean consumer](../../theories/Data/Bool/CocycleProduct.v)
  identifies the existing pair model with two actual Boolean cocycles and
  intertwines its original swap with exchange of the factors.

  [Independent product coefficient changes](../../theories/Cat/Diagram/CocycleProductMap.v)
  reuse the product functor and commute with arbitrary-shape pairing and
  projections. [Both comparison squares](../../theories/Set/Simplicial/Cocycle/ProductNaturality.v)
  commute with these changes, including the specified join, and actual model
  identity/composition laws are retained.
  [Independent Boolean collapses](../../theories/Data/Bool/CocycleProductMaps.v)
  are commuting idempotents with distinct generated homotopy classes;
  exchange transports the first-coordinate collapse to the second.

  [The full model product property](../../theories/Set/Simplicial/Cocycle/ProductUniversal.v)
  transports the existing pointwise universal property through the selected
  comparison. Its mediator pairs maps from any simplicial source, with
  beta/eta, projection extensionality, precomposition and derived Proper.
  Actual diagonal and independent-coordinate mediators remain computational.

  [The singleton coefficient model](../../theories/Set/Simplicial/Cocycle/Terminal.v)
  is terminal among all simplicial sets, with a native unit-labelled map.
  [The actual model category](../../theories/Set/Simplicial/Cocycle/Category.v)
  retains every simplicial map between fixed-size coefficient models. Its
  explicitly enabled cartesian structure uses that terminal model and the
  accepted product cones; inclusion preserves both ambient universal properties.
  Importing the module selects neither structure globally.

  [The actual equivalence core and automorphism groups](../../theories/Set/Simplicial/Cocycle/Automorphisms.v)
  reuse the core groupoid and endomorphism-group constructions. They retain
  each selected inverse; group equality is exactly generated homotopy of
  the underlying maps, not equality of inverse records.
  [The three-Boolean automorphism group](../../theories/Data/Bool/CocycleAutomorphisms.v)
  contains the original adjacent swaps and is noncommutative by the existing
  triangle counterexample, with braid and cube relations. No classification
  of its full automorphism group is asserted.

  [A Boolean cocycle shear](../../theories/Data/Bool/CocycleShear.v)
  provides an actual automorphism beyond coordinate permutations of two
  coefficients. Its actual inverse cylinders reuse the general selected
  reverse; the diagonal triangle separates it from identity and swap, even
  under generated homotopy. Shear and swap do not commute, and their product
  has cube equal to the unit. No full automorphism-group classification is
  asserted.

  [The full Boolean-pair classification](../../theories/Data/Bool/CocyclePairClassification.v)
  determines coefficient actions by the two basis values, even at an arbitrary
  target monoid. Every actual pair automorphism is specified-equal to one of
  six computable swap/shear representatives, with unique code. Code inversion
  represents the original selected inverse map, without identifying inverse
  witness records. This classification is only for two Boolean coefficients.

  [All Boolean-pair self-maps](../../theories/Data/Bool/CocyclePairEndomorphisms.v)
  have sixteen native basis-image codes, including noninvertible maps.
  Encoding/decoding classify every actual self-map by specified equality;
  code composition represents actual vertical composition, with the original
  identity and associativity. A zero-map obstruction and noncommuting
  shear/collapse computations distinguish this from the six automorphism
  classes. No code group structure or global coefficient-action family is
  added.

  [Computed Boolean-pair invertibility](../../theories/Data/Bool/CocyclePairInvertibility.v)
  tests the characteristic-two determinant of the recovered code. A true
  flag supplies an explicit adjugate inverse and actual cylinders for the
  original supplied map; any given actual inverse forces that flag. The
  adjugate map is compared with independently stored inverses only by NatEq.
  Neither code group structures nor global coefficient actions are chosen.

  [Three computed Boolean-pair normal forms](../../theories/Data/Bool/CocyclePairNormalForm.v)
  give explicit invertible left and right changes taking every supplied
  actual map to zero, first-coordinate projection or identity by NatEq.
  The chosen changes retain their adjugate inverse maps and actual cylinders;
  native rank tags are preserved and normal selection is idempotent. This is
  a constructive normal-form comparison for this finite model, not a general
  field theorem, rank-nullity theorem or complete two-sided orbit criterion.

  [The finite two-sided orbit criterion](../../theories/Data/Bool/CocyclePairOrbits.v)
  completes that model-specific comparison: two supplied actual maps have
  equal native rank exactly when left and right actual equivalences relate
  them. The backward construction retains both computed maps, their selected
  adjugate inverses and the original NatEq comparison as Type-valued data.
  Arbitrarily given equivalences preserve rank by the accepted six-code
  classification. Specified-equality transport keeps the given left/right
  maps and their same inverse witnesses. This adds no code bundle or global action.

  [The square of a monoid](../../theories/Algebra/Monoid/Square.v)
  is the endomorphism monoid in the product category. The first projection
  retracts the inclusion $x \mapsto (x,1)$ for every monoid. Commutativity
  makes multiplication a functor out of the same square.

  [Cocycle pointwise multiplication](../../theories/Set/Simplicial/Cocycle/Pointwise.v)
  combines the original pair/join with that coefficient functor for maps
  from any simplicial source. It retains raw triangle products and gives
  specified-equality respectfulness, commutativity, associativity and source
  precomposition, without a new product or algebra choice.

  Supplied coefficient functors also preserve this pointwise operation;
  the postcomposition law uses their original multiplication-preservation
  witness, not equality of the commutativity evidence.

  [Coefficient retractions](../../theories/Set/Simplicial/Cocycle/Split.v)
  induce actual retractions under a single pointwise equation, with independent
  source/target coefficient sizes.
  [Rank-one factorization](../../theories/Data/Bool/CocyclePairRankOne.v)
  factors the original actual pair map through the existing single Boolean
  model. Inclusion and projection split separately, with their selected
  partners retained. A nilpotent rank-one example shows these two factors
  need not be mutual inverses; no categorical image universal property or
  new chosen image structure is asserted.

  [The actual rank-one image candidate](../../theories/Data/Bool/CocyclePairRankOneImage.v)
  now instantiates the accepted split-factor image in the original functor
  category. Its image domain is the original single Boolean model, source
  factor is the original projection, and minimality retains each supplied
  factor followed by the original section. Target/source boundaries and
  mediator uniqueness use existing monic cancellation. No image UP is
  reproved and no chosen image instance is installed.

  [The image retract](../../theories/Data/Bool/CocyclePairImageRetract.v)
  uses that inclusion's own original retraction to give an explicit idempotent
  projector. It fixes the inclusion and every rank-one map with this image;
  fixed arrows from arbitrary simplicial sources have the retained
  retraction-based factor, unique by the split law. The nilpotent example
  distinguishes this projector from the original map. No chosen image is installed.

  [Comparison of image inclusions](../../theories/Data/Bool/CocyclePairImageComparison.v)
  retains the second retraction after the first inclusion. Mutual fixed-image
  equations give inverse factors via the existing fixed-factor uniqueness;
  the inverse witness stores the computed reverse factor. Actual nilpotent
  and first-coordinate maps demonstrate the same image with different maps,
  without identifying their records or installing chosen images.

  [Testing image containment on actual maps](../../theories/Data/Bool/CocyclePairImageContainment.v)
  uses the original section to recover the inclusion from a rank-one map.
  Another image projector fixes that map exactly when it fixes its inclusion;
  mutual map tests feed the existing inverse-preserving comparison. Equal
  rank alone does not imply image containment, as the two coordinate images show.

  [The three rank-one image directions](../../theories/Data/Bool/CocyclePairImageDirections.v)
  read the first nonzero column of the original code. Under both rank-one
  premises, actual image containment is equivalent to equality of these
  directions: first coordinate, second coordinate or diagonal. The original
  inclusion sends the single Boolean generator to this native direction;
  equal directions retain the previously computed image comparison inverse.

  [Rank-one composition](../../theories/Data/Bool/CocyclePairRankOneComposition.v)
  evaluates the original left projection on the right image direction.
  This Boolean interaction detects a zero composite; otherwise the composite
  remains rank one with the original left image direction. Self-composition
  is the original actual map or zero according to the same scalar. The
  nilpotent/coordinate-projection consumer checks both noncommuting orders.

  [Explicit rank-one conjugacy](../../theories/Data/Bool/CocyclePairRankOneConjugacy.v)
  corrects the original left change by a shear when needed. Its decoded
  adjugate is the stored inverse. The existing endomorphism conjugation
  sends the original actual map to coordinate projection or the nilpotent
  representative according to self-interaction, without a global action
  or a chosen image structure.

  [The exact rank-one conjugacy criterion](../../theories/Data/Bool/CocyclePairRankOneConjugacyCriterion.v)
  compares self-interaction flags. Equal flags give an explicit between-map
  coordinate isomorphism retaining its decoded adjugate. Conversely, any
  supplied actual coordinate isomorphism preserves the flag, by comparing
  its given inverse with the adjugate only in NatEq. Thus the idempotent and
  nilpotent rank-one types are precisely the two actual conjugacy classes.

  [Invertible conjugacy normal forms](../../theories/Data/Bool/CocyclePairInvertibleConjugacy.v)
  reduce the six invertible coefficient matrices to identity, swap or a
  three-cycle. The explicit coordinate change keeps its decoded adjugate;
  general endomorphism conjugation transports the original actual map.
  The native representative is invariant under invertible coordinate changes;
  actual shear and reverse-cycle consumers verify order two and order three.

  [The exact invertible conjugacy criterion](../../theories/Data/Bool/CocyclePairInvertibleConjugacyCriterion.v)
  equates actual conjugacy with equality of the native normal representatives.
  Sufficiency retains the explicit between-map coordinate change and adjugate;
  necessity accepts any supplied actual isomorphism. An encoded-conjugation
  lemma compares its reverse only in NatEq and needs no invertibility of
  the conjugated map. Identity, order-two and order-three types are distinct.

  [Complete finite conjugacy](../../theories/Data/Bool/CocyclePairCompleteConjugacy.v)
  combines zero, both rank-one types and all three invertible types into
  six native representatives for every actual Boolean-pair self-map.
  The total normal selector is stable and conjugacy-invariant. Equality of
  representatives is exactly actual conjugacy, with an explicit between-map
  isomorphism and its stored adjugate, without rank or invertibility premises
  on the two maps. No global action or code bundle is introduced.

  [Finite dynamics](../../theories/Data/Bool/CocyclePairDynamics.v)
  iterate each original actual map with Stdlib iteration. Every iterate
  repeats with period six after step two. The original sixth iterate is an
  explicit idempotent commuting with the map and absorbing its second
  iterate. Nilpotent, projected and invertible consumers have respectively
  zero, projected and full stable parts; no image object is chosen.

  [The stable-part inverse](../../theories/Data/Bool/CocyclePairStableInverse.v)
  retains the original fifth iterate. Both products with the original map
  are the sixth-iterate projector; its inverse sandwich is unchanged and
  it cancels an additional step after the transient part. For invertible
  maps it is an actual inverse and agrees with any given inverse in NatEq.
  Nilpotent consumers distinguish this from an inverse on the whole model;
  no shared inverse structure or image object is chosen.

  [Intertwining the original dynamics](../../theories/Data/Bool/CocyclePairIntertwining.v)
  applies general endomorphism iteration by conversion to unchanged actual
  Boolean-pair maps. Any given intertwiner preserves every original iterate,
  sixth-iterate projector and fifth-iterate stable inverse. It need not be
  invertible, and the two self-maps may differ; no global action is formed.

  [The stable-inverse criterion](../../theories/Data/Bool/CocyclePairStableInverseCriterion.v)
  characterizes the original fifth iterate by three specified equations:
  commutation, the inverse sandwich and cancellation after the transient
  part. This includes singular maps without a full inverse. Concrete
  Boolean-pair candidates show that none of these equations can be omitted;
  no shared generalized-inverse structure or default is introduced.

  [Stable composition](../../theories/Data/Bool/CocyclePairStableComposition.v)
  proves reverse-order composition for stable inverses and same-order
  composition for stable projectors when the original maps commute.
  Existing intertwining also makes their stable dynamics commute with the
  other map. Two noncommuting nilpotent maps disprove either product law
  without the supplied commutation equation; no shared power theory is added.

  [Removing the transient part](../../theories/Data/Bool/CocyclePairStableCore.v)
  retains the original seventh iterate as stable core. Applying the stable
  inverse twice gives this core; normalizing twice makes no further change,
  while the original stable inverse and projector are preserved. A fixed
  core is characterized by the other reflexive inverse equation. Cycles
  remain cycles: idempotence of normalization does not mean its output map
  is idempotent. No image object or general inverse structure is chosen.

  [Stable/transient decomposition](../../theories/Data/Bool/CocyclePairDecomposition.v)
  uses the same operation as pointwise xor on the original Boolean-pair
  model. The original map is its stable core plus a square-zero transient
  part, and both composition orders of the parts vanish. Commutativity is
  explicit evidence for the existing coefficient multiplication, not a
  default structure or a code/ring bundle.

  [Canonical decomposition](../../theories/Data/Bool/CocyclePairCanonicalDecomposition.v)
  compares any given reconstruction with a stable part, square-zero part
  and both annihilation boundaries to the original core and transient.
  The comparison retains all specified witnesses. Any actual intertwiner
  preserves the transient part too, using general pointwise coefficient
  postcomposition and recovery of arbitrary actual coefficient actions.

  [Multiplying decompositions](../../theories/Data/Bool/CocyclePairDecompositionProduct.v)
  proves that stable cores preserve commuting composition and that the
  transient of a composite is the sum of its two mixed terms. In this
  finite two-dimensional model the product of two commuting transients
  vanishes. Even for commuting maps the core need not preserve pointwise
  sums, as a shear and identity demonstrate.

  [Explicit centralizers](../../theories/Data/Bool/CocyclePairCentralizer.v)
  parameterize every actual map commuting with a supplied Boolean-pair
  self-map. The six accepted normal forms give unrestricted, diagonal,
  upper-triangular, symmetric or cycle-polynomial data; the same selected
  adjugate transports them back. Soundness and completeness use NatEq on
  the original supplied maps. Parameters may be redundant; no algebra
  substructure, default or global action is selected.

  [Invertible commuting members](../../theories/Data/Bool/CocyclePairCentralizerInverse.v)
  have explicit native determinant flags in the same six normal families.
  Positive parameters retain the original family map and its decoded
  adjugate inverse, which also commutes. Any separately given reverse agrees
  only in NatEq. The actual iff distinguishes these from singular commuting
  maps without selecting a subgroup or global action.

  [Closure with explicit coordinates](../../theories/Data/Bool/CocyclePairCentralizerClosure.v)
  retains the original zero and identity members and computes coordinates
  for composition, pointwise sum and stable inverse in the same commuting
  family. Closure uses category, pointwise and intertwining laws rather
  than another matrix search. The full family is sum-closed, but its
  invertible members need not be: a member plus itself can be zero.
  No algebra structure or default is selected.

  [Non-scalar polynomial commutants](../../theories/Data/Bool/CocyclePairCentralizerPolynomial.v)
  classifies commuting maps as zero, identity, the original map or its sum
  with identity, and proves pairwise commutation without selecting an algebra.

  [The finite double commutant](../../theories/Data/Bool/CocyclePairBicommutant.v)
  is the same four-map polynomial family, including at the scalar boundary.
  Projection and nilpotent tests force scalar coefficients; actual maps are
  compared by NatEq, with no selected algebra structure.

  [Unique Boolean polynomial coordinates](../../theories/Data/Bool/CocyclePairPolynomialCoordinates.v)
  compute the two coefficients directly from original matrix entries.
  For non-scalar maps evaluation and coordinate extraction recover one another;
  scalar collisions remain explicit, without selecting an algebra structure.

  [Boolean coordinate arithmetic](../../theories/Data/Bool/CocyclePairPolynomialArithmetic.v)
  computes sums and composites using the original trace and determinant.
  Actual polynomial maps satisfy the same formulas even for scalars;
  unique-coordinate recovery is restricted to non-scalars. Nilpotent,
  projection and order-three models exhibit distinct square relations.

  [Polynomial-coordinate inverses](../../theories/Data/Bool/CocyclePairPolynomialInverse.v)
  express the original determinant as a Boolean norm and its adjugate as
  an explicit parameter pair. Positive norm reuses the original actual
  inverse witness and stored reverse, compared with polynomial evaluation
  and independently supplied inverses only by NatEq.

  [Polynomial intertwining and coordinate transport](../../theories/Data/Bool/CocyclePairPolynomialIntertwining.v)
  keep the same Boolean parameters along any given intertwiner. A supplied
  isomorphism and comparison square preserve computed non-scalar coordinates,
  using the original stored inverse for cancellation, not a global action.

  [One cyclic triangle sample](../../theories/Data/Bool/CocyclePairCyclicSampling.v)
  uses an explicit vector and its original image as a basis for a non-scalar
  map. Its original adjugate recovers polynomial coordinates from one actual
  triangle observation. Two commuting actual maps agree exactly when these
  samples agree; both non-scalarity and commutation are essential.

  [Explicit cyclic frames for conjugacy](../../theories/Data/Bool/CocyclePairCyclicConjugacy.v)
  compare a non-scalar original map with its trace/determinant companion.
  Equal invariants give a concrete comparison of two original maps by
  composing their selected frames, with the same adjugate reverses retained.
  This constructs witnesses rather than replacing the existing conjugacy classification.

  [The faithful coefficient action](../../theories/Set/Simplicial/Cocycle/AutomorphismAction.v)
  sends the potentially large actual automorphism group to invertible maps
  of the original small coefficient setoid. Triangle recovery detects all
  actual maps; its action is faithful and keeps the stored inverse action.
  [Three-Boolean coordinate formulas](../../theories/Data/Bool/CocycleAutomorphismAction.v)
  compute adjacent swaps, the three-cycle and its selected inverse without
  resizing the coefficient set or classifying all automorphisms.

  [Transport of actual automorphisms](../../theories/Set/Simplicial/Cocycle/AutomorphismTransport.v)
  reuses endomorphism conjugation in the model core, retaining the supplied
  actual equivalence and its chosen reverse. The same generic reverse functor
  and natural inverse comparisons give a category isomorphism of the
  one-object automorphism categories; selected inverses and coefficient
  actions are preserved. Independent inverse witnesses are compared only
  through specified arrow equality.
  [The noncommutative Boolean consumer](../../theories/Data/Bool/CocycleAutomorphismTransport.v)
  transports the second adjacent swap along the first to exchange the outer
  coordinates. It computes the original group multiplication order and
  distinguishes this transport from the identity.

  [Equivariance of the coefficient actions](../../theories/Set/Simplicial/Cocycle/EquivariantAction.v)
  upgrades the transport action formula to a natural isomorphism from the
  original coefficient action to the transported action. Its forward and
  inverse components are exactly the recovered maps of the supplied actual
  equivalence; inverse naturality is inherited, not additional input.

  [The actual automorphism family](../../theories/Set/Simplicial/Cocycle/AutomorphismFamily.v)
  specializes this construction to the model core. Original maps, stored
  reverses and automorphism categories are retained. Coefficient actions
  remain individually available at their native sizes; no global natural
  comparison into a constant SetCat-valued family is asserted here.

  [The complete coefficient invertibility criterion](../../theories/Set/Simplicial/Cocycle/Invertibility.v)
  identifies actual two-sided homotopy invertibility with full faithfulness
  of the supplied coefficient functor, or of the recovered functor for any
  actual map. The inverse reuses the general indexed-image inverse's same
  Type-valued fullness preimages, with independent native Hom sizes.
  [Boolean consumers](../../theories/Data/Bool/CocycleInvertibility.v)
  reconstruct the original swap inverse from those choices and reject both
  coefficient and recovered-coefficient full faithfulness for collapse.

  [The coefficient-action image](../../theories/Set/Simplicial/Cocycle/AutomorphismImage.v)
  consists exactly of fully faithful coefficient functors up to specified
  action equality. Computational constructors retain fullness preimages or
  the chosen representative's inverse; beta/eta and unit/composite/inverse
  laws compare actions without equating fullness records.
  [Actual Boolean representatives](../../theories/Data/Bool/CocycleAutomorphismImage.v)
  reconstruct the original swap and every actual group element, while the
  collapse coefficient functor has no automorphism-action representative.

The [CCC theory](CCCStructure.md#ccc-modules-and-the-category-of-cccs)
separates its [complete bundle](../../theories/Cat/CCC/Core.v),
[structured functors](../../theories/Cat/CCC/Functor.v) and
[category of CCCs](../../theories/Cat/CCC/Category.v). `CCCCat` has CCC bundles
as objects, preserving functors as arrows and natural-isomorphism equality;
`CCCForgetF` is its faithful forgetful functor to `CatCat`.

### Commutativity and interchange

For a [strong monad](../../theories/Cat/Monad/Strength.v) on a cartesian
category, run two independent computations in either order and keep the
results in the same positions. Three conditions are equivalent.

- [Monad](../../theories/Cat/Monad/Commutative.v) — `monad_pair_rev` and
  `monad_pair` agree in the chosen Hom equality.
- [Applicative](../../theories/Cat/Applicative/Commutative.v) — pairing
  with `MonadA` respects the product swap.
- [Kleisli](../../theories/Cat/Computational/Arrow/Commutative.v) — the two
  tensor actions satisfy interchange. `KleisliSymMonoidalCat` reuses the
  associator, unitors and symmetry of the premonoidal category.

The [computational effects guide](ComputationalEffects.md) follows the
same question through Freyd categories, static Arrows and dynamic
application. It explains [which operations survive recovery](ComputationalEffects.md#what-recovery-preserves)
and [when global computations detect interchange](ComputationalEffects.md#when-order-is-irrelevant).
The [three monoid presentations](ComputationalEffects.md#three-monoid-presentations)
use different tensors. Their [free constructions](ComputationalEffects.md#free-constructions)
share one proof of extension and uniqueness for finite words.

[Reader](../../theories/Set/Computational/Reader.v) reads the same environment
in both orders. For [State](../../theories/Set/Computational/State.v), the last
write wins, so the orders agree for all computations exactly when all
states are equivalent. The [regression examples](../../tests/category/CommutativeEffects.v)
compute both orders on Boolean state.

### Topos and ETCS

`Topos` is a Minks structure extending `CCC` by pullbacks and a subobject
classifier. Its flat component storage retains each choice once; generated
parent views reconstruct the same cartesian closed choices. The classifier
uses the inherited terminal component. Import `Cats.Topos.Core`
for elementary topos theory without well-pointedness, choice or a
natural-numbers object. Import `Cats.Topos.Sub` directly for the classifier
interface and its existing proofs. Optional natural-numbers structures live
in `Cats.Topos.Nat`, and the stronger set-theory bundle in `Cats.Topos.ETCS`.
The modules live under `Topos/`; there are no ETCS compatibility imports.
Characteristic arrows respect monomorphism equality, detect subobject
equivalence and turn pullback into precomposition. These laws need only a
chosen terminal object and classifier; [pullback monicity](../../theories/Cat/Subobject.v)
holds in any category for a supplied pullback square.
The optional [representation module](../../theories/Topos/Representation.v) uses
truth as the generic subobject and reuses the universal-element theorem
to represent the subobject functor by explicitly lifted classifier arrows.
For finite intersections, [SubobjectIntersection](../../theories/Cat/SubobjectIntersection.v)
uses binary products in the Type-valued subobject preorder category.
Its [inverse-image laws](../../theories/Set/Category/SubobjectIntersection.v)
need only chosen pullbacks and preserve comparison-factor data.
The optional [conjunction module](../../theories/Topos/Conjunction.v) classifies
paired truth. It proves substitution and truth criteria, and transports
intersection classification and laws to predicates.
The optional [predicate order](../../theories/Topos/PredicateOrder.v) retains
entailment factors, proves substitution monotone, and identifies conjunction
as greatest lower bound.
The optional [implication module](../../theories/Topos/Implication.v) classifies
the equalizer of conjunction and first projection. It proves substitution,
the truth criterion and the Type-valued Heyting adjunction with conjunction.
Equalizers remain explicit choices; a topos obtains them from its products
and pullbacks through the existing finite-limit conversion.
[Classifier predicates](../../theories/Topos/Heyting.v) form a Heyting
algebra on the original hom-set. In any topos, `ToposHeyting X` chooses
the equalizers from those same products and pullbacks.
The optional [universal quantifier](../../theories/Topos/Forall.v) classifies
the name of constant truth. It gives quantification over a fixed product
factor, commuting with context substitution and right adjoint to projection
substitution, with transparent entailment factors.
The optional [predicate categories](../../theories/Topos/PredicateCategory.v)
retain these factors as arrows and make substitution a functor, without
products or exponentials. The optional
[reindex comparisons](../../theories/Topos/PredicateReindex.v) use the general
preorder comparison bridge for identity, composition and base-arrow equality
natural isomorphisms, with unit and association diagrams in natural equality.
Adding products and exponentials, the
[projection adjunction client](../../theories/Topos/ForallAdjunction.v) applies
the general preorder bridge to assemble an actual right adjunction,
retaining the same transposes and quantifier evaluation counit.
The optional [arbitrary-arrow universal quantifier](../../theories/Topos/ForallAlong.v)
uses the existing equalizer to classify an arrow's graph. Projection
quantification of the implication from the graph to the source predicate
gives a right adjoint to arbitrary substitution. Its Type-valued correspondence,
functor and actual adjunction retain the restriction and quantification maps.
The graph and implication use the equalizers derived from the same products
and pullbacks; callers supply no additional choice. On a product projection,
the result agrees with the original quantifier in predicate equality.
`∀Ω⟦k; f⟧` denotes quantification along an arrow, while `∀Ω[A] f` retains
its original meaning of quantifying a fixed product factor. The reusable
[monomorphism restriction](../../theories/Topos/Implication.v) transports the
existing classified restriction through retained mutual factors.
The optional [bottom module](../../theories/Topos/Bottom.v) quantifies over truth
values to obtain false, the least predicate and least subobject in each
context. Inverse image preserves these subobjects; their initial structure
in the thin subobject category is explicitly enabled.
The optional [ambient initial object](../../theories/Topos/Initial.v) classifies
false on the terminal object, constructs its unique arrow to every object,
and proves strictness. Its derived `HasInitial` choice is explicitly enabled;
no initial-object axiom is added to Topos.
The optional [image construction](../../theories/Topos/Image.v) intersects the
internal family of predicates containing an arbitrary arrow. It gives its
least containing subobject and an actual epimorphic factor, with unique
mediators into other containing subobjects. The general
[image property and epi proof](../../theories/Cat/Image.v) stay outside Topos.
The optional [split-factor image](../../theories/Cat/SplitImage.v) uses a given
right inverse of the source factor and a given monomorphism, without limits,
regularity or a second inverse law. It retains the original source factor;
minimality sends each supplied factor to its composite with the same section.
The left-inverse mono helper reuses existing cancellation.
The optional [existential quantifier](../../theories/Topos/Exists.v) takes the
image of a classified subobject followed by an arbitrary base arrow. The
existing image and inverse-image correspondences give a Type-valued left
adjunction to substitution. Its predicate functor and actual adjunction retain
the same factors and transposes. Frobenius moves a substituted conjunct
outside this existential, using the existing Heyting adjunction and equalizers
derived from the same products and pullbacks. It needs no extra structure,
choice principle or image-stability assumption. This supplies arbitrary-arrow
existential quantification. Full hyperdoctrine packaging and meaningful
models remain separate.
The optional [projection existential stability](../../theories/Topos/ExistsProjection.v)
expresses the image existential by quantifying its internal truth-value upper
bounds. The formula commutes with base substitution, giving Beck–Chevalley
for product-projection squares. The comparison is an actual natural
isomorphism of predicate functors; identity and pasted-square laws include
the product and reindexing boundaries in specified natural equality. Its
introduction, leastness and comparison factors remain transparent. This
establishes projection stability.
The optional [general quantifier base change](../../theories/Topos/BeckChevalley.v)
works with any supplied candidate pullback square, retaining that square's
mediators independently of the ambient selected pullbacks. A named graph
lift reads the supplied mediator directly; its projection and witness-choice
laws follow from the original universal property. Classifying its
graph relation gives universal Beck–Chevalley; transposing through the
existing adjunctions gives existential Beck–Chevalley. Their actual natural
isomorphisms retain those two-way comparison factors. Projection
specializations agree with the earlier comparisons in natural equality,
including the boundaries between the two projection-forall presentations.
No additional image-stability axiom or limit choice is imposed.
The optional [base-change coherence](../../theories/Topos/BeckChevalleyCoherence.v)
pastes both actual quantifier comparisons along successive base substitutions.
Its forward and reverse paths explicitly retain the reindexing composition
boundaries and functor associators; the pasted natural isomorphisms store those
reverse paths. They agree with any supplied outer pullback comparison in
specified natural equality. Three-square association includes both base-arrow
associativity transports, and identity-square normalization includes both
reindexing units and functor unitors. The general path operations apply to
arbitrary predicate functors without products or exponentials. This establishes
horizontal pasting and identity coherence.
The optional [quantifier composition](../../theories/Topos/QuantifierComposition.v)
uses the generic composition of the existing adjunctions to compare iterated
quantification with quantification along a composite arrow. Identity,
base-arrow equality, both unit diagrams and three-arrow association retain
the selected natural comparisons. Its Type-valued factors are transparent
transposes of the composite adjunction's units and counits through the existing
reindexing boundaries.
The optional [vertical base change](../../theories/Topos/BeckChevalleyVertical.v)
uses these composition comparisons to cross two stacked pullback squares.
The seven-factor forward and reverse paths agree with the direct comparison
on the outer square supplied by the existing pullback-pasting theorem.
The general path construction only needs supplied predicate functors and
natural comparisons, without products or exponentials.
The optional [image stability](../../theories/Topos/ImageStability.v) identifies
the image predicate with existential quantification of truth. Existential BC
then compares the inverse image of the existing chosen image with the image
of the pulled-back arrow, retaining the actual two-way factors. The induced
factor through that inverse-image subobject satisfies both projection
boundaries, including the original selected image factor, and is epimorphic
by the existing general image theorem. Image truth characterizes epimorphisms and proves
their stability under arbitrary supplied pullbacks. This requires neither
choice nor a new image-stability axiom.
The optional [epimorphic descent](../../theories/Topos/EpiDescent.v) uses only
a terminal object and a classifier to fill every epi/mono square uniquely.
Its transparent classifier factor retains both triangle laws. Identity
squares give specified inverses for epimorphic monomorphisms; two epi-mono
factorizations compare by an isomorphism storing the reverse descent.
Actual chosen-image and supplied-pullback consumers use these constructions
without selecting any new image or pullback.
The optional [predicate descent](../../theories/Topos/PredicateDescent.v)
recovers a kernel-pair-invariant predicate by substituting its existential
image. The transparent comparison retains the BC and adjunction factors;
this beta law needs no epimorphism. For an epimorphism the descended predicate
is unique, substitution followed by existential quantification recovers the
original target predicate, and descent preserves invariant conjunctions.
The kernel square may be supplied independently of the ambient pullback
selection.
The optional [effective epimorphisms](../../theories/Topos/EffectiveEpi.v)
extends this to arbitrary arrows: uncurry their monic double-dual evaluations,
descend the resulting parameterized predicates, transpose, and use the
epi/mono diagonal to return to the original target. The transparent descent
recovers the input arrow, is unique, respects specified equality and
postcomposition, and compares independent supplied kernel choices.
The original epi, with its original codomain, is a coequalizer of every
supplied kernel pair; no fresh quotient or global choice is introduced.
Existing selected image factors and pullbacks of epis are actual consumers.
The optional [effective equivalence subobjects](../../theories/Topos/EffectiveEquivalence.v)
takes a supplied subobject of `A × A` whose Type-valued generalized-point
factor relations are equivalences. Its class map is the curried characteristic
predicate; the existing selected image supplies a quotient. The original
relation object and its original legs are a kernel pair of that projection,
with actual relation factors retained. Effective-epi descent then gives the
quotient universal property. General coequalizer uniqueness compares it to
the existing ambient coequalizer by isomorphism, not native object equality.
Only the new class-map operation gains a derived `Proper` instance.
The optional [quotient maps](../../theories/Topos/QuotientMap.v) descend maps
preserving the supplied relations, retaining actual identity/composite
relation factors. Projection boundaries determine quotient maps uniquely
and give identity, composition and specified-equality laws. A supplied
inverse that also preserves the relations induces the stored quotient
inverse. Equivalent subobject presentations compare by identity-base
quotient maps in both directions, not equality of quotient objects or
relation-law witnesses. No relation category or bundled functor is selected.
The optional [quotient morphism criteria](../../theories/Topos/QuotientMorphism.v)
first detects monicity along an epi cover by two supplied-choice pullbacks
and stable epi cancellation. A quotient map is epi exactly when its base
map followed by the target quotient covers that quotient; a base epi is
sufficient. It is mono exactly when target relation membership reflects to
an actual source relation factor. Coverage and reflection produce a stored
quotient inverse by the existing classifier balancedness theorem, without
a chosen inverse or a section of the base map.
The general [regular epimorphism theory](../../theories/Cat/RegularEpi.v)
retains a Type-valued parallel pair and its coequalizer property, without
chosen coequalizers. Its diagonal against any mono reads that original
mediator; cancellation derives the second triangle and compares independent
presentations. A regular epimorphic mono uses the same diagonal as its inverse.
The optional [Topos consumers](../../theories/Topos/RegularEpi.v) turn an epi
with a supplied kernel pair into such a witness. The existing image factors
are regular, and a supplied pullback remains regular using the supplied
kernel of its actual leg. No kernel or image choice is replaced.
The general [regular-image comparison](../../theories/Cat/RegularImage.v)
uses those diagonals to show that a supplied regular-epi/mono factorization
is an image, retaining its original factor. Two such factorizations compare
by the forward diagonal, with the reverse diagonal as specified inverse;
both source factors and target inclusions are preserved in Hom equality.
The optional [Topos comparison](../../theories/Topos/RegularImage.v) uses the
unchanged old image factor and inclusion, without choosing another image.
The general [regular-image maps](../../theories/Cat/RegularImageMap.v)
use a given two-sided square and the original source diagonal. Their two
boundaries give witness-independent congruence, identity/composition laws
and coherence with changes of factorization. An explicit reverse square
and both source inverse laws retain the reverse map as specified inverse;
a forward square alone does not assert invertibility. The optional
[Topos action](../../theories/Topos/RegularImageMap.v) keeps the old image
factors and inclusions, with no new choice or global functor.
The optional [regular factorization choice layer](../../theories/Cat/RegularFactorization.v)
takes a category as its only parameter. One transparent Type-valued
field stores each middle object, source factor, mono, equation and regularity
of that same factor. Public views merely project these pieces; candidate
images, comparisons and square maps reuse the general theory, without new
respectfulness or coherence fields. The explicit
[Topos conversion](../../theories/Topos/RegularFactorization.v) retains the old
image and all its stored data and witnesses. It is not a default instance.
This layer does not package regularity, exactness or pullback stability.
The optional [regular-epi pullback stability layer](../../theories/Cat/RegularEpiPullback.v)
takes a category as its only parameter. A single Type-valued
field takes a given pullback and regularity of its original arrow and
returns regularity of the actual leg. It requires no chosen pullbacks,
terminal object or factorization choices. Candidate images and comparison
inverses of that leg reuse the general theory. The explicit non-default
[Topos conversion](../../theories/Topos/RegularEpiPullback.v) uses its named
pullbacks only to select the actual leg's kernel, retaining the supplied
vertex and both legs and the existing transparent coequalizer data.
This weak layer does not assemble regularity or exactness.
The [regular category assembly](../../theories/Cat/Regular.v) extends
[FiniteLimitCat](../../theories/Cat/Limit/Basis.v) with regular
factorizations and stability of regular epimorphisms under pullback.
On a fixed category, `IsRegular C` supplies `HasFiniteLimitBasis C`
through its selected terminal object and pullbacks. Use `PullbackProduct`,
`PullbackEqualizer` and `PullbackFiniteLimits` explicitly when needed.
The [regular view of a topos](../../theories/Topos/Regular.v) retains
the same finite-limit basis. Products derived from this basis may differ
from the products chosen by the cartesian closed parent.
The general [regular-epi kernel-pair theory](../../theories/Cat/RegularEpiKernelPair.v)
shows that any regular epi coequalizes any supplied kernel pair. It transports
the Type-valued coequalizing equation along the given kernel mediator, then
reads the same original coequalizer mediator stored by regularity. The arrow,
its codomain, original pair and chosen operations are not replaced. Beta,
uniqueness, comparison of independent kernels/regularity witnesses and
postcomposition naturality use specified Hom equality, with no chosen
pullbacks or classifier. The optional
[Topos comparison](../../theories/Topos/RegularEpiKernelPair.v) compares this
descent with the old classifier-selected descent by Hom equality only.
The [relation-span input](../../theories/Cat/RelationSpan.v) uses actual legs,
Type-valued joint monicity and generalized common factors, without a product
choice. Precomposition and endpoint respectfulness are derived. Only the
explicit Sub display needs products; it retains the same relation object
and both directions preserve the original factor by conversion. Its
[Topos bridge](../../theories/Topos/RelationSpan.v) reuses the old equivalence
quotient, image factor and universal property. Existing pullback boundary
transport keeps the actual legs as its kernel; received regular-kernel
descent reads that same old UP. This does not choose another quotient or
presuppose an exactness interface.
The [relation-span maps](../../theories/Cat/RelationSpanMap.v) take a base
arrow and an actual relation-object arrow with both leg squares. Raw
witness transport, identity/composition and reindex coherence need no
products. Target joint monicity derives uniqueness of the relation arrow;
only the Sub bridge uses products and retains that very arrow as factor.
The [induced quotient maps](../../theories/Topos/RelationSpanMap.v) reuse the
old QuotientMap, its congruence/identity/composition laws and selected
reverse construction when an inverse base map and reverse span map are
given. They select no new quotient and build no relation category or
global functor; witness records are not equated.
The [raw reflection layer](../../theories/Cat/RelationSpanReflection.v)
compares factors through joint monicity and reflects relations along a
given left inverse with a reverse span map, retaining the actual reverse
factor; no products or right inverse are needed. Its pair-display bridge
preserves the caller's reflection result. The
[span quotient criteria](../../theories/Topos/RelationSpanMorphism.v) reuse
the old coverage/reflection epi/mono criteria. Coverage plus raw relation
reflection gives the old specified quotient inverse without requiring a
base inverse. When explicit inverse-span data is also available, general
inverse uniqueness compares the two operations by Hom equality only.
[Cat.RelationSpanPreservation](../../theories/Cat/RelationSpanPreservation.v)
extracts a relation-object arrow by evaluating generalized-element preservation
at the original span legs. Target joint monicity derives representation,
precomposition compatibility and identity/composition comparisons; the weak
extraction itself needs neither products nor joint monicity.
[Topos.RelationSpanPreservation](../../theories/Topos/RelationSpanPreservation.v)
uses that same extracted factor in the original quotient map and compares it
with any explicit span map over the same base arrow.
[Relation operations](../../theories/Cat/RelationSpanEquivalence.v)
recover reflexivity and symmetry maps from their actions on generalized
elements. Joint monicity gives representation and involutivity of reversal.
Transitivity uses a single supplied pullback of composable witnesses.

Full doctrine packaging, exactness and meaningful models remain separate.
The optional [ambient coproducts](../../theories/Topos/Coproduct.v) take the join
of two images in a double power object. They construct binary injections,
copairs and their full universal property, then reuse the existing finite
coproduct theory with the derived initial object for finite discrete colimits.
These choices are explicitly enabled. General
[double-dual evaluation](../../theories/Cat/Exponential/DoubleDual.v) stays outside
Topos; no coproduct axiom is added.
The optional [coequalizer construction](../../theories/Topos/Coequalizer.v)
evaluates on predicates identifying a parallel pair and takes the image.
It retains actual descent and proves its full universal property. Its
[general equalizing-test construction](../../theories/Cat/Exponential/Equalizing.v)
stays outside Topos. The existing finite-colimit conversion then supplies
pushouts and all colimits of a shape with an explicit finite hom cover or
finite generating graph. All these derived choices are explicitly enabled.
The optional [implication laws](../../theories/Topos/ImplicationLaws.v) exchange
antecedents and eliminate a true antecedent, without exponentials.
The optional [disjunction module](../../theories/Topos/Disjunction.v) quantifies
common upper bounds using implication. Its transparent introductions and
least-upper-bound correspondence retain entailment factors; substitution,
monotonicity and the join laws reuse the same chosen data.

`ETCS` is a Minks structure extending `Topos` with well-pointedness, split
epimorphisms and a natural-numbers object, retaining the existing chosen
initial-object field. `ToposOfCCC` and `ETCSOfTopos` are generated packers
from the supplied parent; neither stores a second category or repeats its
choices. The terminal-dependent mixins are `HasSubObjClassifier HT`,
`HasNaturalNumbersObj HT` and `IsWellPointed HT`: the category is inferred
from the selected terminal component `HT`.
The chain `ETCS → Topos → CCC → CartCat → Cat` and the second parent
`Topos → FiniteLimitCat` share the same terminal object. The optional
[initial-object theorem](../../theories/Topos/Initial.v) now derives an initial
object from the Topos structure; this batch preserves the existing ETCS field.


## Repository layout

- [Algebra](../../theories/Algebra/): setoid monoids and groups, their
  single-object categorical interpretations, endomorphism structures,
  regular actions, rings, modules and vector spaces.
  The algebraic core modules depend on foundational sets, not categories.
- [Topology](../../theories/Topology/): spaces on setoids, continuous maps,
  limits and colimits, specialization, frames of opens and sobriety.
- [Logic](../../theories/Logic/): consequence, model translations,
  Kripke frames, IPC, CPC, extensions of K, Heyting, Boolean and
  topological semantics, constructive proof search, finite model
  completeness and the Gödel translation.
- [DomainTheory](../../theories/DomainTheory/): chain and directed joins, ideal
  completion, Scott topology, least fixed points, recursive domains
  and untyped lambda calculus.
- [Set](../../theories/Set/): foundational sets with designated Type-valued equality.
  [Core](../../theories/Set/Core.v) defines `SetC`;
  [Morphism](../../theories/Set/Morphism.v) defines respectful maps and function sets.
  This layer does not depend on categories; see the
  [foundation and migration note](FoundationalSets.md).
- [Cat](../../theories/Cat/): categorical interfaces and general constructions.
  Topic extensions are grouped under [Arrow/](../../theories/Cat/Arrow/),
  [Slice/](../../theories/Cat/Slice/) and [Bicategory/](../../theories/Cat/Bicategory/),
  alongside their core modules. [Shape/](../../theories/Cat/Shape/) contains index
  categories; [Diagram.Shape](../../theories/Cat/Diagram/Shape.v) collects diagram
  constructors grouped by mathematical subject.
  [Core](../../theories/Cat/Core.v) contains categories, duality, product categories,
  and isomorphisms. Each hom is a `HomSet : SetC`; `Hom` and `HomEq` are derived.
  Universal constructions are provided separately by
  [Terminal](../../theories/Cat/Terminal.v) (including initial objects),
  [Product](../../theories/Cat/Product/Core.v),
  [Exponential](../../theories/Cat/Exponential/Core.v), and
  [Pullback](../../theories/Cat/Pullback.v).
  [Slice](../../theories/Cat/Slice/Core.v) constructs `C /C X`, with commuting triangles
  up to morphism equivalence and equality on their underlying arrows.
  [Arrow](../../theories/Cat/Arrow/Core.v) constructs `Arr C`, with commuting squares,
  domain/codomain functors, and the functor induced by a natural transformation.
  [Section](../../theories/Cat/Section.v) defines `Sec(p)` for any category,
  retaining right-inverse witnesses and comparing the section maps. It maps
  sections along commuting maps over a base (`f ▷Sec[H] s`) and pulls them
  back along a given universal square (`s[HP]Sec`).
  [Slice.Reindex](../../theories/Cat/Slice/Reindex.v) gives pullback functors on slices,
  with specified natural identity and composition comparisons; write `A[f]C`.
  [Slice.Arrow](../../theories/Cat/Slice/Arrow.v) embeds slice maps as squares over the
  identity. Write `A^Arr` for the arrow object. Slice reindexing, including its
  unit/composition comparisons, agrees with codomain cartesian factorization
  for the same chosen pullbacks; `SliceReindexSquareN f` packages the natural squares.
  [Fct](../../theories/Cat/Functor/Core.v) and
  [Natural](../../theories/Cat/Natural.v) extend opposition to functors (`F ^opF`)
  and natural transformations (`α ^opN`). Functors are compared by natural
  isomorphism (`F ≅N G`), without requiring equality of their object values.
  Whiskering is written `G ∘Nl α` and `β ∘Nr F`; composition, fixing arguments,
  and taking opposites preserve natural isomorphisms.
  [Diagram.Dual](../../theories/Cat/Diagram/Dual.v) provides cocones `D ⇒∇ X`
  and their correspondence with opposite cones.
  [Colimit](../../theories/Cat/Colimit/Core.v) reuses opposite limits, with
  [diagonal adjunctions](../../theories/Cat/Colimit/Adjunction.v) and
  [left-adjoint preservation](../../theories/Cat/Colimit/Preservation.v);
  [initial objects](../../theories/Cat/Colimit/Initial.v),
  [coproducts](../../theories/Cat/Colimit/Coproduct.v),
  [coequalizers](../../theories/Cat/Colimit/Coequalizer.v) and
  [pushouts](../../theories/Cat/Colimit/Pushout.v) have corresponding
  colimit characterizations and explicit conversions of chosen structures.
  Write `X ⊔ Y`, `⦗f,g⦘`, `Coeq[f,g]` and `πcoeq[f,g]` for the ordinary
  interfaces to opposite products and equalizers. Pushouts use
  `X ⊔[f,g] Y`, `ιpo1[f,g]`, `ιpo2[f,g]` and `po⟨i,j,H⟩`.
  The [finite-colimit bases](../../theories/Cat/Colimit/Finite.v) convert between
  initial objects with pushouts and initial objects with coproducts and
  coequalizers, and construct colimits of finite or finitely generated shapes.
  [Indexed coproducts](../../theories/Cat/Coproduct/Indexed.v) use `∐[D]`,
  `ι∐[D]` and `∐⟨κ⟩`, with
  [finite](../../theories/Cat/Coproduct/Finite.v) and
  [dependent-index](../../theories/Cat/Coproduct/Sigma.v) constructions.
  [General diagram colimits](../../theories/Cat/Colimit/Construction.v) and
  [generator-based colimits](../../theories/Cat/Colimit/Graph/Core.v) reuse the
  opposite product/equalizer theory. Colimits also support
  [transport](../../theories/Cat/Colimit/Transport.v) and
  [shape reindexing](../../theories/Cat/Colimit/Reindex.v);
  see the [duality guide](Duality.md).
  [CatCat](../../theories/Cat/CatCat.v) provides the category of categories with
  this morphism equivalence. Write `C ≃C D` for an equivalence with chosen
  quasi-inverse functors and natural isomorphisms for the two composites.
  The double-opposite comparison is a natural isomorphism whose component
  functors act as identities on objects and morphisms.
  [Comonads](../../theories/Cat/Comonad/Core.v) reuse monads on the opposite
  category. The [co-Kleisli adjunction](../../theories/Cat/Comonad/Kleisli.v)
  has extension as its left adjoint. The [store example](../../theories/Cat/Comonad/Store.v)
  derives extraction and duplication from products and exponentials.
  [Object equality](../../theories/Cat/ObjectEquality.v) equips a category
  with a setoid of objects and coherent change of arrow endpoints.
  [Bicategory](../../theories/Cat/Bicategory/Core.v) builds `Semibicat` from
  hom-categories, horizontal composition and an associator. `Bicat` adds
  identity 1-cells, unitors and the triangle.
  [Bicategory.Strict](../../theories/Cat/Bicategory/Strict.v) expresses strictness relative to
  a specified 1-cell equivalence (`f ≈₁ g`), with coherent comparison
  2-cells and strict associators/unitors. Write `α⟦p, q⟧₂` for transport of
  both endpoints of a 2-cell along specified 1-cell equivalences.
  [Bicategory.Thin](../../theories/Cat/Bicategory/Thin.v) gives a locally thin strict model
  from any category, retaining its morphism-equivalence witnesses as 2-cells.
  [Bicategory.Cat](../../theories/Cat/Bicategory/Cat.v) retains all natural
  transformations as 2-cells and proves pentagon/triangle coherence. `CatCat`
  remains its separate one-dimensional shadow up to natural isomorphism.
  [Bicategory.Homotopy](../../theories/Cat/Bicategory/Homotopy.v) constructs this shadow for any
  bicategory; the shadow of `CatBicat` is explicitly equivalent to `CatCat`.
  [The design note](TwoCategories.md) explains the levels of equality
  in this bicategory presentation. The small
  [natural-number model](../../theories/Data/Nat/TwoCat.v) has
  noninvertible 2-cells and satisfies this setoid strictness interface.
  [Fibration](../../theories/Cat/Fibration.v) defines cartesian morphisms by universal
  factorization, compares lifts over a base isomorphism, and provides chosen
  cartesian lifts with explicit base-object identifications.
  [Arrow.Fibration](../../theories/Cat/Arrow/Fibration.v) proves that cartesian arrows
  of the codomain functor are precisely pullback squares. Chosen pullbacks and
  chosen codomain lifts yield one another by explicit constructions; write
  `B[σ]Arr` for the pullback arrow object. Both choices require explicit activation.
  [Comprehension](../../theories/Cat/Comprehension.v) combines chosen lifts with a
  total-space functor and a natural projection, requiring cartesian morphisms
  to give pullback squares. Write `A ^ext[K]` for the extension and `π[K] A`
  for its display projection. `ComprehensionF K` is its functor to the arrow category;
  fullness and faithfulness are separate properties.
  `RestrictedComprehension` restricts along an interpretation that preserves
  cartesian arrows, with a natural base isomorphism and explicit target lifts.
- [Set/Category](../../theories/Set/Category/): concrete implementations using setoids
  as sets. [Core](../../theories/Set/Category/Core.v) defines their category `SetCat`;
  [Product](../../theories/Set/Category/Product.v),
  [Pullback](../../theories/Set/Category/Pullback.v), and
  [Fam](../../theories/Set/Fam/Core.v) provide independent extensions.
  [FamCat](../../theories/Set/Fam/Cat.v) assembles coherent families and
  transport-compatible maps into a category, with base and total-space
  functors to `SetCat` and their natural projection.
  [FamLift](../../theories/Set/Fam/Lift.v) raises fiber carriers and
  equality witnesses independently, preserving the base and coherent transport.
- [DTT](../../theories/DTT/): dependent type theory interfaces.
  [Display](../../theories/DTT/Display/Core.v) specifies coherent display maps over a
  type presheaf, with designated-equality conversion and chosen display pullbacks.
  [Context/Display](../../theories/DTT/Context/Display.v) constructs this choice from
  context extensions, without requiring a terminal object or arbitrary pullbacks.
  [Display/Section](../../theories/DTT/Display/Section.v) constructs `DisplayTyTmF P`
  in the reverse direction: terms are sections of the display projections,
  conversion is `e ▸D[P] s`, and substitution is `s[σ]TmD[P]`.
  [Display/Representation](../../theories/DTT/Display/Representation.v) proves
  universality of the display pair and reuses the general lifted Hom theory
  for its representation. It recovers context extensions and constructs
  `DisplayCwF P` with a separately chosen terminal context; model selection
  remains explicit. Derived context conversion and substitution lifts agree
  with the supplied display maps in specified hom equality.
- [Topos](../../theories/Topos/): elementary topos structure and classifiers,
  with separate optional natural-numbers and

Chosen universal constructions share the same design: `is_*` describes a
specific candidate, and `Has*` stores a chosen candidate with that universal
property. Mediating maps are extracted from transparent witnesses; their laws,
uniqueness, and respectfulness follow from the property. This covers
[products](../../theories/Cat/Product/Core.v),
[terminal and initial objects](../../theories/Cat/Terminal.v),
[exponentials](../../theories/Cat/Exponential/Core.v),
[pullbacks](../../theories/Cat/Pullback.v),
[natural-numbers objects](../../theories/Topos/Nat.v), and
[subobject classifiers](../../theories/Topos/Sub.v).

Loading the setoid terminal or product module registers its standard instance.
Other choices, such as pullbacks, can be enabled locally.

```coq
From Cats.Set.Category Require Import Core.
From Cats.Set.Category Require Import
  Product
  Pullback.

Local Existing Instance SetCat_HasPullback.
```

The complete cartesian closed model packages the chosen category and its structure. Pass it to clients
that take a CCC.

```coq
From Cats Require Import Cat.CCC.Core.
From Cats.Set.Category Require Import CCC.

Definition chosen_model
  : CCC
  := SetCat_CCC.
```

The [CCC/STLC research note](CCCAndSTLC.md) explains the interpretation
of simple types, contexts, substitution and βη equations in an arbitrary CCC.
The reusable [exponential laws](../../theories/Cat/Exponential/Core.v) and
[hom-setoid correspondence](../../theories/Set/Category/ExponentialHom.v) are implemented;
the general [adjunction theory](../../theories/Cat/Adjunction.v) starts with natural
hom isomorphisms and derives unit/counit and composition, including `(-) × A ⊣ (-)^A`.
The optional [preorder adjunction bridge](../../theories/Cat/Logic/Adjunction.v)
turns a Type-valued relation correspondence into this existing adjunction
interface, retaining its witness maps. It supports independently sized
preorder categories and specializes through `PreorderF`; it is independent
of Topos and does not assume classifiers, limits or a full hyperdoctrine.

The optional [preorder comparison bridge](../../theories/Cat/Logic/Natural.v)
assembles pointwise witnesses into natural transformations and mutual
comparisons into natural isomorphisms. Its source category is arbitrary;
only the target uses the existing thin preorder model. Forward/inverse
components retain their chosen data, and parallel transformations compare
by the existing `NatEq`, without native equality of witnesses.

The [limit theory](Limits.md) derives limit functors, the diagonal
adjunction and preservation of limits by right adjoints from universal properties.
The [graph and free-category constructions](Graphs.md) generate diagram
shapes and identify binary products and pullbacks with their corresponding limits.
The [small-category catalogue](SmallCategories.md) also provides arrows,
spans, parallel pairs, commuting squares, walking isomorphisms and finite ordinals.
Empty and parallel-pair limits are identified with terminal objects and
equalizers; all four shape correspondences derive right-adjoint preservation
from the general limit theorem.
The [finite-limit basis constructions](../../theories/Cat/Limit/Finite.v)
convert between `HasFiniteLimitBasis C` and a pair of `HasCart C` and
`HasEqualizer C`. Both directions retain the chosen terminal object.
For a finitely generated shape, use `PullbackGeneratedLimits` with
the first basis or `GeneratedLimits` with the second. For finite hom
covers, use `PullbackFiniteLimits` or `FiniteLimits`, respectively.
The [general limit construction](../../theories/Cat/Limit/Construction.v) uses
the equalizer of two maps between object-indexed and arrow-indexed products;
indexed products reuse discrete limits directly.
The [finite product construction](../../theories/Cat/Product/Finite.v) derives
limits of finite discrete diagrams from terminal objects and binary products,
using shared [finite positions](../../theories/Set/Finite.v).
The [generator-based construction](../../theories/Cat/Limit/Graph/Core.v) needs products
only over vertices and generating edges. Its
[finite-graph specialization](../../theories/Cat/Limit/Graph/Finite.v) derives limits
from terminal objects, binary products and equalizers, including shapes with cycles.
The [shape-transfer theorem](../../theories/Cat/Limit/Reindex.v) transfers limits
along full, essentially surjective functors, using object isomorphisms and
specified hom equality without requiring faithfulness.
The [cone presheaf comparison](../../theories/Cat/Diagram/Presheaf.v) packages
restriction and extension as an explicit natural setoid isomorphism in the
apex, with a specialization to chosen finite generators.
[STLC.Free](../../theories/STLC/Free.v) provides the completed syntax/semantics result:
interpretation in arbitrary CCCs, semantic substitution, βη soundness and
completeness at a common bound containing the syntax model. Its free-CCC
universal property extends specified base-type isomorphisms to unique natural
transformations, with invertible canonical extensions.
[The equivalence of presentations](../../theories/STLC/TypeCategory.v) identifies the context
and type presentations. See [#9](https://github.com/Godalin/rocq-cats/issues/9)
and [#20](https://github.com/Godalin/rocq-cats/issues/20) for acceptance records.
