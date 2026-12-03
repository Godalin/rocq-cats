# Categories with families

A family-valued presheaf `T : Fct (C^op) FamCat` supplies the types at each
context, terms in each type, and substitution along context maps. Types and
terms have specified setoid equalities. A witness of type equality transports
terms, coherently with identity, composition and substitution. An arbitrary
fiber isomorphism does not establish that specified equality.
[Families and slices](FamiliesAndSlices.md) · [CwF core](../../theories/DTT/CwF.v)

## Interface components

`HasContextExtension`, `HasDisplay` and `HasContextRepresentation` are
Minks mixins over their specified presheaves. Their existing operations,
Type-valued universal witnesses and laws are defined once. None selects a
model merely by import.

`CwF C` is a Minks structure with the family-valued presheaf as its primary
underlying view. `MakeCwF C T HT HC` stores exactly that functor, its
`HasContextExtension T` witness and an independently supplied
`HasTerminal C`. Generated projections provide the two stored choices;
ordinary coercion supplies `T` when a functor is expected. The complete
object is not a class to be searched for, and the former `TyTmF` record
field is replaced by that underlying view. Fixed-presheaf theorems continue
to require only their relevant mixins.

[Hierarchy development](../development/HierarchyDevelopment.md) ·
[Minks interface regressions](../../tests/dtt/MinksInterfaces.v)

## Extending a context

For a context Γ and a type A over it, choose an extension, its projection to Γ,
and its generic term. A substitution into Γ paired with a term of the
substituted type determines a map into the extension. The projection and
term equations characterize that map up to hom equality. This separates
the universal property of a candidate from the choice of extensions.
[Extension](../../theories/DTT/Context/Extension.v) · [Conversion](../../theories/DTT/Context/Conversion.v)

Lifting substitutions along display projections gives pullback squares.
Terms correspond to sections of the chosen projections. Comprehension
packages those display maps and their behavior under substitution.
[Pullbacks](../../theories/DTT/Context/Pullback.v) · [Sections](../../theories/DTT/Context/Section.v) · [Comprehension](../../theories/DTT/Comprehension.v)

## Context maps as ordinary squares

`ContextProjectionArrow T X` presents the chosen extension projection as
an ordinary arrow. The Minks structure `ContextMap T X Y` stores one
`ArrowHom` between those projections; coercion exposes that same square.
Use `MakeContextMap T X Y square` to supply it. Its maps and witness are
read through `arrow_bottom`, `arrow_top` and `arrow_comm`; the former
`context_map_base`, `context_map_ext` and `context_map_comm` fields are
retired rather than duplicated.

Identity and composition wrap the existing `arrow_id` and `arrow_comp`.
`ContextMapEq` keeps the specified base-first, extension-second equality,
so commutativity witnesses are retained as data without being compared.
The base and extension functors, cartesian criterion, comprehension
embedding and canonical element interpretation use this same stored
square. No general pullback choice or terminal context is required.

[Context-map interface](../../theories/DTT/Comprehension.v) ·
[Interface regressions](../../tests/dtt/ContextMapMinks.v)

## Terms along context retractions

Given context maps `σ : Δ → Γ` and `τ : Γ → Δ` with `σ ∘ τ ≈ id`,
`tm_sub_retract_resp` substitutes along τ and uses composition and identity
conversion to recover terms of a type over Γ. Recovery after substitution
along σ is the identity in term equality. Consequently, substitution along
σ reflects term equality. These results need only the given right inverse,
with no context extensions or terminal object.

If also `τ ∘ σ ≈ id`, substitution after recovery is the identity as well.
`tm_sub_iso` packages the original substitution and the transparent recovery
map as an isomorphism of term setoids. The term fibers keep their own
carrier and equality sizes, independently of context Hom sizes. A unit-type
projection below is one possible invertible context map; its terms can be
compared by this general construction. This is a prerequisite for dependent
elimination, without choosing an eliminator or unit codes here.

[Context retractions](../../theories/DTT/Context/Isomorphism.v) ·
[Strict-level and unit-projection clients](../../tests/dtt/ContextIsomorphism.v)

## Unit-type candidates

For a fixed `A : Ty T Γ`, `is_unit_type T A` supplies a unique term of
`A[σ]` for every substitution `σ : Δ → Γ`, using the specified term
equality. The existential witnesses retain the selected terms. Their
substitution coherence follows from uniqueness, so it is not an extra
field. Designated type conversion and substitution preserve this property;
these statements need only the family-valued presheaf.

With chosen context extensions, this candidate property is constructively
equivalent to invertibility of `context_proj T A : Γ.A → Γ`. Its inverse
is the identity paired with the term supplied at identity substitution.
Conversely, the generic variable evaluated along an inverse supplies terms
over arbitrary substitutions, and pairing injectivity proves uniqueness.
The maps remain transparent and the criterion keeps term and Hom sizes
independent. No terminal context or global choice of unit codes is needed.
This does not yet choose a substitution-stable family of unit codes or
provide the dependent elimination interface for a complete unit-type theory.

[Unit-type criterion](../../theories/DTT/Unit.v) ·
[Strict-level clients](../../tests/dtt/Unit.v)

## Chosen stable unit types

The Minks mixin `HasUnitType T` chooses `UnitTy T Γ`, its introduction term,
designated equality between a substituted unit code and the selected code
at the source, and uniqueness of terms. Code stability is explicit: an
isomorphism of decoded fibers alone does not give designated type equality.
Introduction substitution coherence follows from uniqueness and is not a
separate field. These data require neither context extensions nor a terminal
context, and importing the theory does not select a model.

`chosen_unit_type` recovers the candidate property. With supplied context
extensions, `unit_context_section` pairs identity with the transported
introduction; `unit_context_iso` uses that same section as projection inverse.
The sections commute with substitution after unit-code conversion, by
cancellation against the invertible projection and the existing lift and
conversion projection laws. All term and inverse choices remain explicit.

For a coherent decoding family, `CodeUnitTypes El u v Hv` uses a supplied
code `u`, decoded element `v`, and its uniqueness witness `Hv`. The resulting
codes and terms are constant maps and sections. The model is an explicit
value, with no default registration. Nonconstant decoding can inspect type
equality witnesses during transport, so the Code/El presheaf's identity and
composition witnesses use primitive reflexivity. The model regression checks
native unit sections and lifted sections, two distinct but equivalent chosen
introductions, and rejects a discrete two-element fiber as a unit-code choice.
Dependent elimination from these candidates is developed below.

[Chosen-unit theory](../../theories/DTT/Unit.v) ·
[Code/El unit model](../../theories/Instance/Set/UnitTypes.v) ·
[Chosen-unit levels](../../tests/dtt/ChosenUnit.v) ·
[Nonconstant decoding regression](../../tests/dtt/UnitModel.v)

## Dependent unit elimination

Fix a unit-type candidate A, its context projection p and the selected
inverse section s. A motive B is a type over Γ.A; a base case is a term
of B[s] over Γ. `unit_elim_resp` extends that base case to a term of B by
the general recovery operation along the inverse context maps. Restriction
back to s satisfies β; eliminating the restriction of a term satisfies η.
The β equation determines the extension uniquely in term equality.
`unit_elim_iso` packages these same elimination and restriction maps, with
transparent operations and the given inverse choice. No global unit codes
or terminal context are required. A `HasUnitType T` model uses its existing
`chosen_unit_type`, without selecting another elimination field.

For any commuting unit-projection square `p_A ∘ k ≈ σ ∘ p_D`, invertibility
gives `k ∘ s_D ≈ s_A ∘ σ`. Elimination therefore commutes with k and σ,
after comparing `B[k][s_D]` with `B[s_A][σ]`. The motive comparison remains
an explicit Type-valued witness: a canonical one is supplied, but clients
can use a different witness with those endpoints. No witness equality or
extra pullback property is imposed. This includes ordinary substitution
lifts and the conversion needed by chosen stable unit codes.

The general `tm_sub_square` law in the CwF core handles the underlying term
substitution equation once, using only the presheaf's coherence. The unit
theory reuses it and the accepted retraction laws. The model consumer uses
a nonconstant Code/El family and a nonunit Boolean motive, so its eliminated
terms can distinguish different base cases.

[Dependent elimination](../../theories/DTT/UnitElimination.v) ·
[Strict and canonical-substitution clients](../../tests/dtt/UnitElimination.v) ·
[Code/El consumer](../../tests/dtt/UnitEliminationModel.v)

## Initial contexts and empty-type candidates

A supplied initiality witness for a context Γ gives a unique dependent term
in every type over Γ. Its universal arrow to Γ.A is a section: its composite
with the projection equals identity by initiality. The existing term/section
correspondence extracts the term without another choice or universal-property
proof. Uniqueness derives conversion and substitution coherence; substitution
between two initial contexts explicitly receives both initiality witnesses.
The selected universal arrow remains the section's actual underlying map.

`is_empty_type T A` asks that the chosen context Γ.A be initial. It supplies
`empty_elim` into every motive over Γ.A, uniqueness and compatibility with
any specified motive conversion. A map between two supplied empty contexts
preserves elimination. This is candidate-level semantics: no global initial
context, empty-code family or automatic reindexing stability is installed.
In particular, ordinary initiality is not silently treated as strict initiality.

`code_empty_type` gives explicit candidates in Code/El from a code u and a
map `El u → Empty_set`. Its context is the actual dependent sum with an empty
fiber; its universal maps eliminate that fiber. The regression uses both a
truly empty code and a nonempty Boolean code, preserves the stored universal
arrow by conversion and rules out initiality of the nonempty Boolean context.
There is no closed element of the empty context on which to claim a native
value computation. The model and its chosen context extensions stay explicit.

[Initial-context terms](../../theories/DTT/Context/Initial.v) ·
[Empty candidates](../../theories/DTT/Empty.v) ·
[Empty-code model](../../theories/Instance/Set/EmptyTypes.v) ·
[Independent levels](../../tests/dtt/EmptyTypes.v) ·
[Concrete model](../../tests/dtt/EmptyTypeModel.v)

## Selected stable empty types

Specified type conversion preserves an empty-type candidate: the existing
context-extension isomorphism transports initiality by terminality in the
opposite category. The transported universal arrow uses the original inverse
conversion; no new initiality proof or equality of law records is required.

`HasEmptyType T` is an optional Minks mixin tied to the same selected context
extensions. It stores only `EmptyTy`, a designated `empty_ty_sub` comparison
and initiality of each selected extension. Reindexed selected codes are empty
by conversion from the selected source code. Code comparison is explicit;
it is not inferred merely from isomorphism of two initial contexts.

`empty_context_map` converts the source code then uses the original
substitution lift. Its projection square, respectfulness and identity/
composition equations are derived. The same maps form `EmptyContextF` and
its original projections form `EmptyProjectionN` to identity. These structures
are explicit and the projections are not asserted invertible.
`chosen_empty_elim_sub` supplies elimination coherence without a new field.

`CodeEmptyTypes` selects the given empty code in the existing Code/El model,
retaining primitive code reflexivity and the preceding initiality witness.
The regression also uses a proof-relevant code setoid with distinct Boolean
stability witnesses: both choices remain observable as data. Kernel
conversion checks retain the actual initiality, elimination, context-map and
projection operations; no equality of arbitrary proof records is imposed.

[Chosen strict clients](../../tests/dtt/ChosenEmpty.v) ·
[Selected-code and Type-witness model](../../tests/dtt/ChosenEmptyModel.v)

## Models and size

The setoid model starts with a setoid of type codes and a coherent family
of elements over those codes. Context extension pairs an environment with
an element of its interpreted type. The CwF core can be used independently
of particular type constructors. The universes for context maps, type codes,
terms and their equality witnesses are tracked separately.
[Code/El model](../../theories/Instance/Set/CwF.v) · [Recovery criteria](CwFRecovery.md) · [Universe checks](../../tests/Universes.v)

For a coherent family El over Code, the data in context Γ take the following form:

```text
Ty Γ         = respectful maps Γ → Code
Tm Γ A       = sections of the family El reindexed along A
A[σ]         = A ∘ σ
Γ.A          = dependent pairs (γ, a) with a in El(A γ)
p(γ, a)      = γ
q(γ, a)      = a
⟨σ, t⟩(δ)    = (σ δ, t δ)
```

The empty context is the selected terminal object. Over an arbitrary base
category the same projection, generic term and pairing equations express
extension without reference to elements of a set.

## Fixed dependent-sum candidates

For supplied types `A,S` over Γ and `B` over Γ.A, `is_sigma_type T A S B`
stores an isomorphism Γ.S → (Γ.A).B together with the equation over Γ.
It does not select Σ codes globally or assert that isomorphic contexts are
natively equal. The universal pairing at any source Δ reuses the original
extension pairing followed by the specified inverse; its base equation and
substitution law include the existing type-composition conversion.

Splitting a term gives a section of the composite display projection.
Joining uses the specified inverse and the existing term–section comparison;
their βη laws identify these data by designated equality. The first projection
is an ordinary term. The native second projection lies over the recovered
**first section**, and β₂ records the exact first-coordinate boundary used for
transport. Ordinary pair η transports to the section induced by the recovered
first term. No equality of these boundary witnesses is assumed. Respectfulness
of the first projection is derived from the respectful splitting map.

The explicit term/section isomorphism raises both setoids to common carrier
and equality bounds using the existing `LiftS`; native term and Hom equality
levels are not identified. This is an explicit size wrapper, not resizing.
The concrete consumer supplies three codes and an actual decoded dependent
sum: its second fiber has Boolean equality in one branch and Boolean-valued
Type equality tokens in the other. Native pairing/projection computations
and distinct valid inverse choices exercise the selected data. No Σ-code
closure, global choice, new comprehension/fibration interface or new Set
transport computation is introduced. Stable substitution of a *family of*
Σ candidates and dependent Σ elimination remain subsequent units.

[Candidate construction and laws](../../theories/DTT/Sigma.v) ·
[Strict clients](../../tests/dtt/Sigma.v) ·
[Given-code dependent model](../../tests/dtt/SigmaModel.v)

## Dependent elimination for a fixed sum candidate

For a motive P on Γ.S, a branch lives on (Γ.A).B with type P restricted
along the candidate's specified inverse. `sigma_elim_resp` reuses general
term recovery along that inverse; its beta, eta and uniqueness laws reuse
the existing retraction theory. Evaluation at arbitrary arguments is term
substitution. The universal-pair beta equation retains the original
composition conversion, rather than identifying type-equality witnesses.
This does not select stable Sigma codes or new shared foundations.

[Elimination](../../theories/DTT/SigmaElimination.v) ·
[Strict clients](../../tests/dtt/SigmaElimination.v) ·
[Actual decoded-sum consumer](../../tests/dtt/SigmaEliminationModel.v)

## Comparing fixed sum candidates

Two candidates for the same dependent pair have transparent term comparisons:
first split with the source, then join with the target. These preserve the
complete dependent coordinates, commute with pairing, and preserve the first
term. Identity, composition and inverse laws use designated term equality;
no equality of codes or inverse witnesses is assumed. An explicitly lifted
isomorphism packages the same two comparisons at independent common size bounds.
The actual decoded-sum consumer exhibits different native results for different
valid inverse choices while verifying the comparison laws. This is comparison
at one fixed context, not substitution stability or a global Sigma selection.

[Comparison and coherence](../../theories/DTT/SigmaComparison.v) ·
[Strict clients](../../tests/dtt/SigmaComparison.v) ·
[Selected-inverse consumer](../../tests/dtt/SigmaComparisonModel.v)

## Reindexing a supplied sum candidate

For one substitution σ, the two display pullbacks paste using the accepted
swap/composition/swap operations. The given comparison makes the single
substituted extension another pullback of that same cospan. Existing pullback
uniqueness therefore gives a comparison between Δ.(S[σ]) and
(Δ.(A[σ])).(B[σ⁺]). Both projection equations retain the actual display lifts;
the inverse square and universal-pair equation use the designated composition
conversion on the second coordinate.

This derives a candidate from supplied data; it does not choose sum codes
for all pairs, or package identity/composite reindexing coherence as a stable
Sigma structure. The actual given-code model tests nonidentity and noninvertible substitutions,
both dependent branches, and different supplied inverse choices. Its base,
first coordinate and inverse values have native computation checks. The deep
forward second-coordinate probe is not claimed to reduce by native equality:
existing coherent transports can retain opaque equality witnesses. That branch
is compared by the actual specified square, without changing shared Set
transparency or identifying witnesses.

[Conditional reindexing](../../theories/DTT/SigmaSubstitution.v) ·
[Strict clients](../../tests/dtt/SigmaSubstitution.v) ·
[Nonidentity decoded consumer](../../tests/dtt/SigmaSubstitutionModel.v)

## Elimination commutes with reindexing

General term recovery across invertible context substitutions is natural
for a commuting square. The new `tm_sub_retract_square` needs only the
family-valued presheaf, not chosen context extensions; the unit elimination
square now reuses this proof, without changing its public signature.

For a fixed Sigma candidate, the accepted inverse reindexing square supplies
a motive boundary. `sigma_elim_branch_sub_resp` substitutes a branch and
converts along any caller-supplied boundary with those endpoints. Its
respectfulness and boundary-witness independence follow from existing term
substitution and coherent transport. `sigma_elim_sub` compares elimination
then reindexing with elimination of that transported branch. It does not
require that the branch already be exhibited as a restricted term, or that
the supplied boundary equal the generated one.

The actual Code/El consumer uses a motive whose decoded fiber varies with
the first sum coordinate. Both branches instantiate the specified equation.
A separate computational fixture passes genuinely different Boolean-valued
Type boundary tokens through general recovery. Neither this theorem nor the
fixture changes the earlier deep-forward-coordinate reduction limitation,
requires witness equality, or installs stable/global Sigma choices.

[General recovery](../../theories/DTT/Context/Isomorphism.v) ·
[Elimination compatibility](../../theories/DTT/SigmaEliminationSubstitution.v) ·
[Strict clients](../../tests/dtt/SigmaEliminationSubstitution.v) ·
[Varying-motive and token consumers](../../tests/dtt/SigmaEliminationSubstitutionModel.v)

## Changing the fixed sum candidate

For two candidates for the same dependent pair, `sigma_context_iso` compares
their extension contexts by composing the original comparison with the target's
specified inverse. Its stored inverse is the reverse comparison. The maps lie
over the original base, preserve the double-extension coordinates and universal
pairing, and satisfy identity/composition equations in Hom equality. Their action
on sections agrees with the earlier term comparison by the existing section eta
law; no equality of codes, inverse witnesses or function records is assumed.

A motive on the source sum context pulls back along the reverse comparison.
`sigma_elim_compare` then identifies substituted source elimination with target
elimination of the branch converted along any supplied motive boundary. The
public branch operation has no redundant identity-substitution wrapper; its proof
uses general recovery-square naturality and existing identity coherence. Boundary
witness independence is derived from coherent transport.

The actual given-code consumers retain different native context values for
different valid choices, check both stored maps, and evaluate target elimination.
A genuinely varying decoded motive also instantiates the two branch equations.
This fixed-pair comparison is not global/stable Sigma selection, and does not
change the earlier deep-forward-coordinate native-reduction boundary.

[Context and term comparisons](../../theories/DTT/SigmaComparison.v) ·
[Dependent elimination comparison](../../theories/DTT/SigmaEliminationComparison.v) ·
[Strict clients](../../tests/dtt/SigmaEliminationComparison.v) ·
[Specified-choice consumers](../../tests/dtt/SigmaEliminationComparisonModel.v)

## Invertible base substitutions have invertible display lifts

Given a supplied inverse for σ, the existing display square can be transported
to a pullback of an identity map. Comparison with the original identity pullback
shows that the original `σ⁺` is invertible. `context_lift_is_iso` keeps that
forward map and the inverse chosen by the existing pullback comparison;
`context_lift_inv` reads it directly. No global pullback choice, terminal context
or new generic pullback interface is needed.

Both inverse laws, projection to the supplied base inverse, recovery of universal
pairs through their original type-composition boundary, and uniqueness among
right inverses use the category's specified Hom equality. The construction does
not equate inverse records or require native equality of dependent transports.
It is a general CwF prerequisite for subsequent conversion/substitution coherence,
not a global Sigma structure or a change to the previous reduction boundary.

The actual given-code consumers distinguish two supplied inverses under a
Boolean-valued base relation: their native base values differ, their fiber data
are retained, and their maps remain equivalent in the specified equality. A
second consumer uses negation with a nonconstant decoded family. Native checks
cover the explicit stored field, selected base/fiber data in the first model,
and the forward values and inverse base in the second; general dependent inverse
behavior is expressed by the specified inverse equations.

[Invertible display lifts](../../theories/DTT/Context/LiftIsomorphism.v) ·
[Strict clients](../../tests/dtt/ContextLiftIsomorphism.v) ·
[Selected-inverse consumers](../../tests/dtt/ContextLiftIsomorphismModel.v)

## Converting the three presentations of a fixed sum

First transport a candidate across any supplied isomorphism of first extensions
over the same base. The accepted invertible display lift transports its second
extension; the original result extension stays fixed. This construction does
not require a type-code equality for that first-presentation isomorphism.

For designated type conversion, the first and result comparisons point from
new types to old ones. The second comparison goes from the old second type
reindexed along that first conversion to the new second type. Composing the
three supplied context isomorphisms gives the converted candidate, its base
projection equation, forward/inverse comparison squares and universal-pair
compatibility. Pairing retains both the fiber conversion witness and the original
substitution-composition boundary; no witness or code identity is assumed.

The actual Code/El consumers include code aliases with different native flags
and Boolean-valued Type equality tokens, decoded by reindexing the original
family along a respectful forgetful map. They reuse the original decoded
comparison and its laws. A further first-presentation consumer uses an explicit
unit code and a supplied context inverse, rather than a code-equality premise.
These are supplied-code constructions, not a global/stable Sigma selection.
Native checks cover the stated flags/tokens, base/first coordinates and selected
inverse data; the previously documented deep-forward-coordinate boundary remains
unchanged, with general diagrams compared by the specified equality.

[First-presentation and type conversion](../../theories/DTT/SigmaConversion.v) ·
[Strict clients](../../tests/dtt/SigmaConversion.v) ·
[Alias-code and specified-inverse consumers](../../tests/dtt/SigmaConversionModel.v)

## Fixed sums as universal substitution-term pairs

A fixed sum candidate is equivalently a universal element of the existing
substitution-term presheaf on the double extension, together with equality of
its base map and the composite display projection. That base equation is
specified Hom equality, not native equality of maps. Its term therefore keeps
its own substitution boundary; the criterion does not silently identify fibers.

The general DTT construction first transports the chosen generic pair along a
supplied context isomorphism. Its mediator is transparently the supplied inverse
composed with the original extension pairing, even for an abstract input pair.
Conversely the existing universal-element isomorphism, read in the opposite
category, gives the comparison with the chosen extension. The generic-pair
square supplies its projection law. Specializing these constructions gives the
fixed-sum criterion without repeating a universal-property proof in a model.

Both candidate arrows are recovered by Hom equality. The reverse round trip
recovers the whole dependent pair in its specified setoid equality, including
the type boundary of its term. Neither round trip compares universal-property
records or equality witnesses. The supplied-code model uses nonconstant decoding
and two inverses with distinct native false-fiber values; their universal
mediators, recovered inverse values and independent Type-valued tokens are
checked directly. This is not global/stable Sigma selection, resizing, or a
change to the earlier deep-forward-coordinate native-reduction boundary.

[Universal-pair criterion](../../theories/DTT/SigmaRepresentation.v) ·
[Strict clients](../../tests/dtt/SigmaRepresentation.v) ·
[Decoded universal elements](../../tests/dtt/SigmaRepresentationModel.v)

## Candidate comparisons commute with substitution

For two supplied candidates for the same dependent pair, the original context
comparison and the comparison of their reindexed candidates commute with the
actual display lifts. The reverse square uses the stored inverse maps. These
squares follow from the existing forward/inverse reindex equations, with no
new pullback choice or universal-property proof.

The induced term comparison is natural under substitution. Its proof uses the
original term-section equations and pairing injectivity, not native equality of
sections, inverse witnesses or type boundaries. Actual Code/El consumers use
negation and a noninjective constant base substitution, with two selected sum
inverses and nonconstant decoding. A real setoid rewrite uses the resulting
term equation. Native checks cover the first coordinate and the directly
substituted comparison; the deep reindexed second coordinate remains governed
by specified equality, retaining the previously documented reduction boundary.
This is fixed-candidate coherence, not stable/global Sigma selection or the
identity/composition coherence of a globally selected family.

[Comparison/substitution coherence](../../theories/DTT/SigmaComparisonSubstitution.v) ·
[Strict clients](../../tests/dtt/SigmaComparisonSubstitution.v) ·
[Nonconstant decoded consumers](../../tests/dtt/SigmaComparisonSubstitutionModel.v)

## Identity reindexing is specified conversion

Identity reindexing retains `A[id]`, `S[id]` and the second type along the
actual identity display lift. Compare it with conversion of the original
candidate along the specified type identity witnesses. The second conversion
explicitly uses equality of that lift with the first type's conversion map;
those maps and witnesses are not identified natively.

The original reindex and conversion squares agree after this double boundary.
Its existing inverse permits cancellation, giving equality of both comparison
arrows. Universal pairing consequently agrees, and the term comparison between
the two normalized presentations acts as the identity in specified term equality.
No equality of candidate records, global/stable Sigma choice or shared interface
is needed. These are identity coherence laws for a fixed candidate, not the
composition coherence of a globally selected family.

Strict high/low-fiber clients and actual nonconstant Code/El consumers cover two
supplied candidates, pair recovery and real setoid rewriting. Native checks cover
base/first coordinates and their distinction; no stronger deep-second-coordinate
reduction claim is added.

[Identity coherence](../../theories/DTT/SigmaIdentity.v) ·
[Strict clients](../../tests/dtt/SigmaIdentity.v) ·
[Decoded consumers](../../tests/dtt/SigmaIdentityModel.v)

## Comparing iterated and composite reindexing

For a fixed candidate and two substitutions, compare the iterated and composite
double contexts through their single presentations and the specified result-type
composition conversion. The explicit comparison retains both selected inverses.
Its two projection equations follow from the existing reindex squares and lift
composition, without another pasting operation or universal-property proof.

More generally, any double-context boundary satisfying the same base and upper
projection equations gives the composition square. Two successive display
pullbacks detect its maps, so that boundary equals the selected comparison in
Hom equality. The reverse square and universal-pair equation retain the original
inverses and type boundary. In particular, changing the supplied sum presentation
does not change this double comparison up to Hom equality, although its stored
maps and equality witnesses are not identified natively.

This unit gives the explicit comparison and a criterion for supplied boundaries;
it does not normalize all three type-composition boundaries independently of a
candidate or assert stable/global Sigma selection, triple associativity or a
stronger deep-coordinate native computation. Actual nonconstant Code/El consumers
use negation followed by a noninjective constant substitution. Their retained new
base differs natively from the old upper base; selected first coordinates and
inverse base compute. Two candidate choices instantiate the criterion and its
presentation-independence law, including a real setoid rewrite.

[Composition comparison and boundary criterion](../../theories/DTT/SigmaComposition.v) ·
[Strict clients](../../tests/dtt/SigmaComposition.v) ·
[Decoded consumers](../../tests/dtt/SigmaCompositionModel.v)

## Canonical three-substitution paths

General double-presentation transport first compares supplied sum candidates
through their single extensions and a designated equality of result types.
It preserves the base, retains the selected inverses, is independent of the
chosen equality witness in Hom equality, and satisfies composition and identity
laws without identifying proof records or requiring the same first/second types.

For three substitutions, the left canonical path substitutes the first
composition witness along the third substitution, then uses the accepted
comparison for the composite and third substitution. The right path uses the
last two substitutions, then the first with their composite, and finally the
explicit base-associativity conversion. Both paths normalize to transport along
the same endpoints. Their forward maps and stored reverse maps agree by specified
Hom equality; base and universal-pair equations retain the whole result witness.

This is coherence of canonical paths through single presentations. It does not
normalize the three double-type boundaries independently of a candidate, assert
a global/stable Sigma selection, or strengthen the deep-second-coordinate
native-reduction boundary. No shared category or comprehension interface changes.

Actual nonconstant Code/El consumers use negation, a noninjective constant
substitution and negation again, for both supplied candidates. Base/first and
inverse-base values compute; real setoid rewriting uses the path equation.
Alias-code consumers additionally use different native code flags and distinct
Type-valued equality tokens to exercise witness independence and composition.

[General presentation transport](../../theories/DTT/SigmaPresentation.v) ·
[Canonical path coherence](../../theories/DTT/SigmaAssociativity.v) ·
[Strict clients](../../tests/dtt/SigmaAssociativity.v) ·
[Decoded and alias-code consumers](../../tests/dtt/SigmaAssociativityModel.v)
