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
