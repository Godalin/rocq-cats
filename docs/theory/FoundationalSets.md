# Sets and designated extensional equality

The migration in [issue #19](https://github.com/Godalin/rocq-cats/issues/19)
uses one mathematical notion of a set: a carrier equipped with a specified,
Type-valued equivalence relation. Rocq's native `eq` is one concrete choice,
as for natural numbers. Function sets use pointwise equality. Equality of
functions, proof irrelevance, UIP, choice and resizing axioms are not required.

## Modules and dependencies

```text
Meta → Set.Core → Set.Morphism → Cat.Core → Instance.Set.Core
```

| Module | Responsibility |
| --- | --- |
| [Set/Core.v](../../theories/Set/Core.v) | `SetC`, carrier, designated equality, equivalence laws, `≈S` and `[≈S]` |
| [Set/Morphism.v](../../theories/Set/Morphism.v) | Respectful maps, pointwise equality, function sets, identities, composition and their laws |
| [Cat/Core.v](../../theories/Cat/Core.v) | Categories with native hom-sets, hom composition and its respectful maps |
| [Instance/Set/Core.v](../../theories/Instance/Set/Core.v) | The concrete category `SetCat` |

Neither foundational set module imports categories. `Cat.Core` exports the
set API. `Instance.Set.Core` depends only on `Cat.Core`, and clients import
model extensions individually.

To use sets independently of categories, write:

```coq
From Cats.Set Require Import Core.
From Cats.Set Require Import Morphism.
```

The prefix form avoids using the vernacular keyword `Set` as the first
component after `Require Import`. Set equality notation belongs to
`set_scope` (`%set`); category notation retains its existing scopes.

## Selected sets and maps

`MakeSetC A E` stores a type `A` and an equivalence `E : HasEquiv A`.
The relation `carrier_equiv X` and its laws `carrier_setoid X` use the
choice stored in `X`, even when another equivalence on `A` is available.

For `X Y : SetC`, `MakeFunS_resp` packs a component of type `HasResp X Y`.
Supply the function in `resp_func` and its preservation witness in
`resp_proper`. Apply the packed map as `f x`. Use `func_proper f x y e`
to compute with its chosen witness for `e : x ≈S y`.

## The category interface

`MakeCat O A` equips an object type `O` with `A : HasCat O`. Its field
`CatHomSet : O → O → SetC` selects each hom-set. The component computes
`CatHom` and `CatHomEq` from its carrier and equality. For a packed category
`C`, the public views `HomSet`, `Hom` and `HomEq` use exactly `Cat_hasCat C`.

Write `Hom[C] X Y` to specify the ambient category
and `id[X]` to specify the object of an identity. In relation arguments
such as `Proper (≈[X,Y] ==> ≈[X,Y])`, `≈[X,Y]` denotes the fixed-endpoint
`HomEq` relation. Arrow equations can be written `f ≈ g` and print with
their endpoints as `f ≈ g ⦂ Hom(X,Y)`. Negated equality prints as
`f ≉ g ⦂ Hom(X,Y)`.

Composition remains a dependent binary operation with `Proper`, so universal
properties and their `is_*`/`Has*` separation keep the same mathematical shape.
`HomEq_Equivalence` is derived from `carrier_setoid`; category constructors no
longer supply a separate equivalence-law field.

| Previous API | Current API |
| --- | --- |
| `Instance.Set.Core.SetC` and carrier projections | `Set.Core.SetC` and its projections |
| Respectful/function-set API in `Instance.Set.Core` | The same names in `Set.Morphism` |
| Separate `Hom` and `HomEq` choices | One `HomSet` choice |
| `@Hom_SetC C X Y` | `HomSet X Y` or `@HomSet C X Y` |
| `comp_l_resp`, `comp_r_resp` in `Instance.Set.Core` | The same general constructions in `Cat.Core` |

The migrated constructions include opposites, products, slices, functor
categories, categories up to natural isomorphism, bicategory homotopy
categories, thin bicategories, and the set/family models. Hom functors now
return `HomSet` directly. Yoneda and the coherent family–slice comparison
retain their original equalities and universal properties.

For some opposite-category proofs, elaboration needs the original category
or arrow endpoints explicitly. Those annotations disambiguate the same
underlying arrows; they do not introduce new equality assumptions.

## Universe constraints

`SetC@{u p}` has type `Type@{max(u+1,p+1)}` with no required inequality
between `u` and `p`. The extraction preserves this signature.

In Rocq 9.3.0, `Cat@{o h p l r}` has the constraints `h <= r`, `p <= r`
and `r <= l` up to transitivity. In particular, the carrier and equality
levels of `HomSet X Y : SetC@{h p}` can occur in either order. The two
auxiliary bounds `r` and `l` may be distinct.

`SetCat@{u p +}` explicitly names the carrier and equality sizes of its
objects first. Its complete application is `SetCat@{u p o h}`, with
`u < o`, `p < o`, `u <= h` and `p <= h`, and target
`Cat@{o h h h h}`. Carrier and equality sizes remain independent.
The size of a respectful-map carrier includes its respectfulness witnesses,
so the sizes of the resulting category's homs need not be the input `u` and `p`.
Composition applies the two supplied preservation maps directly. This keeps
Type-valued equality witnesses transparent for dependent transport and removes
three auxiliary universe parameters previously introduced by setoid rewriting;
explicit model applications retain the four mathematical parameters above.

The local `p <= u` bound of the fixed-size family–slice equivalence remains:
its fiber representation stores equality witnesses in the carrier. It is
not a constraint on basic sets, general categories or bicategories.

## Dependent types

The [CwF interface](CwFDesign.md) uses a presheaf `T : Fct (C^op) FamCat`.
In a context `Γ`, it supplies `Ty T Γ : SetC` and a coherent family
`Tm T Γ : FamS (Ty T Γ)`. Each fiber `Tm T Γ A` is a setoid. A witness of
type equality transports terms, and the transport respects substitution.
[The interface tests](../../tests/dtt/MinksInterfaces.v) exercise both
orders of the carrier and equality levels.

Choosing arbitrary type isomorphisms as type equality is not automatic:
nontrivial automorphisms may act differently on terms. A model must specify
the equality and its transport policy. Substitution laws and any comparison
isomorphisms remain separate mathematical obligations in
[issue #13](https://github.com/Godalin/rocq-cats/issues/13).

## Validation

[Universes.v](../../tests/Universes.v) retains both carrier/equality orderings
for basic sets, `SetCat`, hom-sets, functor categories and thin bicategories;
it checks distinct bicategory cell levels in both 2-cell/equality orderings,
and the fixed-size family–slice equivalence with `p < u`.

[StructureUniverses.v](../../tests/category/StructureUniverses.v) also
checks that packed categories and functors retain the selected operations
and laws when a competing instance is available.

### Original set migration

Temporary checks verify that importing `Set.Morphism` does not load `Cat`,
retain distinct Boolean equality witnesses, and check computational maps.
They also check the CwF-oriented interface above and inspect inferred
signatures and foundational `Print Assumptions` output. They are not extra
permanent model or test modules.

Locally, `dune build @all @runtest @install` passes with Rocq 9.0.1,
OCaml 5.3.0 and Dune 3.21.0. The 39 temporary assumption checks of the set
foundation, migrated categorical constructions and CwF-oriented interface
report no additional axioms.

For migration commit
[`b167881`](https://github.com/Godalin/rocq-cats/commit/b1678816d55bfabe4ba7b2ce5efb60a6fe5045f8),
[CI run 41279743771](https://github.com/Godalin/rocq-cats/actions/runs/41279743771)
completed successfully for all four images: `rocq/rocq-prover:9.0`, `9.1`,
`latest` and `dev`. This records the result for that commit; it does not
predict CI results for later changes.
