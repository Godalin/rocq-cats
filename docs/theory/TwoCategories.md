# Two-dimensional structure and equality

The [bicategory hierarchy](../../theories/Cat/Bicategory/Core.v) builds on
ordinary categories in each hom. It keeps all 2-cells, including
noninvertible ones. See [issue #14](https://github.com/Godalin/rocq-cats/issues/14).

## The interface

| Component | Added data and laws |
| --- | --- |
| `HasHomCat` | One category per pair of objects, hence vertical composition |
| `HasHorizontal` | A composition bifunctor and its action on 2-cells |
| `HasBicatAssoc` | A natural associator, its inverse and the pentagon |
| `HasBicatUnitors` | Identity 1-cells and natural left and right unit isomorphisms |
| `IsBicat` | The triangle for the chosen associator and unitors |

`Semibicat` packs the first three components. Each endomorphism category
already has a [semigroupal tensor](../../theories/Cat/Monoidal/Endomorphism.v).
`Bicat` adds the last two components. Both coherence branches use the
same `HasHorizontal`. The unitors extend that tensor to a monoidal one.

| Level | Data | Comparison |
| --- | --- | --- |
| 0-cells | `X : K` for `K : Bicat` | No object equality is required |
| 1-cells from `X` to `Y` | Objects of `HomCat X Y` | Isomorphisms are explicit 2-cell data |
| 2-cells from `f` to `g` | Morphisms of `HomCat X Y` | `Cell2Eq`, the hom-category's `HomEq` |

Identity 1-cells are chosen. Composition is a functor
`HomCat Y Z × HomCat X Y → HomCat X Z`. Thus vertical composition comes from
the hom-categories, and horizontal composition preserves identities,
composition (the interchange law), and equivalence of parallel 2-cells.
Whiskering is derived from horizontal composition with identity 2-cells.

In `bicat_scope` (`%bicat`), the notation is `X →₁ Y`, `f ⇒₂ g`, `α ≈₂ β`, `g ∘₁ f`,
`β ∘₂ α`, `β ⋆ α`, `𝟙₁ X`, `𝟙₂ f`, `g ◁ α`, and `β ▷ f`.
Parentheses distinguish vertical and horizontal composition in mixed expressions.

A weak bicategory supplies associativity and units up to specified invertible
2-cells. Forming an ordinary category of 1-cells also requires a choice of
arrow equality. Use `BicatHomotopyCat K` for isomorphism of 1-cells, or
`StrictCellCat K` for the equality chosen by a strict model.

## Universe audit

The four cell and equality levels are independent. Each hom-category
has separate levels for its objects, arrows, and arrow equality. For
`K : Bicat@{o a b h t p l}` the generated signature gives

```text
X, Y     : K                         (object level o)
HomCat   : K → K → Cat@{h t p l l}
Cell1    : K → K → Type@{h}
Cell2    : Cell1 X Y → Cell1 X Y → Type@{t}
Cell2Eq  : Cell2 f g → Cell2 f g → Type@{p}
```

The auxiliary levels satisfy `p < a <= b`, `t <= b`, `t <= l` and `p <= l`.
The product machinery contributes further upper bounds. These do not
identify the four levels. See [the foundational set layer](FoundationalSets.md).

[The universe regression check](../../tests/Universes.v) instantiates identity
functors, product categories, functor categories, and the thin construction
with both `h < p` and `p < h`. The thin model has distinct 1-cell, 2-cell and
2-cell-equality levels `Set < h < p`; bicategory projections are also checked
at `o < h < t < p` and with the 2-cell and equality levels reversed.
No resizing axiom or universe containing itself is used.

## Categories with object equality

[ObjectEquality.v](../../theories/Cat/ObjectEquality.v) extends `Cat` to
`EqCat` with an optional choice `HasObEq C`. It supplies a type-valued
equivalence `X ≈₀ Y` and an arrow `ob_eq_hom p : Hom X Y` for each witness.
`IsObEq` requires loops to act as identities and composite witnesses to act
by composition. Symmetry then supplies inverses. Two witnesses can be
different and still induce equivalent arrows.

For `p : X ≈₀ X'`, `q : Y ≈₀ Y'` and `f : Hom X Y`, the arrow
`f⟦p,q⟧₀ : Hom X' Y'` precomposes with the inverse comparison for `p`
and postcomposes with the comparison for `q`. Transport preserves identities
and composition, and changing the intermediate representative cancels.

[EqFct](../../theories/Cat/Functor/ObjectEquality.v) equips a functor with
an action on object equalities and a law preserving comparison arrows.
The law only asks about the selected target witness. Witness independence
extends it to arbitrary parallel witnesses, so `fmap_hom_transport` can
change both endpoints using any corresponding target equalities.

For `F : Fct C D`, a choice on `C` suffices to equip `InducedEqCat F`
with the same object equality and comparisons mapped by `F`.
The first factor `InducedEqF F` keeps each witness unchanged. If `F`
also preserves a choice on `D`, the inclusion `InducedInclusionEqF F`
preserves equality as well.

[ObEqF](../../theories/Instance/Set/Groupoid.v) reads this action as a
functor from the equality groupoid of `ObSet C` to `C`. In the other
direction [VtxEqCat](../../theories/Instance/Set/Vertex/Core.v) equips
the category induced by a labelled family with its original label
equality and transports. [VtxEqF](../../theories/Instance/Set/Vertex/Functor.v)
reads a vertex functor with the same selected action on labels.
The [regression tests](../../tests/category/ObjectEquality.v)
check both actions by reduction.

## Strictness relative to a 1-cell setoid

[Strict.v](../../theories/Cat/Bicategory/Strict.v) extends `Bicat` to
`StrictTwoCat`. The component `HasCell1Eq` selects a `HasObEq` on
each hom-category. This alone suffices for vertical transport.
`IsStrictTwoCat` relates the selected action to horizontal composition
and coherence. Together they give the following laws.

- The relation `R := Cell1Eq X Y` is an equivalence respected by composition.
- Every equality loop acts as an identity 2-cell. Comparisons respect vertical
  and horizontal composition, independently of the chosen relation witnesses.
- Composition is associative and unital under `R`.
- The bicategory's specified associators and unitors agree, under `≈₂`, with
  the comparisons induced by those associativity and unit witnesses.

Thus the 1-cell laws use `≈₁`, and the comparison laws use `≈₂`. There is
no native equality of 1-cells in this interface. The derived theorem
`cell1_eq_to_cell2_unique` identifies the actions of any two witnesses of the
same relation, without identifying the witnesses themselves.
`cell1_eq_to_cell2_iso` constructs the inverse comparison from the symmetry
witness; its inverse map remains computational.

The comparisons provide transport between representatives: a 2-cell
`α : f ⇒₂ g` can be moved to `f' ⇒₂ g'` by composing with the comparison
for `g ≈₁ g'` on the left and the inverse comparison for `f ≈₁ f'`
on the right. This makes the change of endpoints explicit instead of
comparing nonparallel 2-cells directly.

The operation is `cell2_transport p q α`, written `α⟦p, q⟧₂` in
`bicat_scope`. It preserves `Cell2Eq` and vertical composition. The theorem
`cell2_transport_comp_h` also identifies transport of a horizontal composite
with the horizontal composite of the separately transported cells; its endpoint
witnesses come from `comp1_proper`. This follows from the existing horizontal
comparison law and interchange, without adding strictness fields. Successive
transports agree with transport along any witnesses of the composite
equivalences; transporting back gives the original 2-cell up to `Cell2Eq`.
Both actions are independent of the chosen witnesses. For a concrete model
whose cell types unfold to an unrelated type alias, specify the bicategory
with `(K := ...)` or annotate the 2-cell type to guide elaboration.

This is strictness **relative to the supplied setoid presentation**. It does
not assert definitional or native equality of representatives, nor construct
a quotient or a strictification. Taking arbitrary invertible 2-cells as
equality witnesses with their underlying maps as comparisons does not in
general satisfy the interface: a nonidentity automorphism would violate the
equality-loop law. No such structure for `CatBicat` is claimed here.

### A concrete obstruction for the arbitrary-`NatIso` candidate

Consider the category with one object, Boolean arrows, identity `false`,
composition `xorb`, and discrete arrow equivalence. The natural endotransformation
of its identity functor with component `true` is natural by commutativity of
`xorb`. It is invertible, with itself as inverse, since `xorb true true = false`.
Its component differs from the identity component `false`.

Thus `Cell1Eq F G := NatIso F G` with comparison `p.1` cannot supply
a strict structure on `CatBicat`. The equality-loop law applied to this witness would
force `true = false`. A temporary constructive check proves this rejection
and checks its assumptions. This excludes that specific candidate, not every
possible strict presentation of `CatBicat`.

A category may carry a chosen `HasObEq` without taking every isomorphism
as an equality. A comparison of functor actions would also need to specify
how functors preserve these chosen comparisons.

## A locally thin strict model from any category

[Thin.v](../../theories/Cat/Bicategory/Thin.v) constructs `ThinBicat C` for any
ordinary category `C`:

| Level | Data |
| --- | --- |
| 0-cells | Objects of `C` |
| 1-cells | Morphisms of `C` |
| 2-cells `f ⇒₂ g` | Witnesses of `f ≈ g` in `C` |
| 2-cell equivalence | `unit` for any pair of parallel witnesses |

Vertical composition uses transitivity of `HomEq`; horizontal composition
uses `comp_proper`. Associators and unitors are the existing category-law
witnesses. Every 2-cell is invertible by symmetry of `HomEq`, and parallel
2-cells are equivalent by the specified relation. This retains their witness
data without asking for native equality or proof irrelevance.

`ThinStrictTwoCat C` uses the equality groupoid of each `HomSet X Y`.
Each witness of `HomEq` acts by itself. Consequently the composition
and arrow equality of `StrictCellCat (ThinStrictTwoCat C)` reduce to those
of `C`.

The transparent conversion `thin_hom_iso_eq` identifies isomorphisms in
`ThinHomCat C X Y` with the original `HomEq`. Its forward direction extracts
the 2-cell witness; its reverse direction uses symmetry for the inverse.
`FromThinHomotopyF C` and `ToThinHomotopyF C` act as identities on objects and
arrows. Their composites have identity-component natural isomorphisms to the
identity functors, giving `thin_bicat_homotopy_equiv C`:

```text
BicatHomotopyCat (ThinBicat C) ≃C C.
```

In particular `ThinBicat SetCat` has setoids as objects, respectful functions
as 1-cells, and witnesses of pointwise setoid equivalence as 2-cells. These
can compare maps with different underlying values in equivalent setoid
representatives. This complements the additive model, whose 2-cells can be
noninvertible.

## Categories, functors, and natural transformations

[Natural.v](../../theories/Cat/Natural.v) provides horizontal composition `β ∘Nh α`
and proves the two component formulas equivalent by naturality:

```text
β_(F' X) ∘ G(α_X) ≈ G'(α_X) ∘ β_(F X).
```

It proves interchange and packages composition as `CompNF`, a functor on the
two functor categories. Horizontal composition also preserves natural
isomorphisms, with computational inverse witnesses.

[Cat.v](../../theories/Cat/Bicategory/Cat.v) instantiates `Bicat` with `Cat`,
`FctCat C D`, `IdF`, and `CompNF`. The same structure supplies the canonical identity-
component associators and unitors and proves all coherence laws. All natural
transformations are 2-cells, including noninvertible ones; parallel 2-cells
are compared by `NatEq`. Derived whiskering agrees with the existing
`∘Nl` and `∘Nr` operations up to `NatEq`.

This is a bicategory presentation of the example. The usual mathematical
2-category of categories is strict on functor actions. In the current Rocq
representation, functors also contain `Type`-valued law witnesses. The actions
of `IdF ∘F F` and `F`, or the two parenthesizations of a triple composite,
agree definitionally, but their full records are not definitionally equal.
No native record-equality theorem is claimed. This is a representation
boundary, not a theorem that an axiom-free
strict presentation is impossible. An alternative presentation or a further
explicit extensionality result would need a separate investigation.

## The one-dimensional shadow

[Homotopy.v](../../theories/Cat/Bicategory/Homotopy.v) defines
`BicatHomotopyCat K`. Its objects and arrows are the 0-cells and 1-cells of
`K`; arrow equivalence is isomorphism in the corresponding hom-category.
Horizontal composition preserves this relation because `comp1F` preserves
isomorphisms. The chosen unitors and associator supply the ordinary category
laws. No quotient type or strictness hypothesis is required.

For `CatBicat`, `cat_bicat_homotopy_eq` transparently converts between that
arrow equivalence and `NatIso`. The functors `ToCatCatF` and `FromCatCatF`
act as identities on categories and functors, and
`cat_bicat_homotopy_equiv` supplies chosen quasi-inverses and natural
isomorphisms for their composites. Their comparison requires no equality of
the full category records.

Thus the existing [CatCat.v](../../theories/Cat/CatCat.v) has precisely the
intended equality of the general shadow. Its object isomorphisms are
equivalences with chosen quasi-inverses. All noninvertible natural
transformations remain accessible in `CatBicat`.

## An additive example with noninvertible 2-cells

[Instance/Nat/TwoCat.v](../../theories/Instance/Nat/TwoCat.v) has one 0-cell, one
1-cell, and natural numbers as 2-cells. Both compositions add natural numbers;
commutativity gives interchange. The theorem `nat_2cell_not_iso` shows that
positive 2-cells are not invertible, so the example does not restrict its
hom-category to a groupoid.

`NatStrictTwoCat` uses the singleton relation on 1-cells and sends
every witness to the 2-cell `0`. Both composition laws for comparisons
reduce to `0 + 0 = 0`. The chosen associators and unitors are also `0`.

## What this experiment establishes

The existing setoid-based category interface can serve as hom-categories for
constructive two-dimensional composition and bicategory coherence. The highest
comparison remains a `Type`-valued equivalence relation. Its witnesses are not
provided with a 3-category's compositions and coherence, so this experiment
does not establish a general framework for arbitrary higher categories.

Validation uses full-library compilation, the focused universe regression,
and temporary computation and assumption checks. No routine `Print Assumptions`
commands are added to compiled sources. After `dune build @check-library @check-tests`, the
foundational assumption check can be reproduced in the project environment:

```sh
opam exec --switch=rocq-cats -- rocq repl -quiet -I _build/install/default/lib \
  -Q _build/default/theories Cats -Q _build/default/minks/theories Minks \
  -require-import-from elpi elpi <<'EOF'
From Cats Require Import Cat.Bicategory.Strict Cat.Bicategory.Homotopy Cat.Bicategory.Thin Cat.Bicategory.Cat.
Print Assumptions ThinStrictTwoCat.
Print Assumptions BicatHomotopyCat.
Print Assumptions cat_bicat_homotopy_equiv.
Print Assumptions thin_bicat_homotopy_equiv.
Print Assumptions cell2_transport_comp_v.
Print Assumptions cell2_transport_comp_h.
EOF
```

Compatibility with the supported Rocq versions is checked by the CI matrix.
