# Coherent families and slices

[Issue #5](https://github.com/Godalin/rocq-cats/issues/5) compares two
presentations of dependent data over a setoid `X`:

```text
FamSCat X ≃C (SetCat /C X).
```

## The two categories

[Slice](../../theories/Cat/Slice/Core.v) is defined for any category `C`. An object
of `C /C X` is an arrow `p : E → X`. A morphism from `p` to `q : D → X`
consists of `h : E → D` and a witness `q ∘ h ≈ p`. Morphism equivalence uses
the original `HomEq` on `h`, without comparing the triangle witnesses.
`SliceDomF` forgets the projection to `X`.

[FamFixed](../../theories/Instance/Set/Fam/Fixed.v) defines `FamSCat X`. Its
objects are the existing coherent families `FamS X`. A map `A →Fam B` is
a family of respectful maps `φ_x : A x →r B x` commuting with transport.
The relation `φ ≈Fam ψ` compares their values pointwise.
`FamReindexF f` extends substitution to these fiberwise maps.

[The category of all families](../../theories/Instance/Set/Fam/Cat.v)
also allows a change of base. For `f : FamF U V`, the base map acts
by `f x` and the fiber map has type `fiber_map f : U →Fam V[f]S`.
Reindexing the target lets both kinds of morphism use the same
`fam_map_naturality` law. To compose with `g : FamF V W`, reindex
`fiber_map g` along `f`, compose on fibers, then use `W⟨g, f⟩Fam` to
identify the iterated substitution with the composite substitution.
`FamFixedF X` embeds fixed-base maps over the identity of `X`.

## Coherent sections

A [section](../../theories/Instance/Set/Fam/Section.v) chooses a value in
each fiber. `IsSection` requires transport to preserve those values.
`SectionS A` compares sections pointwise. The
[action on sections](../../theories/Instance/Set/Fam/SectionMap.v) uses
one fixed-base operation. For a varying-base map `φ`, use `fiber_map φ`
to compute `φ ▷ s` or `fiber_map_over φ f` to compute `φ ▷[f] s`.

## The equivalence

[FamSlice](../../theories/Instance/Set/Fam/Slice.v) provides both functors:

- `FamSumF X` sends `A` to its total-space projection `SigS X A → X`, and
  sends `φ` to `(x,a) ↦ (x,φ_x a)`. Its map on total spaces reuses the
  existing `fam_total_resp` through `fam_map_to_fam`.
- `SliceFamF X` sends `p : E → X` to `FiberFamS p`. Over `x`, its elements
  are pairs `(e,r)` with `r : p e ≈S x`. A commuting triangle maps the first
  coordinate and composes its triangle witness with `r`.

Both round trips have specified natural isomorphisms:

- `fam_fiber_total_nat_iso`: taking fibers and then their total space
  recovers `E`. The component forgets the fiber index and membership witness;
  its inverse sends `e` to `(p e,(e,refl))`. The inverse equations reuse
  `fiber_total_iso`, whose data is transparent.
- `fam_total_fiber_nat_iso`: taking the total space and then its fibers
  recovers `A`. An element over `x` can have the form `((y,a),r)` with
  `r : y ≈S x`; its image is **`transpS A r a`**, not simply `a`.
  Its inverse inserts `((x,a),refl)`. Naturality uses transport coherence
  and witness independence.

`fam_slice_equiv X` bundles these functors and comparisons. No equality of
family records, functions, or witness data is required.

## Independent fiber lifting

[FamLift](../../theories/Instance/Set/Fam/Lift.v) raises a coherent family's
fiber carriers and equality witnesses independently, keeping its supplied
base setoid. Transport and fiber maps reuse `LiftS` and `lift_resp`.
The source fiber map's auxiliary carrier bound stays independent of the
raised carrier bound. Both orders of base and fiber equality levels are
supported; the wrappers require their source levels to fit the target bounds.

`FamLiftF` lifts family morphisms as well as objects. It retains base maps
and their equality witnesses, with transparent fiber maps and coherence.
`FamLiftBaseN` and `fam_lift_base_iso` compare its base-forgetting functors
by identity components with transparent inverses. This comparison concerns
the base functors; it gives no resizing or equivalence of whole universe-sized
family categories. Chosen model structures are not registered.

## Sizes and substitution

The equivalence explicitly names `X : SetC@{u p}`. In this fixed-size
presentation, fiber carriers also live in `Type@{u}` and their equivalences
in `Type@{p}`. The construction requires `p <= u`: a fiber contains a base
equivalence witness as part of its carrier. The levels need not be equal;
`p < u` is supported. Larger auxiliary universes hold category records and
law witnesses. No resizing or choice is used. If base equality lives above
the chosen carrier universe, a larger presentation of the base is needed
before applying this equivalence.

The general slice construction does not impose that bound on its original
category's morphism equivalence.

Substitution uses the existing total-space pullback: apply
`fam_reindex_pullback (FixedFamC A) f` from
[FamReindex](../../theories/Instance/Set/Fam/Reindex.v). Its square has vertices
`SigS X A[f]S`, `SigS Y A`, `X`, and `Y`, and its universal mediator is already
available. This requires no new choice of pullbacks.

## Slices and the codomain lifts

[Slice.Arrow](../../theories/Cat/Slice/Arrow.v) provides the faithful functor
`SliceArrowF C X : Fct (C /C X) (Arr C)`.
Its object action `A^Arr` retains the domain, base X and projection of A.
`slice_to_square h` has top edge `slice_map h` and bottom edge id.
Conversely, `square_to_slice f H` accepts a square between such objects
with `H : arrow_bottom f ≈ id`; it retains the top edge as a slice map.
The two round trips compare only maps, without comparing H or the triangle witnesses.
This identifies slice maps with squares over the identity. The inclusion into
all of `Arr C` is faithful; fullness is restricted to these vertical squares.
Square equality is written `f ≈Arr g` and compares both edges.

With the same explicitly enabled `HasPullback C`, the source of
`slice_reindex_square f A` computes both as `(A[f]C)^Arr` and as `A^Arr[f]Arr`.
This is the existing `arrow_reindex` from
[Arrow.Fibration](../../theories/Cat/Arrow/Fibration.v), so the square is cartesian
for the codomain functor. No equality of objects or extra pullback choice is added.

The natural transformation `SliceReindexSquareN f` collects these squares:

```text
SliceArrowF C X ∘F SliceReindexF f ⇒ SliceArrowF C Y.
```

Naturality is the second projection law of `slice_reindex_map`.
`slice_reindex_map_cartesian_factor` proves that this reindexed slice map,
viewed as a square over id, is the cartesian factor of the square obtained
by composing the original map with the reindexing square.
The two existing comparison maps satisfy:

```text
q_id(A) ∘Arr slice_to_square (slice_reindex_id A) ≈Arr id

q_(f∘g)(A) ∘Arr slice_to_square A⟨f,g⟩C
  ≈Arr q_f(A) ∘Arr q_g(A[f]C)
```

Here `q_f(A)` denotes `slice_reindex_square f A` in the displayed formulas.
`slice_reindex_id_cartesian_factor` and
`slice_reindex_comp_cartesian_factor` identify those comparisons with the
unique cartesian factors over id. The proofs reuse pullback projection laws
and cartesian uniqueness. Their isomorphism witnesses already exist in the
slice and are preserved by `SliceArrowF`; the slice coherence diagrams below
remain valid after applying that functor.

The bridge preserves independent hom-carrier/equality levels. Six definitions
in the existing [universe regressions](../../tests/Universes.v) check faithfulness,
the natural reindexing squares and the composition-factor comparison in both
size orderings. A temporary Boolean setoid instance checks actual computation
of all three factors, nontrivial triangle witnesses, vertical squares whose
bottom edge is equivalent to but represented differently from id, and chained
`A[f]C^Arr[g]Arr` notation. It also gives a counterexample to unrestricted
fullness of the inclusion. All 21 temporary construction/model assumption checks
report no additional axioms. The fixture and assumption output are kept outside
the compiled sources; no new permanent example module is added.

## Natural substitution comparisons

[Slice.Reindex](../../theories/Cat/Slice/Reindex.v) constructs `SliceReindexF f`
for any category with explicitly enabled chosen pullbacks. Write `A[f]C`
for its object action. Morphisms are universal mediators; `pb_β1`, `pb_β2`
and uniqueness prove their functoriality and independence from triangle
witnesses. `slice_reindex_lift_iso` compares any pullback cone with the chosen
one in the slice. Its inverse is the mediator of the supplied cone.

The natural isomorphisms `slice_reindex_id_nat_iso` and
`slice_reindex_comp_nat_iso` compare identity substitution with pullback along
the identity, and iterated pullback with pullback along a composite. The latter
uses the existing pullback-pasting property. Their family counterparts are
`fam_reindex_id_nat_iso` and `fam_reindex_comp_nat_iso` in `FamFixed`.
The identity comparison points from the identity functor to reindexing;
the composition comparison points from iterated reindexing to the composite.

[FamSliceReindex](../../theories/Instance/Set/Fam/SliceReindex.v) uses the existing
family pullback and `slice_reindex_lift_iso` to construct
`fam_sum_reindex_nat_iso f`:

```text
FamSumF X ∘F FamReindexF f ≅N SliceReindexF f ∘F FamSumF Y.
```

This checks naturality on fiberwise maps, not only objectwise pullbacks.
`fam_sum_reindex_id` states that the sum comparison after the family identity
comparison equals the slice identity comparison. `fam_sum_reindex_comp` states
that the two paths from the sum of an iterated reindexing to the pullback along
the composite agree: either first compare the families and then take the sum
comparison, or take the two sum comparisons and then compare the pullbacks.
Both equations use the slice's underlying-map equivalence.

The chosen `SetCat_HasPullback` explicitly keeps carrier and equality levels
separate, with the same `p <= u` bound. The regression check in
[Universes](../../tests/Universes.v) includes `p < u` for this instance and the
natural sum comparison. Inverse mediators and the identity/pasting universal
properties remain transparent.

The same module constructs `slice_fam_reindex_nat_iso f` in the other direction:

```text
FamReindexF f ∘F SliceFamF Y ≅N SliceFamF X ∘F SliceReindexF f.
```

Over `x`, an element `(a,r : q a ≈S f x)` is sent to the pullback point
`(x,(a,r⁻¹))`, with reflexive membership over `x`. In the inverse direction,
a point `(y,(a,s))` over an equivalent `x` keeps `a` and combines `s⁻¹`
with the image of `y ≈S x` under `f`. The specified inverse remains
computational, and neither direction compares membership proofs.

Two equations connect the sum and fiber comparisons to the existing round trips:

- `slice_fam_reindex_fiber_total`: either compare the sum first and pull back
  the slice round trip, or take the sum of the fiber comparison and then
  apply the slice round trip. Both paths give the same map in the slice.
- `slice_fam_reindex_total_fiber`: start with fibers of the sum of a reindexed
  family. Taking the fiber image of the sum comparison, the inverse fiber
  comparison, and the reindexed family round trip agrees with the direct
  family round trip. This uses transport witness independence.

## Coherent indexed equivalence

Equivalent base maps act by specified natural isomorphisms. For `H : f ≈f g`,
`fam_reindex_equiv_nat_iso H` compares family reindexing along `f` and `g`;
its component `A⟦H⟧Fam` sends `a` to `transpS A (H x) a` over `x`.
For an arbitrary category with chosen pullbacks,
`slice_reindex_equiv_nat_iso H` gives the corresponding slice comparison
`A⟦H⟧C`. Its mediator preserves both pullback coordinates up to `HomEq`.
Both reindexing functors are `Proper` into natural isomorphism.

The `*_reindex_equiv_witness_independent`, `*_reindex_equiv_id` and
`*_reindex_equiv_comp` laws say that these comparisons are independent of
the equivalence witness and preserve identity and composition of equivalences,
up to natural-transformation equivalence. The `*_reindex_comp_equiv` laws
make the substitution composition comparison natural in both base maps.

Write `A⟨f, g⟩Fam` and `A⟨f, g⟩C` for the specified comparisons from
iterated substitution to substitution along the composite. The laws
`fam_reindex_unit_l`, `fam_reindex_unit_r`, `fam_reindex_assoc`, and their
`slice_` counterparts establish both unit diagrams and the associativity
diagram. They explicitly align the final base maps by equivalence: for
example, the two paths for three substitutions are compared after applying
the comparison for `(f ∘ g) ∘ h ≈ f ∘ (g ∘ h)`. Any witness may be used.
The slice proofs follow from pullback uniqueness; the family proofs follow
from transport coherence. No equality of records or witnesses is required.

The family--slice comparisons preserve this entire structure componentwise:

| Structure | Total-space direction | Fiber direction |
| --- | --- | --- |
| Equivalent base maps | `fam_sum_reindex_equiv` | `slice_fam_reindex_equiv` |
| Identity substitution | `fam_sum_reindex_id` | `slice_fam_reindex_id` |
| Composite substitution | `fam_sum_reindex_comp` | `slice_fam_reindex_comp` |

Together with the two round-trip compatibility equations above, these laws
give the chosen indexed equivalence between `FamSCat(-)` and `SetCat/(-)`:
the equivalences in each fiber, the substitution comparisons in both
directions, and the coherent round trips. The presentation uses the existing
functors and natural transformations, with explicit component equations;
no separate general indexed-category interface is needed for this result.

This completes the indexed comparison for the chosen setoid-family model.
The global fibred equivalence via an arrow category, the general Grothendieck
construction, and strictification are separate projects in
[issue #13](https://github.com/Godalin/rocq-cats/issues/13). In particular,
these comparison isomorphisms do not assert the strict substitution laws of
a traditional CwF.
