# Public abbreviation map

This is the maintained identifier map for [issue #38](https://github.com/Godalin/rocq-cats/issues/38).
The first batch starts from `5c2ba4c71882ad4851f1ca6a6aeac8b18486e651`
on `agents/refactor-issue-abbreviation-standards`. On 2026-11-15 the user
authorized naming work on this branch independently of the three mathematical
tracks. Work here is manually directed. On 2026-11-15 the user authorized committing,
pushing and submitting the two completed batches to the existing integrator.
After that handoff, preserve the frozen source and await further instructions.

Batch 4's combined Clos/ClosOp, Exp, remaining Cart and Prof migration is
integrated as `76642d4`: frozen `315dbda` was rebased to `98dec6e`, followed by
the owner's upstream-client compatibility repair. Both sources remain preserved.
Earlier batches were integrated as `0f18829` and `6ec6c06`. The user-authorized
[complete-structure migration](../history/BundledInterfaces.md#complete-category-bundles-first-slice)
now starts separately from this naming baseline; it does not extend the exact
195-entry Batch 4 map or replay its patches.

## Reading and maintenance

The old-name column refers to the batch's starting baseline, and the new-name
column to the local implementation. In particular, old `Fct` means a functor
category; new `Fct` means a functor. Apply the map simultaneously, never as
successive textual replacements. Each implemented row is an exact identifier,
including instance names, projections and reviewed laws. A row does not rename
its source module. There are no compatibility aliases.

For each later batch, add the exact old/new pairs and source links, distinguish
implemented names from candidates, record actual validation, and update current
clients, coqdoc and English guides together. Historical source-pinned audit evidence keeps
its original names; use this document to translate it to the current API.

When a later batch shortens an earlier target again, the earlier row is
updated to the current final name; the later table also records the intermediate
name being replaced. These are migration entries, not compatibility aliases.

## Left modules

Use `LModule R` for a left module over a fixed ring in
[Cats](../../theories/Algebra/Linear/Core.v). Keep `ModuleCat R` for
its category. The independent [Minks example](../../minks/examples/Linear.v)
also uses `LModule` but stores the scalar ring as a second base.

The library, algebra regressions and Minks tests passed, including
checks of the generated projections and independent universe levels.

| Old name | New name | Where |
| --- | --- | --- |
| `LeftModule` | `LModule` | Both |
| `MakeLeftModule` | `MakeLModule` | Both |
| `LeftModule_hasScalarAction` | `LModule_hasScalarAction` | Both |
| `LeftModuleToAbGroup` | `LModuleToAbGroup` | Both |
| `LeftModule_scalars` | `LModule_scalars` | Minks example |
| `LeftModuleOfModuleOn` | `LModuleOfModuleOn` | Minks example |
| `LeftModuleToModuleOn` | `LModuleToModuleOn` | Minks example |
| `VectorSpaceOfLeftModule` | `VectorSpaceOfLModule` | Minks example |
| `VectorSpaceToLeftModule` | `VectorSpaceToLModule` | Minks example |

Laws about a [named construction](HierarchyDevelopment.md#naming-laws-of-a-construction)
preserve its full identifier, including the functor suffix.

| Old name | New name | Source |
| --- | --- | --- |
| `restrict_scalars_faithful` | `RestrictScalarsF_faithful` | [Restriction](../../theories/Algebra/Linear/Restriction.v) |

## Endomorphism conjugation

Use `Conj` and `conj` for conjugation in compound identifiers.
Use `Fam` and `fam` for the groupoid endomorphism family and its
cocycle specialization.
Keep module paths and the distinct term `conjugacy` unchanged.
The standalone `Conj` in [Topos.Conjunction](../../theories/Topos/Conjunction.v)
denotes logical conjunction.

The affected theories and 14 regression modules passed, including
computation and universe checks. A temporary joint import confirmed
that `Conj`, `conj` and `EndMonoidConjF` resolve independently.

| Old name | New name | Source |
| --- | --- | --- |
| `EndMonoidConjugationF` | `EndMonoidConjF` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_map` | `end_monoid_conj_map` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_l` | `end_monoid_conj_l` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_r` | `end_monoid_conj_r` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_equiv` | `end_monoid_conj_equiv` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_id` | `end_monoid_conj_id` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_comp` | `end_monoid_conj_comp` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_unit_iso` | `end_monoid_conj_unit_iso` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_counit_iso` | `end_monoid_conj_counit_iso` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `EndMonoidConjugationUnitN` | `EndMonoidConjUnitN` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `EndMonoidConjugationCounitN` | `EndMonoidConjCounitN` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_id_iso` | `end_monoid_conj_id_iso` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `EndMonoidConjugationIdN` | `EndMonoidConjIdN` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_comp_iso` | `end_monoid_conj_comp_iso` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `EndMonoidConjugationCompN` | `EndMonoidConjCompN` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_eq_iso` | `end_monoid_conj_eq_iso` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `EndMonoidConjugationEqN` | `EndMonoidConjEqN` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `EndMonoidConjugationAssocN` | `EndMonoidConjAssocN` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_assoc_coherence` | `end_monoid_conj_assoc_coherence` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_id_l_coherence` | `end_monoid_conj_id_l_coherence` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_id_r_coherence` | `end_monoid_conj_id_r_coherence` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `EndMonoidConjugationChangeN` | `EndMonoidConjChangeN` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_change_iso` | `end_monoid_conj_change_iso` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_change_id` | `end_monoid_conj_change_id` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_change_comp` | `end_monoid_conj_change_comp` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_monoid_conjugation_change_eq` | `end_monoid_conj_change_eq` | [Monoid](../../theories/Algebra/Monoid/Conjugation.v) |
| `end_group_conjugation_inv` | `end_group_conj_inv` | [Group](../../theories/Algebra/Group/Conjugation.v) |
| `GpdEndMonoidFamilyF` | `GpdEndMonoidFamF` | [Group](../../theories/Algebra/Group/Conjugation.v) |
| `gpd_end_monoid_family_map` | `gpd_end_monoid_fam_map` | [Group](../../theories/Algebra/Group/Conjugation.v) |
| `CocycleAutFamilyF` | `CocycleAutFamF` | [Cocycle](../../theories/Instance/Set/Simplicial/Cocycle/AutomorphismFamily.v) |
| `cocycle_aut_family_map` | `cocycle_aut_fam_map` | [Cocycle](../../theories/Instance/Set/Simplicial/Cocycle/AutomorphismFamily.v) |
| `bool_pair_actual_conjugation_code` | `bool_pair_actual_conj_code` | [Bool](../../theories/Instance/Bool/CocyclePairInvertibleConjugacyCriterion.v) |

## Role-neutral algebra laws

The field `bop` denotes a binary operation. Its unit is `bop_unit` since
`unit` already names Rocq's one-element type. The original laws can be
used directly, for example `rewrite assoc, unit_l`. Both forms of inverse
uniqueness for a selected inverse now use `inv_unique` on the components.

| Old name | New name | Source |
| --- | --- | --- |
| `mul` | `bop` | [Magma/Core](../../theories/Algebra/Magma/Core.v) |
| `mul_proper` | `bop_proper` | [Magma/Core](../../theories/Algebra/Magma/Core.v) |
| `mul_l_resp` | `bop_l_resp` | [Magma/Core](../../theories/Algebra/Magma/Core.v) |
| `mul_r_resp` | `bop_r_resp` | [Magma/Core](../../theories/Algebra/Magma/Core.v) |
| `mul_l_proper` | `bop_l_proper` | [Magma/Core](../../theories/Algebra/Magma/Core.v) |
| `mul_r_proper` | `bop_r_proper` | [Magma/Core](../../theories/Algebra/Magma/Core.v) |
| `mul_comm` | `comm` | [Magma/Commutative](../../theories/Algebra/Magma/Commutative.v) |
| `map_mul` | `map_bop` | [Magma/Morphism](../../theories/Algebra/Magma/Morphism.v) |
| `magma_transport_map_mul` | `magma_transport_map_bop` | [Magma/Transport](../../theories/Algebra/Magma/Transport.v) |
| `mul_assoc` | `assoc` | [Semigroup/Core](../../theories/Algebra/Semigroup/Core.v) |
| `mul_l_comp` | `bop_l_comp` | [Semigroup/Core](../../theories/Algebra/Semigroup/Core.v) |
| `mul_r_comp` | `bop_r_comp` | [Semigroup/Core](../../theories/Algebra/Semigroup/Core.v) |
| `mul_lr_comm` | `bop_lr_comm` | [Semigroup/Core](../../theories/Algebra/Semigroup/Core.v) |
| `mul_interchange` | `interchange` | [Semigroup/Core](../../theories/Algebra/Semigroup/Core.v) |
| `mul_unit` | `bop_unit` | [Monoid/Core](../../theories/Algebra/Monoid/Core.v) |
| `mul_unit_l` | `unit_l` | [Monoid/Core](../../theories/Algebra/Monoid/Core.v) |
| `mul_unit_r` | `unit_r` | [Monoid/Core](../../theories/Algebra/Monoid/Core.v) |
| `mul_inv_unique` | `bop_inv_unique` | [Monoid/Core](../../theories/Algebra/Monoid/Core.v) |
| `map_one` | `map_unit` | [Monoid/Morphism](../../theories/Algebra/Monoid/Morphism.v) |
| `mul_inv_l` | `inv_l` | [Group/Core](../../theories/Algebra/Group/Core.v) |
| `mul_inv_r` | `inv_r` | [Group/Core](../../theories/Algebra/Group/Core.v) |
| `inv_mul` | `inv_bop` | [Group/Core](../../theories/Algebra/Group/Core.v) |
| `inv_ext_unique` | `inv_unique` | [Group/Core](../../theories/Algebra/Group/Core.v) |
| `inv_mul_comm` | `inv_bop_comm` | [Group/Abelian](../../theories/Algebra/Group/Abelian.v) |
| `mul_cancel_l` | `cancel_l` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_cancel_r` | `cancel_r` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_l_solution` | `bop_l_solution` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_r_solution` | `bop_r_solution` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `GroupMulLSolution` | `GroupBopLSolution` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `GroupMulRSolution` | `GroupBopRSolution` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_l_solve_resp` | `bop_l_solve_resp` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_r_solve_resp` | `bop_r_solve_resp` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_l_solve_proper` | `bop_l_solve_proper` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_r_solve_proper` | `bop_r_solve_proper` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_l_solve_β` | `bop_l_solve_β` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_l_solve_η` | `bop_l_solve_η` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_r_solve_β` | `bop_r_solve_β` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |
| `mul_r_solve_η` | `bop_r_solve_η` | [Group/Equation](../../theories/Algebra/Group/Equation.v) |

## Ring laws by operation

[Ring.Core](../../theories/Algebra/Ring/Core.v) binds the notation to
the stored components. Apply the original laws directly to either
operation. The [ring regressions](../../tests/algebra/Ring.v) check
mixed rewrites, competing choices and missing witnesses.

| Old name | New name |
| --- | --- |
| `add_assoc` | `assoc` |
| `add_comm` | `comm` |
| `add_zero_l` | `unit_l` |
| `add_zero_r` | `unit_r` |
| `add_neg_l` | `inv_l` |
| `add_neg_r` | `inv_r` |
| `neg_neg` | `inv_inv` |
| `neg_unique` | `inv_unique` |
| `add_cancel_l` | `cancel_l` |

## Algebra component projections

The component keys stay unchanged. Explicit selections use the
[default Rocq projections](HierarchyDevelopment.md#components-and-shared-choices).

| Previous projection | Current projection | Source |
| --- | --- | --- |
| `hasMagma` | `Magma_hasMagma` | [Algebra.Magma.Core](../../theories/Algebra/Magma/Core.v) |
| `isSemigroup` | `Semigroup_isSemigroup` | [Algebra.Semigroup.Core](../../theories/Algebra/Semigroup/Core.v) |
| `hasUnit` | `Monoid_hasUnit` | [Algebra.Monoid.Core](../../theories/Algebra/Monoid/Core.v) |
| `hasInv` | `Group_hasInv` | [Algebra.Group.Core](../../theories/Algebra/Group/Core.v) |
| `hasScalarAction` | `LModule_hasScalarAction` | [Algebra.Linear.Core](../../theories/Algebra/Linear/Core.v) |

Both `@check-library` and `@check-tests` passed locally. A separate
Rocq check confirmed that `Rng_hasMul A` and `Magma_hasMagma A` agree
by conversion for every `A : Rng`.

## Default projections across Cats

The following declarations now use the default `Struct_key` projection.
The key in a Minks declaration keeps its spelling. For an explicitly
selected field, use the projection of its declaring structure. For example,
`hasTerminal` has three different projections on `CartCat`, `RegularCat`
and `CwF`. Existing key renames and intentionally distinct projection
names are unchanged.

| Previous projection | Current projection | Source |
| --- | --- | --- |
| `hasApplicativeAp` | `ApplicativeAp_hasApplicativeAp` | [Cat.Applicative.Application](../../theories/Cat/Applicative/Application.v) |
| `hasApplicative` | `Applicative_hasApplicative` | [Cat.Applicative.Core](../../theories/Cat/Applicative/Core.v) |
| `hasApplicativeOps` | `ApplicativeOps_hasApplicativeOps` | [Cat.Applicative.Operations](../../theories/Cat/Applicative/Operations.v) |
| `arrowSides` | `ArrowHom_arrowSides` | [Cat.Arrow.Core](../../theories/Cat/Arrow/Core.v) |
| `isArrowHom` | `ArrowHom_isArrowHom` | [Cat.Arrow.Core](../../theories/Cat/Arrow/Core.v) |
| `hasExponential` | `CCC_hasExponential` | [Cat.CCC.Core](../../theories/Cat/CCC/Core.v) |
| `hasTerminal` | `CartCat_hasTerminal` | [Cat.Cartesian.Core](../../theories/Cat/Cartesian/Core.v) |
| `hasProduct` | `CartCat_hasProduct` | [Cat.Cartesian.Core](../../theories/Cat/Cartesian/Core.v) |
| `commaSides` | `CommaHom_commaSides` | [Cat.Comma.Core](../../theories/Cat/Comma/Core.v) |
| `isCommaHom` | `CommaHom_isCommaHom` | [Cat.Comma.Core](../../theories/Cat/Comma/Core.v) |
| `hasDisplayProjection` | `Comprehension_hasDisplayProjection` | [Cat.Comprehension](../../theories/Cat/Comprehension.v) |
| `hasArrowApply` | `ArrowApply_hasArrowApply` | [Cat.Computational.Arrow.Apply](../../theories/Cat/Computational/Arrow/Apply.v) |
| `hasArrow` | `Arrow_hasArrow` | [Cat.Computational.Arrow.Core](../../theories/Cat/Computational/Arrow/Core.v) |
| `hasCat` | `Cat_hasCat` | [Cat.Core](../../theories/Cat/Core.v) |
| `isWedge` | `Wedge_isWedge` | [Cat.End.Wedge](../../theories/Cat/End/Wedge.v) |
| `hasFct` | `Fct_hasFct` | [Cat.Functor.Core](../../theories/Cat/Functor/Core.v) |
| `isEqF` | `EqFct_isEqF` | [Cat.Functor.ObjectEquality](../../theories/Cat/Functor/ObjectEquality.v) |
| `isGpd` | `Gpd_isGpd` | [Cat.Groupoid.Core](../../theories/Cat/Groupoid/Core.v) |
| `isHomotopy` | `Homotopy_isHomotopy` | [Cat.Homotopy.Core](../../theories/Cat/Homotopy/Core.v) |
| `hasMonad` | `Monad_hasMonad` | [Cat.Monad.Core](../../theories/Cat/Monad/Core.v) |
| `hasStrength` | `StrongMonad_hasStrength` | [Cat.Monad.Strength](../../theories/Cat/Monad/Strength.v) |
| `hasBinoidal` | `BinoidalCat_hasBinoidal` | [Cat.Monoidal.Binoidal](../../theories/Cat/Monoidal/Binoidal.v) |
| `hasLaxMonoidalF` | `LaxMonoidalFct_hasLaxMonoidalF` | [Cat.Monoidal.Functor](../../theories/Cat/Monoidal/Functor.v) |
| `hasGroupObj` | `GroupObj_hasGroupObj` | [Cat.Monoidal.Group](../../theories/Cat/Monoidal/Group.v) |
| `hasMonoidObj` | `MonoidObj_hasMonoidObj` | [Cat.Monoidal.Monoid](../../theories/Cat/Monoidal/Monoid.v) |
| `isMono` | `Mono_isMono` | [Cat.Morphism](../../theories/Cat/Morphism.v) |
| `hasInclusion` | `Sub_hasInclusion` | [Cat.Morphism](../../theories/Cat/Morphism.v) |
| `hasComponents` | `Components_hasComponents` | [Cat.Natural](../../theories/Cat/Natural.v) |
| `isNatural` | `Nat_isNatural` | [Cat.Natural](../../theories/Cat/Natural.v) |
| `hasObEq` | `EqCat_hasObEq` | [Cat.ObjectEquality](../../theories/Cat/ObjectEquality.v) |
| `hasSoleObj` | `OneObj_hasSoleObj` | [Cat.OneObject](../../theories/Cat/OneObject.v) |
| `isElementMap` | `ElementMap_isElementMap` | [Cat.Presheaf.Elements](../../theories/Cat/Presheaf/Elements.v) |
| `hasKripkeApply` | `KripkeFunction_hasKripkeApply` | [Cat.Presheaf.Kripke](../../theories/Cat/Presheaf/Kripke.v) |
| `isKripkeFunction` | `KripkeFunction_isKripkeFunction` | [Cat.Presheaf.Kripke](../../theories/Cat/Presheaf/Kripke.v) |
| `isSieveMatching` | `SieveMatching_isSieveMatching` | [Cat.Presheaf.Sieve.Matching](../../theories/Cat/Presheaf/Sieve/Matching.v) |
| `hasPromonadOps` | `PromonadOps_hasPromonadOps` | [Cat.Profunctor.Promonad.Core](../../theories/Cat/Profunctor/Promonad/Core.v) |
| `hasProfStrength` | `StrongProf_hasProfStrength` | [Cat.Profunctor.Strength](../../theories/Cat/Profunctor/Strength.v) |
| `hasTerminal` | `RegularCat_hasTerminal` | [Cat.Regular](../../theories/Cat/Regular.v) |
| `hasPullback` | `RegularCat_hasPullback` | [Cat.Regular](../../theories/Cat/Regular.v) |
| `hasRegularFactorization` | `RegularCat_hasRegularFactorization` | [Cat.Regular](../../theories/Cat/Regular.v) |
| `isRegularEpiPullbackStable` | `RegularCat_isRegularEpiPullbackStable` | [Cat.Regular](../../theories/Cat/Regular.v) |
| `isSliceHom` | `SliceHom_isSliceHom` | [Cat.Slice.Core](../../theories/Cat/Slice/Core.v) |
| `isThin` | `ThinCat_isThin` | [Cat.Thin](../../theories/Cat/Thin.v) |
| `isSkeletal` | `SkeletalCat_isSkeletal` | [Cat.Thin](../../theories/Cat/Thin.v) |
| `hasTerminal` | `CwF_hasTerminal` | [DTT.CwF](../../theories/DTT/CwF.v) |
| `hasContextExtension` | `CwF_hasContextExtension` | [DTT.CwF](../../theories/DTT/CwF.v) |
| `hasEdge` | `Graph_hasEdge` | [Graph.Core](../../theories/Graph/Core.v) |
| `hasEdgeMap` | `GraphMap_hasEdgeMap` | [Graph.Morphism](../../theories/Graph/Morphism.v) |
| `hasAutomaton` | `Automaton_hasAutomaton` | [Instance.Set.Automaton](../../theories/Instance/Set/Automaton.v) |
| `hasFamily` | `FamC_hasFamily` | [Instance.Set.Fam.Cat](../../theories/Instance/Set/Fam/Cat.v) |
| `hasFiberMap` | `FamF_hasFiberMap` | [Instance.Set.Fam.Cat](../../theories/Instance/Set/Fam/Cat.v) |
| `hasTransport` | `FamS_hasTransport` | [Instance.Set.Fam.Core](../../theories/Instance/Set/Fam/Core.v) |
| `isFamMap` | `FamMap_isFamMap` | [Instance.Set.Fam.Fixed](../../theories/Instance/Set/Fam/Fixed.v) |
| `isSection` | `SectionS_resp_isSection` | [Instance.Set.Fam.Section](../../theories/Instance/Set/Fam/Section.v) |
| `hasHorn2Presentation` | `Horn2Presentation_hasHorn2Presentation` | [Instance.Set.Simplicial.Vertex.Filling](../../theories/Instance/Set/Simplicial/Vertex/Filling.v) |
| `hasVtxAction` | `VtxPresentation_hasVtxAction` | [Instance.Set.Vertex.Category](../../theories/Instance/Set/Vertex/Category.v) |
| `isVtxFct` | `VtxFct_isVtxFct` | [Instance.Set.Vertex.Functor](../../theories/Instance/Set/Vertex/Functor.v) |
| `hasAMeet` | `CompleteMeetSemilattice_hasAMeet` | [Order.Complete](../../theories/Order/Complete.v) |
| `hasAJoin` | `CompleteJoinSemilattice_hasAJoin` | [Order.Complete](../../theories/Order/Complete.v) |
| `hasOrder` | `Preorder_hasOrder` | [Order.Core](../../theories/Order/Core.v) |
| `isPreorder` | `Preorder_isPreorder` | [Order.Core](../../theories/Order/Core.v) |
| `isPoset` | `Poset_isPoset` | [Order.Core](../../theories/Order/Core.v) |
| `hasImplication` | `HeytingAlgebra_hasImplication` | [Order.Heyting](../../theories/Order/Heyting.v) |
| `isBooleanAlgebra` | `BooleanAlgebra_isBooleanAlgebra` | [Order.Heyting](../../theories/Order/Heyting.v) |
| `hasMeet` | `MeetSemilattice_hasMeet` | [Order.Lattice](../../theories/Order/Lattice.v) |
| `hasJoin` | `JoinSemilattice_hasJoin` | [Order.Lattice](../../theories/Order/Lattice.v) |
| `hasTop` | `LatticeWithTop_hasTop` | [Order.Lattice](../../theories/Order/Lattice.v) |
| `hasBottom` | `LatticeWithBottom_hasBottom` | [Order.Lattice](../../theories/Order/Lattice.v) |
| `isDistributiveLattice` | `DistributiveLattice_isDistributiveLattice` | [Order.Lattice](../../theories/Order/Lattice.v) |
| `isClos` | `Clos_isClos` | [Set.Closure.Core](../../theories/Set/Closure/Core.v) |
| `hasEquiv` | `SetC_hasEquiv` | [Set.Core](../../theories/Set/Core.v) |
| `hasResp` | `FunS_resp_hasResp` | [Set.Morphism](../../theories/Set/Morphism.v) |
| `hasPoint` | `PointedSetC_hasPoint` | [Set.Pointed](../../theories/Set/Pointed.v) |
| `hasPullback` | `Topos_hasPullback` | [Topos.Core](../../theories/Topos/Core.v) |
| `hasSubObjClassifier` | `Topos_hasSubObjClassifier` | [Topos.Core](../../theories/Topos/Core.v) |
| `hasInitial` | `ETCS_hasInitial` | [Topos.ETCS](../../theories/Topos/ETCS.v) |
| `isWellPointed` | `ETCS_isWellPointed` | [Topos.ETCS](../../theories/Topos/ETCS.v) |
| `hasAxiomChoice` | `ETCS_hasAxiomChoice` | [Topos.ETCS](../../theories/Topos/ETCS.v) |
| `hasNaturalNumbersObj` | `ETCS_hasNaturalNumbersObj` | [Topos.ETCS](../../theories/Topos/ETCS.v) |

The migration passed `@check-library` and `@check-tests` with Rocq 9.3.0.
The rebuilt `.glob` indexes confirmed all 79 projections and 638 references
in the library and tests, with no references to the previous projections.

## Algebra component witnesses

Use `Inv` for the inverse component, its laws and its projections.
Name each witness after the structure it extends. For example,
`EndMagma_HasUnit` supplies the unit of the endomorphism magma,
while `EndMonoid` packs the result.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `HasInverse` | `HasInv` | [Algebra.Group.Core](../../theories/Algebra/Group/Core.v) |
| `IsInverse` | `IsInv` | [Algebra.Group.Core](../../theories/Algebra/Group/Core.v) |
| `hasInverse` | `Group_hasInv` | [Algebra.Group.Core](../../theories/Algebra/Group/Core.v) |
| `isInverse` | `isInv` | [Algebra.Group.Core](../../theories/Algebra/Group/Core.v) |
| `Build_HasInverse` | `Build_HasInv` | [Algebra.Group.Core](../../theories/Algebra/Group/Core.v) |
| `Build_IsInverse` | `Build_IsInv` | [Algebra.Group.Core](../../theories/Algebra/Group/Core.v) |
| `AbGroup_hasInverse` | `AbGroup_hasInv` | [Algebra.Group.Abelian](../../theories/Algebra/Group/Abelian.v) |
| `HasAbGroup_hasInverse` | `HasAbGroup_hasInv` | [Algebra.Group.Abelian](../../theories/Algebra/Group/Abelian.v) |
| `EndHasUnit` | `EndMagma_HasUnit` | [Algebra.Monoid.Category](../../theories/Algebra/Monoid/Category.v) |
| `EndHasInverse` | `EndMonoid_HasInv` | [Algebra.Group.Category](../../theories/Algebra/Group/Category.v) |
| `HasMonoidTransport` | `SemigroupTransport_HasUnit` | [Algebra.Monoid.Transport](../../theories/Algebra/Monoid/Transport.v) |
| `HasGroupTransport` | `MonoidTransport_HasInv` | [Algebra.Group.Transport](../../theories/Algebra/Group/Transport.v) |
| `PointwiseAddition` | `InducedS_HasAbGroup` | [Algebra.Group.Morphism](../../theories/Algebra/Group/Morphism.v) |
| `AddMapsAddition` | `AbGroupHom_HasAbGroup` | [Algebra.Group.Preadditive](../../theories/Algebra/Group/Preadditive.v) |
| `LinearMapsAddition` | `LinearHom_HasAbGroup` | [Algebra.Linear.Additive](../../theories/Algebra/Linear/Additive.v) |
| `BoolS_HasInverse` | `BoolS_HasInv` | [Instance.Bool.Group](../../theories/Instance/Bool/Group.v) |

`inv_unique` and `end_group_conj_inv` infer the inverse
components. Use `@` to choose distinct witnesses explicitly.
[GroupExtensions](../../tests/algebra/GroupExtensions.v) checks that
`B(G)` uses the inverse stored in `G`, including its law witnesses.
[Linear](../../tests/algebra/Linear.v) checks the pointwise additions
and the componentwise product against the categorical operations.
The local `@check-library` and `@check-tests` builds passed with Rocq
9.3.0, including the independent nonzero-group universe levels in
[Ring](../../tests/algebra/Ring.v).

## Categories of structures

Use `XCat` for the category whose objects are structures of kind `X`.
Keep parameters that fix the ambient structure, as in `ModuleCat R`.
Use `XObjCat C` for internal `X` objects in `C`. Name the construction
on an individual structure separately. For example, `MonoidOneObjCat M`
is the one-object category of `M`, also written `B(M)`. Similarly,
`PreorderThinCat R` takes a relation and `OrderCat P` takes a bundled
preorder. Both produce thin categories.

The source column disambiguates the two former uses of `MonoidCat`.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `Monoids` | `MonoidCat` | [Algebra.Monoid.Category](../../theories/Algebra/Monoid/Category.v) |
| `MonoidCat` | `MonoidOneObjCat` | [Algebra.Monoid.Category](../../theories/Algebra/Monoid/Category.v) |
| `MonoidCat_IsGpd` | `MonoidOneObjCat_IsGpd` | [Algebra.Group.Category](../../theories/Algebra/Group/Category.v) |
| `MonoidCat` | `MonoidObjCat` | [Cat.Monoidal.Monoid](../../theories/Cat/Monoidal/Monoid.v) |
| `MonoidForgetF` | `MonoidObjForgetF` | [Cat.Monoidal.Monoid](../../theories/Cat/Monoidal/Monoid.v) |
| `monoid_forget_faithful` | `monoid_obj_forget_faithful` | [Cat.Monoidal.Monoid](../../theories/Cat/Monoidal/Monoid.v) |
| `MonoidsForgetF` | `MonoidForgetF` | [Algebra.Monoid.Category](../../theories/Algebra/Monoid/Category.v) |
| `MonoidsForgetF_HasFreeObj` | `MonoidForgetF_HasFreeObj` | [Instance.Set.Word](../../theories/Instance/Set/Word.v) |
| `Groups` | `GroupCat` | [Algebra.Group.Category](../../theories/Algebra/Group/Category.v) |
| `GroupCat` | `GroupObjCat` | [Cat.Monoidal.Group](../../theories/Cat/Monoidal/Group.v) |
| `AbGroups` | `AbGroupCat` | [Algebra.Group.Category](../../theories/Algebra/Group/Category.v) |
| `AbGroups_HasHomAddition` | `AbGroupCat_HasHomAddition` | [Algebra.Group.Preadditive](../../theories/Algebra/Group/Preadditive.v) |
| `AbGroups_IsBilinear` | `AbGroupCat_IsBilinear` | [Algebra.Group.Preadditive](../../theories/Algebra/Group/Preadditive.v) |
| `Rings` | `RingCat` | [Algebra.Ring.Category](../../theories/Algebra/Ring/Category.v) |
| `OneObjPreadditives` | `OneObjPreadditiveCat` | [Algebra.Ring.Preadditive](../../theories/Algebra/Ring/Preadditive.v) |
| `Modules` | `ModuleCat` | [Algebra.Linear.Category](../../theories/Algebra/Linear/Category.v) |
| `VectorSpaces` | `VectorSpaceCat` | [Algebra.Linear.Category](../../theories/Algebra/Linear/Category.v) |
| `Modules_HasHomAddition` | `ModuleCat_HasHomAddition` | [Algebra.Linear.Additive](../../theories/Algebra/Linear/Additive.v) |
| `Modules_IsBilinear` | `ModuleCat_IsBilinear` | [Algebra.Linear.Additive](../../theories/Algebra/Linear/Additive.v) |
| `Modules_HasProduct` | `ModuleCat_HasProduct` | [Algebra.Linear.Product](../../theories/Algebra/Linear/Product.v) |
| `Representations` | `RepresentationCat` | [Algebra.Linear.Presentation](../../theories/Algebra/Linear/Presentation.v) |
| `Preorders` | `PreorderCat` | [Order.Category](../../theories/Order/Category.v) |
| `Posets` | `PosetCat` | [Order.Category](../../theories/Order/Category.v) |
| `PreorderCat` | `PreorderThinCat` | [Cat.Preorder](../../theories/Cat/Preorder.v) |
| `PreorderCatAt` | `PreorderThinCatAt` | [Cat.Preorder](../../theories/Cat/Preorder.v) |
| `PreorderCat_IsGpd` | `PreorderThinCat_IsGpd` | [Cat.Groupoid.Preorder](../../theories/Cat/Groupoid/Preorder.v) |
| `PreorderCatAt_IsThin` | `PreorderThinCatAt_IsThin` | [Order.Presentation](../../theories/Order/Presentation.v) |
| `SkeletalThinCats` | `SkeletalThinCatCat` | [Cat.Thin](../../theories/Cat/Thin.v) |

The local migration passed `@check-library` and `@check-tests` on Rocq
9.3.0. The three code blocks in the [monoid guide](../theory/Monoids.md)
also compiled independently. A combined import checked the two monoid
forgetful functors and their group counterparts with explicit endpoints.

## Structured-category universes

The complete structures now name both their object kind and their result
kind. `GpdCat : Cat` has groupoids and ordinary functors;
`GpdGpd : Gpd` retains equivalences. `CartCatCat : Cat` is the underlying
category of cartesian categories; `CartCatCartCat : CartCat` packages its
chosen finite products. The checked examples form right-associated chains
with fresh universe instances, immediately below their constructions.
Module paths are unchanged; there are no compatibility aliases.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `CartUniverse` | `CartCatCartCat` | [Cat.Cartesian.Category](../../theories/Cat/Cartesian/Category.v) |
| `GpdUniverse` | `GpdGpd` | [Cat.Groupoid.Category](../../theories/Cat/Groupoid/Category.v) |
| `CartUniv` | `CartCatCartCat` | [Cat.Cartesian.Category](../../theories/Cat/Cartesian/Category.v) |
| `GpdUniv` | `GpdGpd` | [Cat.Groupoid.Category](../../theories/Cat/Groupoid/Category.v) |

All four category modules and the `CCCCategory` and `StructureUniverses`
regressions pass targeted builds. Each construction's `Check` now contains
four category occurrences, using right-associated annotations at fresh
universe instances.

## Stem policy

The stems below follow the naming discussion in #38. Only the exact rows in
the implemented batch have migrated; the remaining families are tracked below.

| Term | Stem | Boundary |
| --- | --- | --- |
| Category | `Cat` | Keep existing complete structures until individually reviewed |
| Functor | `Fct` | `F` remains the construction suffix |
| Functor category | `FctCat` | Distinct from the functor type |
| Natural transformation and isomorphism | `Nat`, `NatIso` | Retain suffix `N` |
| Comparison | `cmp` | Reviewed exponential-comparison identifiers; module paths and prose stay unchanged |
| Universe | `Univ` | Generic term; complete structure names specify object and result kinds |
| Inverse | `Inv`, `inv` | Use `QuasiInv` and `quasi_inv` for quasi-inverses. Keep mathematical prose and module paths unchanged. |
| Adjunction | `Adj` | Retain notation `⊣` |
| Cartesian | `Cart` | Retain the complete `CartesianCat` hierarchy |
| Diagonal | `Diag` | Keep the existing diagonal notation |
| Generator and generators | `Gen` | Singular and plural use the same stem |
| Object and objects | `Obj` | Singular and plural use the same stem; preserve kind suffixes |
| Limit and colimit | `Lim`, `Colim` | Keep `HasLimit`, `HasColimit` |
| Presheaf | `Psh` | Existing category name stays |
| Vertex | `Vtx` | Public declarations and fields use this stem; module paths stay unchanged |
| Closure | `Clos` | Generic operators and raw relations; do not conflate with Closed |
| Packaged relation-closure operator | `*ClosOp` | Includes fiberwise, compatible and congruence operators; raw relations use `*Clos` |
| Exponential constructions | `Exp` | Retain `HasExponential` and descriptive helpers |
| Profunctors | `Prof`, `prof_` | Includes reviewed public operations, laws, fields and scope; retain module paths |
| Subobject | `SubObj` | A setoid of subobjects needs `S` |
| Groupoid | `Gpd` | No change to `IsGroupoid C` in this batch |
| Monoid, monoidal, monad | `Monoid`, `Monoidal`, `Monad` | Keep complete stems |

## Cartesian functor components

`CartFct` now exports `IsCartF` over its underlying functor. Use
`IsCartF F` for inferred choices or `@IsCartF C D TC PC F` for named ones.
The relative interface splits into `PreservesTerminal` and `PreservesProduct`.

| Previous use | Current use | Source |
| --- | --- | --- |
| `isCartF F` on a cartesian functor | `CartFctToIsCartF F` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `MakeCartFct F H` | `CartFctOfIsCartF F H` or `MakeCartFct F HT HP` for separate witnesses | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `IsCCCF_isCartF H` | `IsCCCF_preservesTerminal H` and `IsCCCF_preservesProduct H`, or infer `IsCartF` from both | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `TermSyntaxIsCartF` | `TermSyntax_IsCartF` | [STLC/TermCartesianEmbedding.v](../../theories/STLC/TermCartesianEmbedding.v) |

The library and tests passed `@check-library @check-tests`, including
[reassembly](../../tests/Interfaces.v), [product-only comparison](../../tests/category/ProductPreservation.v)
and [independent universe bounds](../../tests/category/CCCCategory.v).

## Equivalence transport

Name a witness for a fixed subject `<subject>_<Class>`, including a relative
interface assembled by a `Definition`. Keep the class name intact, as in
`QuasiInv_HasLimitsOfShape`. A packed result uses the construction name
`QuasiInvCCC`. See [the interface guide](HierarchyDevelopment.md#build-models-and-derived-structures-component-first)
for the distinction between naming and registration.

The new relative views are `QuasiInv_HasCart`, `Equivalence_HasCart`,
`QuasiInv_HasCC` and `Equivalence_HasCC`. The following table maps the
existing declarations.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `quasi_inverse_faithful` | `quasi_inv_faithful` | [Cat/Equivalence/Core.v](../../theories/Cat/Equivalence/Core.v) |
| `quasi_inverse_full` | `quasi_inv_full` | [Cat/Equivalence/Core.v](../../theories/Cat/Equivalence/Core.v) |
| `quasi_inverse_fully_faithful` | `quasi_inv_fully_faithful` | [Cat/Equivalence/Core.v](../../theories/Cat/Equivalence/Core.v) |
| `quasi_inverse_essentially_surjective` | `quasi_inv_essentially_surjective` | [Cat/Equivalence/Core.v](../../theories/Cat/Equivalence/Core.v) |
| `equivalence_inverse_fully_faithful` | `equivalence_inv_fully_faithful` | [Cat/Equivalence/Core.v](../../theories/Cat/Equivalence/Core.v) |
| `QuasiInverseAdj` | `QuasiInvAdj` | [Cat/Equivalence/Adjunction.v](../../theories/Cat/Equivalence/Adjunction.v) |
| `EquivalenceInverseAdj` | `EquivalenceInvAdj` | [Cat/Equivalence/Adjunction.v](../../theories/Cat/Equivalence/Adjunction.v) |
| `quasi_inverse_preserves_limit` | `quasi_inv_preserves_limit` | [Cat/Limit/Equivalence.v](../../theories/Cat/Limit/Equivalence.v) |
| `QuasiInverseDiagramN` | `QuasiInvDiagramN` | [Cat/Limit/Equivalence.v](../../theories/Cat/Limit/Equivalence.v) |
| `quasi_inverse_diagram_iso` | `quasi_inv_diagram_iso` | [Cat/Limit/Equivalence.v](../../theories/Cat/Limit/Equivalence.v) |
| `QuasiInverseLimit` | `QuasiInv_HasLimit` | [Cat/Limit/Equivalence.v](../../theories/Cat/Limit/Equivalence.v) |
| `QuasiInverseLimits` | `QuasiInv_HasLimitsOfShape` | [Cat/Limit/Equivalence.v](../../theories/Cat/Limit/Equivalence.v) |
| `EquivalenceLimits` | `Equivalence_HasLimitsOfShape` | [Cat/Limit/Equivalence.v](../../theories/Cat/Limit/Equivalence.v) |
| `QuasiInverseHasTerminal` | `QuasiInv_HasTerminal` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `QuasiInverseHasProduct` | `QuasiInv_HasProduct` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `quasi_inverse_product_π1` | `quasi_inv_product_π1` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `quasi_inverse_product_π2` | `quasi_inv_product_π2` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `QuasiInverseIsCartF` | `QuasiInv_IsCartF` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `QuasiInverseCartF` | `QuasiInvCartF` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `EquivalenceHasTerminal` | `Equivalence_HasTerminal` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `EquivalenceHasProduct` | `Equivalence_HasProduct` | [Cat/Equivalence/Cartesian.v](../../theories/Cat/Equivalence/Cartesian.v) |
| `QuasiInverseExp` | `QuasiInvExp` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `quasi_inverse_eval` | `quasi_inv_eval` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `quasi_inverse_eval_fmap` | `quasi_inv_eval_fmap` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `quasi_inverse_eval_image` | `quasi_inv_eval_image` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `quasi_inverse_exponential_universal` | `quasi_inv_exponential_universal` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `QuasiInverseHasExponential` | `QuasiInv_HasExponential` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `QuasiInverseCCC` | `QuasiInvCCC` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `FullyFaithfulIsCCCF` | `FullyFaithful_IsCCCF` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `QuasiInverseIsCCCF` | `QuasiInv_IsCCCF` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `QuasiInverseCCCF` | `QuasiInvCCCF` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |
| `EquivalenceInverseCCCF` | `EquivalenceInvCCCF` | [Cat/Equivalence/CCC.v](../../theories/Cat/Equivalence/CCC.v) |

The library and regression suite passed `@check-library @check-tests`.
[CCCTransport](../../tests/category/CCCTransport.v) checks selected
witnesses, independent universes and computation through the new interfaces.

## Batch 1: implemented locally

All rows below are implemented; the delivery checkpoint includes both batches.
The batch covers 69 exact identifiers. The functor-category clients migrate
with the functor type to avoid capturing their old `Fct` references. Related
cartesian preservation names and limit-functor names are included so the
renamed bundles and adjunctions have consistent direct clients.

### Functor interfaces

| Old | New | Source |
| --- | --- | --- |
| `Functor` | `Fct` | [Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `Fct` | `FctCat` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `FunctorS` | `FctS` | [Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `FunctorPresheaf` | `FctPsh` | [Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `FunctorPresheafN` | `FctPshN` | [Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `FunctorPresheafF` | `FctPshF` | [Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `FreeFunctor` | `FreeFct` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `FreeFunctorChoiceN` | `FreeFctChoiceN` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `CartesianFunctor` | `CartFct` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CartesianFunctorFromPreservation` | `CartFctOfIsCartF` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CCCFunctor` | `CCCFct` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `CCCFunctorFromPreservation` | `CCCFctOfIsCCCF` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `CCCFunctor_IsCCCF` | `CCCFctToIsCCCF` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `LaxMonoidalFunctor` | `LaxMonoidalFct` | [Cat/Monoidal/Functor.v](../../theories/Cat/Monoidal/Functor.v) |
| `IdF_LaxMonoidalFunctor` | `IdLaxMonoidalF` | [Cat/Monoidal/Functor.v](../../theories/Cat/Monoidal/Functor.v) |
| `ConstF_LaxMonoidalFunctor` | `ConstLaxMonoidalF` | [Cat/Monoidal/Constant.v](../../theories/Cat/Monoidal/Constant.v) |
| `VertexFunctor` | `VtxFct` | [Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `VertexFunctorEq` | `VtxFctEq` | [Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `VertexFunctorEq_Equivalence` | `VtxFctEq_Equivalence` | [Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `VertexFunctorS` | `VtxFctS` | [Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |

### Functor-category clients

| Old | New | Source |
| --- | --- | --- |
| `Fct_HasTerminal` | `FctCat_HasTerminal` | [Cat/Functor/FiniteProducts.v](../../theories/Cat/Functor/FiniteProducts.v) |
| `Fct_HasProduct` | `FctCat_HasProduct` | [Cat/Functor/FiniteProducts.v](../../theories/Cat/Functor/FiniteProducts.v) |
| `Fct_IsGroupoid` | `FctCat_IsGroupoid` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `OpFctF` | `OpFctCatF` | [Cat/Natural.v](../../theories/Cat/Natural.v) |

### Cartesian functor preservation

| Old | New | Source |
| --- | --- | --- |
| `IsCartesianF` | `IsCartF` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `IdF_IsCartesianF` | `IdF_IsCartF` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CompF_IsCartesianF` | `CompF_IsCartF` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CartesianF` | `CartFctToFct` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `IdCartesianF` | `IdCartF` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CompCartesianF` | `CompCartF` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `cartesian_isCartesianF` | `CartFctToIsCartF` | [Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `isCartesianF` | `IsCCCF_preservesTerminal`, `IsCCCF_preservesProduct` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `TypeInterpretF_IsCartesianF` | `TypeInterpretF_IsCartF` | [STLC/TypeInterpretation.v](../../theories/STLC/TypeInterpretation.v) |
| `VertexNerveF_IsCartesianF` | `VtxNerveF_IsCartF` | [Instance/Set/Simplicial/Vertex/Cartesian.v](../../theories/Instance/Set/Simplicial/Vertex/Cartesian.v) |
| `ExponentialF_IsCartesianF` | `ExpF_IsCartF` | [Cat/Limit/Exponential.v](../../theories/Cat/Limit/Exponential.v) |

### Adjunctions and induced constructions

| Old | New | Source |
| --- | --- | --- |
| `Adjunction` | `Adj` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `AdjunctionFromHom` | `AdjFromHom` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `OpAdjunction` | `OpAdj` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `IdAdjunction` | `IdAdj` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `CompAdjunction` | `CompAdj` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `AdjunctionMonad` | `AdjMonad` | [Cat/Monad/Adjunction.v](../../theories/Cat/Monad/Adjunction.v) |
| `AdjunctionMonadMul` | `AdjMonadMul` | [Cat/Monad/Adjunction.v](../../theories/Cat/Monad/Adjunction.v) |
| `AdjunctionKleisliF` | `AdjKleisliF` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `KleisliAdjunction` | `KleisliAdj` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `ArrowApplyAdjunction` | `ArrowApplyAdj` | [Cat/Computational/Arrow/Dynamic.v](../../theories/Cat/Computational/Arrow/Dynamic.v) |
| `FreeAdjunction` | `FreeAdj` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `CofreeAdjunction` | `CofreeAdj` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `AdjunctionFreeObjects` | `AdjFreeObj` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `AdjunctionFreeRoundtripN` | `AdjFreeRoundtripN` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `GeneratorFreeAdjunction` | `GenFreeAdj` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `ProductExponentialAdjunction` | `ProdExpAdj` | [Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `ClosureAdjunction` | `ClosAdj` | [Instance/Preorder/Closure.v](../../theories/Instance/Preorder/Closure.v) |
| `LimitAdjunction` | `LimAdj` | [Cat/Limit/Adjunction.v](../../theories/Cat/Limit/Adjunction.v) |
| `ColimitAdjunction` | `ColimAdj` | [Cat/Colimit/Adjunction.v](../../theories/Cat/Colimit/Adjunction.v) |
| `DiagonalAdjunctionLimit` | `DiagAdjLim` | [Cat/Limit/Adjunction.v](../../theories/Cat/Limit/Adjunction.v) |
| `DiagonalAdjunctionLimits` | `DiagAdjLims` | [Cat/Limit/Adjunction.v](../../theories/Cat/Limit/Adjunction.v) |
| `DiagonalAdjunctionColimit` | `DiagAdjColim` | [Cat/Colimit/Adjunction.v](../../theories/Cat/Colimit/Adjunction.v) |
| `DiagonalAdjunctionColimits` | `DiagAdjColims` | [Cat/Colimit/Adjunction.v](../../theories/Cat/Colimit/Adjunction.v) |

### Adjunction projections and laws

| Old | New | Source |
| --- | --- | --- |
| `adjunction_hom` | `adj_hom` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_unit` | `adj_unit` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_counit` | `adj_counit` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_triangle_l` | `adj_triangle_l` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_triangle_r` | `adj_triangle_r` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_unit_universal` | `adj_unit_universal` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_counit_universal` | `adj_counit_universal` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_op_unit` | `adj_op_unit` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_op_counit` | `adj_op_counit` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |

### Limit functors

| Old | New | Source |
| --- | --- | --- |
| `LimitF` | `LimF` | [Cat/Limit/Core.v](../../theories/Cat/Limit/Core.v) |
| `ColimitF` | `ColimF` | [Cat/Colimit/Core.v](../../theories/Cat/Colimit/Core.v) |

The `adj_*` rows are deliberately reviewed projections and their immediate
laws. Other descriptive names such as `functor_comp`, `adjunction_β`,
`adjunction_hom_nat_iso` and `adjunction_monad_mul_computes` remain unchanged;
this is not a blanket substitution of every lowercase subject. `fmap`, `F0`,
`F1`, `IdF`, `CompF`, `Nat`, `NatIso` and existing mathematical notation retain
their meanings. `FreeFct` avoids the existing, different `FreeF`; `OpFctCatF`
explicitly identifies its source and target as functor categories.

### Packed monads

| Previous interface | Current interface |
| --- | --- |
| `MonadF` | [`MonadToFct`](../../theories/Cat/Monad/Core.v); `T[M]` is unchanged |
| `is_monad`, `monad_axioms` | [`IsMonad`](../../theories/Cat/Monad/Core.v) on supplied operations; read the witness from the selected `HasMonad` |
| `Build_Monad`, `MonadFromComponents` | [`MakeMonad`](../../theories/Cat/Monad/Core.v) with a packed endofunctor and a named `HasMonad` component |
| `StrongMonadM`, `Build_StrongMonad` | [`StrongMonadToMonad` and `StrongMonadOfMonad`](../../theories/Cat/Monad/Strength.v) |

Use `η[M]` and `μ[M]` in `monad_scope` to read the stored choice
from a bundle. On a fixed endofunctor `T`, `monad_fct_scope` reads the
`HasMonad T` selected in the current context.

### Packed computational Arrows

| Previous interface | Current interface |
| --- | --- |
| `ArrowF`, `Build_Arrow` | [`ArrowToFct`, `MakeArrow`](../../theories/Cat/Computational/Arrow/Core.v) |
| `ArrowApplyA`, `Build_ArrowApply` | [`ArrowApplyToArrow`, `ArrowApplyOfArrow`](../../theories/Cat/Computational/Arrow/Apply.v) |
| `FreydF`, `Build_FreydCat` | Former `FreydCatToFct`, `MakeFreydCat`; now use the [cartesian Arrow specialization](../../theories/Cat/Computational/Freyd.v) and its existing Arrow constructor and view. |

The `pureFunctor` key stores the whole functor. The context action and its laws
are read from `Arrow_hasArrow`; dynamic application and its laws are read from
`ArrowApply_hasArrowApply` on that very action. The bundled notations select these
stored components.

The computational Arrow modules group extensions by subject:

| Previous module suffixes | Current module |
| --- | --- |
| `Monad`, `DynamicRecovery`, `DynamicApplicative` | [`Dynamic`](../../theories/Cat/Computational/Arrow/Dynamic.v) |
| `GlobalContext` | [`Global`](../../theories/Cat/Computational/Arrow/Global.v) |
| `StaticValues`, `StaticCartesian`, `StaticEvaluation`, `StaticRepresentation` | [`Static`](../../theories/Cat/Computational/Arrow/Static.v) |

## Batch 2: Diag, Gen and Obj

On 2026-11-15 the user added `Diagonal → Diag`, `Generator`/`Generators → Gen`
and `Object`/`Objects → Obj`. The 45 exact rows below are relative to the
first-batch working tree before submission; six further shorten its targets.
Source modules and descriptive lowercase helpers retain their names. The
subobject setoid uses the already agreed `SubObjS`, and its classifier class
and inherited ETCS field migrate together. `Obj` is not a replacement for
existing concise `Ob` projections.

### Diagonal constructions

| Old | New | Source |
| --- | --- | --- |
| `CoendDiagonal` | `CoendDiag` | [Cat/Coend/Construction.v](../../theories/Cat/Coend/Construction.v) |
| `DiagonalAdjColim` | `DiagAdjColim` | [Cat/Colimit/Adjunction.v](../../theories/Cat/Colimit/Adjunction.v) |
| `DiagonalAdjColims` | `DiagAdjColims` | [Cat/Colimit/Adjunction.v](../../theories/Cat/Colimit/Adjunction.v) |
| `DiagonalAdjLim` | `DiagAdjLim` | [Cat/Limit/Adjunction.v](../../theories/Cat/Limit/Adjunction.v) |
| `DiagonalAdjLims` | `DiagAdjLims` | [Cat/Limit/Adjunction.v](../../theories/Cat/Limit/Adjunction.v) |
| `DiagonalF` | `DiagF` | [Cat/Diagram/Core.v](../../theories/Cat/Diagram/Core.v) |
| `EndDiagonal` | `EndDiag` | [Cat/End/Construction.v](../../theories/Cat/End/Construction.v) |

### Generators

| Old | New | Source |
| --- | --- | --- |
| `DayGeneratorN` | `DayGenN` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `ExtendGeneratorF` | `ExtendGenF` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `FiniteGraphGenerators` | `FiniteGraphGen` | [Cat/Shape/Finite.v](../../theories/Cat/Shape/Finite.v) |
| `FiniteHomGenerators` | `FiniteHomGen` | [Cat/Shape/Finite.v](../../theories/Cat/Shape/Finite.v) |
| `GeneratorComp` | `GenComp` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorDiagramCat` | `GenDiagramCat` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorExtendN` | `GenExtendN` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorFreeAdj` | `GenFreeAdj` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorFreeObjects` | `GenFreeObj` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorId` | `GenId` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorNat` | `GenNat` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorNatEq` | `GenNatEq` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorNatEq_Equivalence` | `GenNatEq_Equivalence` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorNatS` | `GenNatS` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `GeneratorUnit` | `GenUnit` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `HasFiniteGenerators` | `HasFiniteGen` | [Cat/Shape/Finite.v](../../theories/Cat/Shape/Finite.v) |
| `OpFiniteGenerators` | `OpFiniteGen` | [Cat/Shape/Finite.v](../../theories/Cat/Shape/Finite.v) |
| `RestrictGeneratorF` | `RestrictGenF` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |

### Objects and selected structures

| Old | New | Source |
| --- | --- | --- |
| `AdjFreeObjects` | `AdjFreeObj` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `CodiagramObjects` | `CodiagramObj` | [Cat/Colimit/Construction.v](../../theories/Cat/Colimit/Construction.v) |
| `CompositeFreeObjects` | `CompositeFreeObj` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `DiagramObjects` | `DiagramObj` | [Cat/Limit/Construction.v](../../theories/Cat/Limit/Construction.v) |
| `FreeObjectsFromUniversal` | `FreeObjFromUniversal` | [Cat/FreeObject/Core.v](../../theories/Cat/FreeObject/Core.v) |
| `HasFreeObjects` | `HasFreeObj` | [Cat/FreeObject/Core.v](../../theories/Cat/FreeObject/Core.v) |
| `HasNaturalNumbersObject` | `HasNaturalNumbersObj` | [Topos/Nat.v](../../theories/Topos/Nat.v) |
| `HasSubObjectClassifier` | `HasSubObjClassifier` | [Topos/Sub.v](../../theories/Topos/Sub.v) |
| `LaxMonoidObject` | `LaxMonoidObj` | [Cat/Monoidal/Transport.v](../../theories/Cat/Monoidal/Transport.v) |
| `MonoidObject` | `MonoidObj` | [Cat/Monoidal/Monoid.v](../../theories/Cat/Monoidal/Monoid.v) |
| `MonoidObjectsF` | `MonoidObjF` | [Instance/Set/Simplicial/Vertex/Monoid.v](../../theories/Instance/Set/Simplicial/Vertex/Monoid.v) |
| `OrdinalObjectsF` | `OrdinalObjF` | [Instance/Set/Vertex/Ordinal.v](../../theories/Instance/Set/Vertex/Ordinal.v) |
| `PointwiseFreeObjects` | `PointwiseFreeObj` | [Cat/FreeObject/Representable.v](../../theories/Cat/FreeObject/Representable.v) |
| `SetCat_HasNaturalNumbersObject` | `SetCat_HasNaturalNumbersObj` | [Instance/Set/Nat.v](../../theories/Instance/Set/Nat.v) |
| `SetMonoidObject` | `SetMonoidObj` | [Instance/Set/Monoid.v](../../theories/Instance/Set/Monoid.v) |
| `SubObject` | `SubObjS` | [Instance/Set/Subobject.v](../../theories/Instance/Set/Subobject.v) |
| `VertexProductObjectsF` | `VtxProductObjF` | [Instance/Set/Vertex/Product.v](../../theories/Instance/Set/Vertex/Product.v) |
| `VertexTerminalObjectsF` | `VtxTerminalObjF` | [Instance/Set/Vertex/Terminal.v](../../theories/Instance/Set/Vertex/Terminal.v) |
| `hasNaturalNumbersObject` | `ETCS_hasNaturalNumbersObj` | [Topos/ETCS.v](../../theories/Topos/ETCS.v) |
| `hasSubObjectClassifier` | `Topos_hasSubObjClassifier` | [Topos/Core.v](../../theories/Topos/Core.v) |

### Batch 2 validation

- `opam exec --switch=rocq-cats -- dune build @all` passed with Rocq/Stdlib
  9.2, OCaml 5.3.0 and Dune 3.23.1, including existing regression modules.
- All 56 Rocq files changed in Batch 2 reverse exactly to the first-batch
  snapshot by the 45-name map. Across both batches, 108 distinct original
  public identifiers migrate in 292 Rocq files; reversing the combined map
  recovers the initial baseline apart from the eight previously recorded
  nested-record closing indents. Import commands are unchanged.
- Temporary compilations checked all 45 second-batch signatures/assumptions,
  then all 108 final signatures/assumptions with universes printed. Every
  assumption report was closed under the global context. The final audit also
  passed 113 retired/intermediate-name checks, functor-category definitional
  comparisons, cartesian-functor coercion and preservation probes, and ETCS
  fields using the same terminal choice through explicit parent projections.
- All 114 historical/intermediate table rows point to the current 108 names;
  every owner link and new declaration name resolves. `git diff --check`
  passed. Temporary checks are not committed tests; no HTML/PDF export ran.
- The user authorized submitting this completed checkpoint to the existing
  integrator. Git and #38 record the source commit and integration result.
  Keep the submitted source frozen and await further user instructions.

## Upstream-client compatibility repair

The original frozen source `6314f0d4c7d49d828b71a3d6cbe9f925d70a6a28`
remains unchanged on `agents/refactor-issue-abbreviation-standards`. The
integrator's ordinary rebase onto `typeprop@72d9aed` produced
`91f4d64349b86f9d5fbe71b80a8d1696d3fe6bb3` without text conflicts, but
clients added after the original baseline still referenced retired names.
The source owner repairs these clients on `abbreviations-38-upstream-compat`,
starting from that temporary result in the source owner's own worktree.

This repair changes exactly 60 `Functor → Fct` references in the following
11 files. Their proofs, declarations, universes and import commands otherwise
remain byte-for-byte identical. The actual temporary baseline already uses
`DayGenN` for the Day generator declaration and its references. Coqdoc code
references were checked in both languages; ordinary mathematical prose and
source paths retain their original wording. The 108-name map and all pending
families are unchanged.

| Client | Replacements |
| --- | --- |
| [tests/cocycle/homotopy/Universes.v](../../tests/cocycle/homotopy/Universes.v) | 11 |
| [tests/sphere/class_map/Computations.v](../../tests/sphere/class_map/Computations.v) | 1 |
| [tests/sphere/class_map/Universes.v](../../tests/sphere/class_map/Universes.v) | 8 |
| [theories/Cat/Day/Unit.v](../../theories/Cat/Day/Unit.v) | 15 |
| [theories/Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) | 2 |
| [theories/Instance/Bool/CocycleHomotopy.v](../../theories/Instance/Bool/CocycleHomotopy.v) | 3 |
| [theories/Instance/Set/Simplicial/Cocycle/Homotopy.v](../../theories/Instance/Set/Simplicial/Cocycle/Homotopy.v) | 8 |
| [theories/Instance/Set/Simplicial/Cocycle/Nerve.v](../../theories/Instance/Set/Simplicial/Cocycle/Nerve.v) | 3 |
| [theories/Instance/Set/Simplicial/Homotopy/OneReduced.v](../../theories/Instance/Set/Simplicial/Homotopy/OneReduced.v) | 4 |
| [theories/Instance/Set/Simplicial/Homotopy/SphereCylinder.v](../../theories/Instance/Set/Simplicial/Homotopy/SphereCylinder.v) | 1 |
| [theories/Instance/Set/Simplicial/Homotopy/SphereMap.v](../../theories/Instance/Set/Simplicial/Homotopy/SphereMap.v) | 4 |

`opam exec --switch=rocq-cats -- dune build @all` passed with Rocq/Stdlib
9.2, OCaml 5.3.0 and Dune 3.23.1, including the added upstream regression
modules. The original final audit was rerun unchanged: 108 signatures with
universes printed, 108 closed assumption reports, 113 retired/intermediate-name
checks and its definitional/coercion/selected-parent probes all passed.
A whole-source lexer scan found no approved retired names in executable code
or coqdoc code references. The exact diff reverses to `91f4d6` by replacing
only those 60 type references; `git diff --check` passed. These audits are
temporary checks, not added regression files. No HTML/PDF export was run.

This is a compatibility repair required for accepting the existing L2 naming
change, with no new mathematical/API design or abbreviation family. The new
candidate is committed and frozen for the existing integrator's revalidation;
the original source stays preserved, and further work awaits user instructions.

## Batch 3: the Vtx family

The user requested the next naming step after the updated #38 coverage audit.
This bounded batch starts from integrated
`9f7024af8f705a176a8923c38e97877fb66ccec7` on `abbreviations-vtx-38` and
completes the previously approved `Vertex → Vtx` family. The original frozen
sources `6314f0d` and `0f18829` remain preserved. The user subsequently authorized
committing, publishing and submitting this batch to the designated integrator.
Integration acceptance remains pending.

The 61 exact rows cover the graph vertex projection, graph shapes, presented
categories, labelled diagrams/chains, vertex nerves and their concrete models
and instance names. Already migrated `VtxFct` names remain unchanged. The
previously accepted compound `VertexNerveCartesianF → VtxNerveCartF` combines
the two approved stems. Three earlier map targets are now shortened further;
the earlier rows point directly to their current final names.

| Old | New | Source |
| --- | --- | --- |
| `BoolVertexComparison` | `BoolVtxComparison` | [Instance/Bool/Nerve.v](../../theories/Instance/Bool/Nerve.v) |
| `BoolVertexNerve` | `BoolVtxNerve` | [Instance/Bool/Nerve.v](../../theories/Instance/Bool/Nerve.v) |
| `BoolVertexNerve_HasKanFillers` | `BoolVtxNerve_HasKanFillers` | [Instance/Bool/Nerve.v](../../theories/Instance/Bool/Nerve.v) |
| `BoolVertexNerve_IsCoskeletal` | `BoolVtxNerve_IsCoskeletal` | [Instance/Bool/Nerve.v](../../theories/Instance/Bool/Nerve.v) |
| `ConstantVertexF` | `ConstantVtxF` | [Instance/Bool/Nerve.v](../../theories/Instance/Bool/Nerve.v) |
| `CospanVertex` | `CospanVtx` | [Graph/Shape.v](../../theories/Graph/Shape.v) |
| `MonoidVertexF` | `MonoidVtxF` | [Instance/Set/Simplicial/Vertex/Monoid.v](../../theories/Instance/Set/Simplicial/Vertex/Monoid.v) |
| `MonoidVertexN` | `MonoidVtxN` | [Instance/Set/Simplicial/Vertex/Monoid.v](../../theories/Instance/Set/Simplicial/Vertex/Monoid.v) |
| `OrdinalVertexF` | `OrdinalVtxF` | [Instance/Set/Vertex/Ordinal.v](../../theories/Instance/Set/Vertex/Ordinal.v) |
| `OrdinalVertexInvF` | `OrdinalVtxInvF` | [Instance/Set/Vertex/Ordinal.v](../../theories/Instance/Set/Vertex/Ordinal.v) |
| `OrdinalVertexMapF` | `OrdinalVtxMapF` | [Instance/Set/Vertex/Ordinal.v](../../theories/Instance/Set/Vertex/Ordinal.v) |
| `OrdinalVertexNerveN` | `OrdinalVtxNerveN` | [Instance/Set/Simplicial/Vertex/Ordinal.v](../../theories/Instance/Set/Simplicial/Vertex/Ordinal.v) |
| `OrdinalVertexPointF` | `OrdinalVtxPointF` | [Instance/Set/Vertex/Ordinal.v](../../theories/Instance/Set/Vertex/Ordinal.v) |
| `StandardVertexNerveN` | `StandardVtxNerveN` | [Instance/Set/Simplicial/Vertex/Ordinal.v](../../theories/Instance/Set/Simplicial/Vertex/Ordinal.v) |
| `Vertex` | `Vtx`, now the vertex type of `G : Graph` via coercion | [Graph/Core.v](../../theories/Graph/Core.v) |
| `VertexCat` | `VtxCat` | [Instance/Set/Vertex/Core.v](../../theories/Instance/Set/Vertex/Core.v) |
| `VertexCat_IsGroupoid` | `VtxCat_IsGroupoid` | [Instance/Set/Simplicial/Vertex/Horn2.v](../../theories/Instance/Set/Simplicial/Vertex/Horn2.v) |
| `VertexChainEq` | `VtxChainEq` | [Instance/Set/Vertex/Chain.v](../../theories/Instance/Set/Vertex/Chain.v) |
| `VertexChainEq_Equivalence` | `VtxChainEq_Equivalence` | [Instance/Set/Vertex/Chain.v](../../theories/Instance/Set/Vertex/Chain.v) |
| `VertexChainS` | `VtxChainS` | [Instance/Set/Vertex/Chain.v](../../theories/Instance/Set/Vertex/Chain.v) |
| `VertexCompF` | `VtxCompF` | [Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `VertexDiagramEq` | `VtxDiagramEq` | [Instance/Set/Vertex/Core.v](../../theories/Instance/Set/Vertex/Core.v) |
| `VertexDiagramEq_Equivalence` | `VtxDiagramEq_Equivalence` | [Instance/Set/Vertex/Core.v](../../theories/Instance/Set/Vertex/Core.v) |
| `VertexDiagramN` | `VtxDiagramN` | [Instance/Set/Simplicial/Vertex/Core.v](../../theories/Instance/Set/Simplicial/Vertex/Core.v) |
| `VertexDiagramS` | `VtxDiagramS` | [Instance/Set/Vertex/Core.v](../../theories/Instance/Set/Vertex/Core.v) |
| `VertexFstF` | `VtxFstF` | [Instance/Set/Vertex/Product.v](../../theories/Instance/Set/Vertex/Product.v) |
| `VertexIdF` | `VtxIdF` | [Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `VertexIntervalProductF` | `VtxIntervalProductF` | [Instance/Set/Simplicial/Vertex/HomotopyInv.v](../../theories/Instance/Set/Simplicial/Vertex/HomotopyInv.v) |
| `VertexMonoidN` | `VtxMonoidN` | [Instance/Set/Simplicial/Vertex/Monoid.v](../../theories/Instance/Set/Simplicial/Vertex/Monoid.v) |
| `VertexNerve` | `VtxNerve` | [Instance/Set/Simplicial/Vertex/Core.v](../../theories/Instance/Set/Simplicial/Vertex/Core.v) |
| `VertexNerveCartesianF` | `VtxNerveCartF` | [Instance/Set/Simplicial/Vertex/Cartesian.v](../../theories/Instance/Set/Simplicial/Vertex/Cartesian.v) |
| `VertexNerveCylinderN` | `VtxNerveCylinderN` | [Instance/Set/Simplicial/Vertex/HomotopyInv.v](../../theories/Instance/Set/Simplicial/Vertex/HomotopyInv.v) |
| `VertexNerveF` | `VtxNerveF` | [Instance/Set/Simplicial/Vertex/Category.v](../../theories/Instance/Set/Simplicial/Vertex/Category.v) |
| `VertexNerveF_IsCartF` | `VtxNerveF_IsCartF` | [Instance/Set/Simplicial/Vertex/Cartesian.v](../../theories/Instance/Set/Simplicial/Vertex/Cartesian.v) |
| `VertexNerveHomotopy` | `VtxNerveHomotopy` | [Instance/Set/Simplicial/Vertex/Homotopy.v](../../theories/Instance/Set/Simplicial/Vertex/Homotopy.v) |
| `VertexNerveHomotopyN` | `VtxNerveHomotopyN` | [Instance/Set/Simplicial/Vertex/Homotopy.v](../../theories/Instance/Set/Simplicial/Vertex/Homotopy.v) |
| `VertexNerveInvF` | `VtxNerveInvF` | [Instance/Set/Simplicial/Vertex/Reconstruction.v](../../theories/Instance/Set/Simplicial/Vertex/Reconstruction.v) |
| `VertexNerveInvHomotopyN` | `VtxNerveInvHomotopyN` | [Instance/Set/Simplicial/Vertex/HomotopyInv.v](../../theories/Instance/Set/Simplicial/Vertex/HomotopyInv.v) |
| `VertexNerveN` | `VtxNerveN` | [Instance/Set/Simplicial/Vertex/Functor.v](../../theories/Instance/Set/Simplicial/Vertex/Functor.v) |
| `VertexNerveProduct` | `VtxNerveProduct` | [Instance/Set/Simplicial/Vertex/Product.v](../../theories/Instance/Set/Simplicial/Vertex/Product.v) |
| `VertexNerveProductInvN` | `VtxNerveProductInvN` | [Instance/Set/Simplicial/Vertex/Product.v](../../theories/Instance/Set/Simplicial/Vertex/Product.v) |
| `VertexNerveProductN` | `VtxNerveProductN` | [Instance/Set/Simplicial/Vertex/Product.v](../../theories/Instance/Set/Simplicial/Vertex/Product.v) |
| `VertexNerveTerminalInvN` | `VtxNerveTerminalInvN` | [Instance/Set/Simplicial/Vertex/Terminal.v](../../theories/Instance/Set/Simplicial/Vertex/Terminal.v) |
| `VertexNerveTerminalN` | `VtxNerveTerminalN` | [Instance/Set/Simplicial/Vertex/Terminal.v](../../theories/Instance/Set/Simplicial/Vertex/Terminal.v) |
| `VertexPairF` | `VtxPairF` | [Instance/Set/Vertex/Product.v](../../theories/Instance/Set/Vertex/Product.v) |
| `VertexPresentation` | `VtxPresentation` | [Instance/Set/Vertex/Category.v](../../theories/Instance/Set/Vertex/Category.v) |
| `VertexPresentationCat` | `VtxPresentationCat` | [Instance/Set/Vertex/Category.v](../../theories/Instance/Set/Vertex/Category.v) |
| `VertexPresentationCat_HasProduct` | `VtxPresentationCat_HasProduct` | [Instance/Set/Vertex/FiniteProducts.v](../../theories/Instance/Set/Vertex/FiniteProducts.v) |
| `VertexPresentationCat_HasTerminal` | `VtxPresentationCat_HasTerminal` | [Instance/Set/Vertex/FiniteProducts.v](../../theories/Instance/Set/Vertex/FiniteProducts.v) |
| `VertexPresentationMap` | `VtxPresentationMap` | [Instance/Set/Vertex/Category.v](../../theories/Instance/Set/Vertex/Category.v) |
| `VertexPresentationOf` | `VtxPresentationOf` | [Instance/Set/Vertex/Category.v](../../theories/Instance/Set/Vertex/Category.v) |
| `VertexPresentationProduct` | `VtxPresentationProduct` | [Instance/Set/Vertex/FiniteProducts.v](../../theories/Instance/Set/Vertex/FiniteProducts.v) |
| `VertexPresentationTerminal` | `VtxPresentationTerminal` | [Instance/Set/Vertex/FiniteProducts.v](../../theories/Instance/Set/Vertex/FiniteProducts.v) |
| `VertexProductF` | `VtxProductF` | [Instance/Set/Vertex/Product.v](../../theories/Instance/Set/Vertex/Product.v) |
| `VertexProductObjF` | `VtxProductObjF` | [Instance/Set/Vertex/Product.v](../../theories/Instance/Set/Vertex/Product.v) |
| `VertexRelabelF` | `VtxRelabelF` | [Instance/Set/Vertex/Relabel.v](../../theories/Instance/Set/Vertex/Relabel.v) |
| `VertexSieveF` | `VtxSieveF` | [Instance/Set/Simplicial/Vertex/Sieve.v](../../theories/Instance/Set/Simplicial/Vertex/Sieve.v) |
| `VertexSimplex` | `VtxSimplex` | [Instance/Set/Simplicial/Vertex/Core.v](../../theories/Instance/Set/Simplicial/Vertex/Core.v) |
| `VertexSndF` | `VtxSndF` | [Instance/Set/Vertex/Product.v](../../theories/Instance/Set/Vertex/Product.v) |
| `VertexTerminalF` | `VtxTerminalF` | [Instance/Set/Vertex/Terminal.v](../../theories/Instance/Set/Vertex/Terminal.v) |
| `VertexTerminalObjF` | `VtxTerminalObjF` | [Instance/Set/Vertex/Terminal.v](../../theories/Instance/Set/Vertex/Terminal.v) |

Source module names and paths containing `Vertex` remain unchanged. Selective
imports adapt their public declaration names while keeping their namespace.
Coqdoc code references and qualified `\coqref` targets migrate in both languages;
ordinary mathematical prose keeps “vertex”. Descriptive lowercase helpers,
including `vertex_*`, are not mechanically renamed. The remaining `Clos`,
`*ClosOp`, `Exp` and `Cart` families, optional `Prof` proposals, notation and
structural experiments remain separate work.

### Batch 3 validation

On this local working tree, project-switch `dune build @all` passed with
Rocq/Stdlib 9.2, OCaml 5.3.0 and Dune 3.23.1. The temporary audit checked all
166 current public targets with printed universes and `Print Assumptions`;
all 166 reports were closed. All 174 retired/intermediate-name `Fail Check`
probes passed, as did graph-projection computation and the vertex-category
and identity-functor coercion probes.

The source audit reversed all 63 changed Rocq files exactly to the baseline,
apart from five record-closing indentation adjustments. Module imports and
selective-import namespaces are unchanged; 20 qualified coqdoc cross-reference
targets migrated within their original namespaces. All 175 historical/current
mapping rows resolve to existing source files and current names, and
`git diff --check` passed. These are temporary checks, with no new permanent
tests or HTML/PDF export. The user authorized freezing this validated batch
for integration; its source branch must remain unchanged during acceptance.
This batch was classified as an L2 breaking public-name migration under the
protocol then in force. Current notification rules are in the
[parallel development guide](ParallelDevelopment.md#4-notifications-and-synchronization).

## Batch 4: Clos, Exp, Cart and Prof

The user approved `Prof` and requested completing these remaining families
in one batch. This work starts from integrated
`7d6e9da929a71590021ceb7deeca9238a4d017aa` on
`abbreviations-clos-exp-cart-prof-38`. All earlier frozen sources remain
preserved. This batch has 195 exact entries: 194 declarations/fields and one
scope. The user subsequently approved committing, publishing and submitting
this validated batch to the designated integrator. Keep its source frozen
during acceptance; integration remains pending.

For the #16 path-breaking integration, preserve the original WIP in the named
stash `wip-38-clos-exp-cart-prof-before-etcs-path-16` at
`61c28df28a5f6b14e4fe32ca9fb3d03c2487dcc6`. Following the explicit synchronization
instruction, only this unintegrated WIP was restored, without conflicts, onto
`bc446abd3d7bc844d221d290830cfb2f312ba743` on
`abbreviations-clos-exp-cart-prof-synced-bc446ab`. The 195-entry map is unchanged;
current source links and temporary audit imports use `Topos.ETCS`, `Topos.Nat`
and `Topos.Sub`. The new baseline also includes the CI dependency repair.
Old branches, stashes and frozen submissions remain preserved.

### Reviewed mathematical boundaries

Generic operators use `Clos`; raw generated relations use `*Clos`.
`FamilyEquivalenceClosure` returns a packaged closure on the inclusion preorder
of relation families, so its target is `FamilyEquivClosOp`. The packaged
compatible and congruence operators similarly become `CompatibleClosOp` and
`CongruenceClosOp`; their raw context/equational relations use `ContextClos`
and `EquationalClos`. The records, Type-valued witnesses, selected maps,
coercions and universe bounds remain the same.

The `Prof` family includes the reviewed public lowercase operations and laws,
the composition/strength fields, Hom constructions, instance and scope names.
`FunctorHomProfunctor` is the Hom profunctor reindexed along two supplied
functors, hence `FctHomProf`. `Prof` remains the existing mixed-variance `Fct`
alias; `ProfCat` remains its ordinary functor category. There is no new class
or bifunctor implementation. The existing notation and `%profunctor` delimiter
remain; only the scope's registered name becomes `prof_scope`.

Keep `HasExponential`, `CCC_hasExponential`, `CartesianCat`, `CartesianC`,
`hasCartesian` and the matching `Gluing_CartesianCat` instance. The complete
cartesian hierarchy is reserved for separate review. Cartesian lift names
have been inventoried with their arrow-category, CwF and set-family clients;
these names change without changing any lifting property or chosen data.
Other descriptive lowercase helpers and test-only `WitnessClosure` remain.
Module paths, section names and ordinary mathematical prose are unchanged.
Optional `NatPrism`, `CtxCatEquiv`, `NNO`, `Gpd`, reserved notation and structural
experiments remain separate.

### Clos

| Old | New | Source |
| --- | --- | --- |
| `Closure` | `Clos` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `ClosureEq` | `ClosEq` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `ClosureEq_Equivalence` | `ClosEq_Equivalence` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `ClosureF` | `ClosF` | [Instance/Preorder/Closure.v](../../theories/Instance/Preorder/Closure.v) |
| `ClosureFromUniversal` | `ClosFromUniversal` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `ClosureLe` | `ClosLe` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `ClosureLe_PreOrder` | `ClosLe_PreOrder` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `ClosureMonad` | `ClosMonad` | [Instance/Preorder/Closure.v](../../theories/Instance/Preorder/Closure.v) |
| `CompatibleClosure` | `CompatibleClosOp` | [Set/Relation/Compatible.v](../../theories/Set/Relation/Compatible.v) |
| `CompositeClosure` | `CompositeClos` | [Set/Closure/Composition.v](../../theories/Set/Closure/Composition.v) |
| `CongruenceClosure` | `CongruenceClosOp` | [Set/Relation/Congruence.v](../../theories/Set/Relation/Congruence.v) |
| `CongruenceClosure_Equivalence` | `CongruenceClosOp_Equivalence` | [Set/Relation/Congruence.v](../../theories/Set/Relation/Congruence.v) |
| `CongruenceClosure_proper` | `CongruenceClosOp_proper` | [Set/Relation/Congruence.v](../../theories/Set/Relation/Congruence.v) |
| `ContextClosure` | `ContextClos` | [Set/Relation/Compatible.v](../../theories/Set/Relation/Compatible.v) |
| `ContextClosure_proper` | `ContextClos_proper` | [Set/Relation/Compatible.v](../../theories/Set/Relation/Compatible.v) |
| `EquationalClosure` | `EquationalClos` | [Set/Relation/Congruence.v](../../theories/Set/Relation/Congruence.v) |
| `EquationalClosure_Equivalence` | `EquationalClos_Equivalence` | [Set/Relation/Congruence.v](../../theories/Set/Relation/Congruence.v) |
| `EquationalClosure_proper` | `EquationalClos_proper` | [Set/Relation/Congruence.v](../../theories/Set/Relation/Congruence.v) |
| `EquivClosure` | `EquivClos` | [Set/Generated.v](../../theories/Set/Generated.v) |
| `EquivClosure_Equivalence` | `EquivClos_Equivalence` | [Set/Generated.v](../../theories/Set/Generated.v) |
| `EquivalenceClosure` | `EquivClosOp` | [Set/Relation/Equivalence.v](../../theories/Set/Relation/Equivalence.v) |
| `EquivalenceClosure_Equivalence` | `EquivClosOp_Equivalence` | [Set/Relation/Equivalence.v](../../theories/Set/Relation/Equivalence.v) |
| `EquivalenceClosure_proper` | `EquivClosOp_proper` | [Set/Relation/Equivalence.v](../../theories/Set/Relation/Equivalence.v) |
| `FamilyEquivalenceClosure` | `FamilyEquivClosOp` | [Set/Relation/Family.v](../../theories/Set/Relation/Family.v) |
| `FamilyEquivalenceClosure_proper` | `FamilyEquivClosOp_proper` | [Set/Relation/Family.v](../../theories/Set/Relation/Family.v) |
| `IdentityClosure` | `IdentityClos` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `PointwiseClosure` | `PointwiseClos` | [Set/Closure/Pointwise.v](../../theories/Set/Closure/Pointwise.v) |
| `ReflTransClosure` | `ReflTransClos` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `ReflTransClosure_PreOrder` | `ReflTransClos_PreOrder` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `ReflTransClosure_Symmetric` | `ReflTransClos_Symmetric` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `ReflTransClosure_proper` | `ReflTransClos_proper` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `ReflexiveTransitiveClosure` | `ReflTransClosOp` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `SymClosure` | `SymClos` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `SymClosure_Symmetric` | `SymClos_Symmetric` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `SymClosure_proper` | `SymClos_proper` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `SymmetricClosure` | `SymClosOp` | [Set/Relation/Closure.v](../../theories/Set/Relation/Closure.v) |
| `TmEquationalClosure` | `TmEquationalClos` | [STLC/Reduction.v](../../theories/STLC/Reduction.v) |

### Exp

| Old | New | Source |
| --- | --- | --- |
| `ExponentialBiF` | `ExpBiF` | [Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `ExponentialContraF` | `ExpContraF` | [Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `ExponentialF` | `ExpF` | [Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `ExponentialF_IsCartF` | `ExpF_IsCartF` | [Cat/Limit/Exponential.v](../../theories/Cat/Limit/Exponential.v) |
| `ExponentialFixedN` | `ExpFixedN` | [Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `ExponentialIteratedN` | `ExpIteratedN` | [Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `ExponentialProductN` | `ExpProdN` | [Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `ExponentialUnitN` | `ExpUnitN` | [Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |

### Cart

| Old | New | Source |
| --- | --- | --- |
| `ArrowCodF_HasCartesianLift` | `ArrowCodF_HasCartLift` | [Cat/Arrow/Fibration.v](../../theories/Cat/Arrow/Fibration.v) |
| `CartesianAssociatorN` | `CartAssociatorN` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartesianLeftUnitorIso`, `CartLeftUnitorIso` | `CartUnitorLIso` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartesianLeftUnitorN`, `CartLeftUnitorN` | `CartUnitorLN` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartesianLift` | `CartLift` | [Cat/Fibration.v](../../theories/Cat/Fibration.v) |
| `CartesianMonoid` | `CartMonoid` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartesianMonoidal`, `CartMonoidal` | `CartMonoidalCat` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartesianRightUnitorIso`, `CartRightUnitorIso` | `CartUnitorRIso` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartesianRightUnitorN`, `CartRightUnitorN` | `CartUnitorRN` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartSymMonoidal` | `CartSymMonoidalCat` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CartesianSymmetricPremonoidal`, `CartSymmetricPremonoidal`, `CartSymPremonoidal` | `CartSymPremonoidalCat` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `CtxCat_Cartesian` | `CtxCat_Cart` | [STLC/CCC.v](../../theories/STLC/CCC.v) |
| `CwFBaseF_HasCartesianLift` | `CwFBaseF_HasCartLift` | [DTT/Comprehension.v](../../theories/DTT/Comprehension.v) |
| `FamBaseF_HasCartesianLift` | `FamBaseF_HasCartLift` | [Instance/Set/Fam/Fibration.v](../../theories/Instance/Set/Fam/Fibration.v) |
| `CartHasTensorSym`, `CartIsSymHexagon`, `CartIsSymUnit` | `HasProduct_HasTensorSym`, `HasProduct_IsSymHexagon`, `HasCart_IsSymUnit` | [Cat/Monoidal/Cartesian.v](../../theories/Cat/Monoidal/Cartesian.v) |
| `HasCartesian`, `MakeHasCartesian`, `HasCartesian_hasTerminal`, `HasCartesian_hasProduct` | `HasCart`, `MakeHasCart`, `HasCart_hasTerminal`, `HasCart_hasProduct` | [Cat/Cartesian/Core.v](../../theories/Cat/Cartesian/Core.v) |
| `HasCartesianLift` | `HasCartLift` | [Cat/Fibration.v](../../theories/Cat/Fibration.v) |
| `SetCartesianMonoidal`, `SetCartMonoidal` | `SetCart_HasMonoidal` | [Instance/Set/Monoid.v](../../theories/Instance/Set/Monoid.v) |
| `SetCat_Cartesian` | `SetCat_Cart` | [Instance/Set/Cartesian.v](../../theories/Instance/Set/Cartesian.v) |
| `TyCat_Cartesian` | `TyCat_Cart` | [STLC/TypeCategory.v](../../theories/STLC/TypeCategory.v) |

### Prof family

| Old | New | Source |
| --- | --- | --- |
| `FunctorHomProfunctor` | `FctHomProf` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `HasProfunctorComp` | `HasProfComp` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `HasProfunctorStrength` | `HasProfStrength` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `HomProfunctor` | `HomProf` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `HomProfunctorMapN` | `HomProfMapN` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `HomProfunctorStrength` | `HomProfStrength` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `HomProfunctorStrengthN` | `HomProfStrengthN` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `Profunctor` | `Prof` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `ProfunctorCat` | `ProfCat` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `ProfunctorComp` | `ProfComp` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorCompBoundaryN` | `ProfCompBoundaryN` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorCompCowedge` | `ProfCompCowedge` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorCompF` | `ProfCompF` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorCompInputN` | `ProfCompInputN` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorCompKernel` | `ProfCompKernel` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorCompMapN` | `ProfCompMapN` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorContext` | `ProfContext` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `ProfunctorLeftUnitComp` | `ProfLeftUnitComp` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLeftUnitCowedge` | `ProfLeftUnitCowedge` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLeftUnitIso` | `ProfLeftUnitIso` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLeftUnitKernelInvN` | `ProfLeftUnitKernelInvN` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLeftUnitKernelN` | `ProfLeftUnitKernelN` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLeftUnitor` | `ProfLeftUnitor` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLeftUnitorInvN` | `ProfLeftUnitorInvN` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLeftUnitorN` | `ProfLeftUnitorN` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `ProfunctorLmapN` | `ProfLmapN` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `ProfunctorReindex` | `ProfReindex` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `ProfunctorReindexF` | `ProfReindexF` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `ProfunctorReindexN` | `ProfReindexN` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `ProfunctorRightUnitComp` | `ProfRightUnitComp` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRightUnitCowedge` | `ProfRightUnitCowedge` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRightUnitIso` | `ProfRightUnitIso` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRightUnitKernelInvN` | `ProfRightUnitKernelInvN` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRightUnitKernelN` | `ProfRightUnitKernelN` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRightUnitor` | `ProfRightUnitor` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRightUnitorInvN` | `ProfRightUnitorInvN` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRightUnitorN` | `ProfRightUnitorN` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `ProfunctorRmapN` | `ProfRmapN` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `SetCat_ProfunctorComp` | `SetCat_ProfComp` | [Instance/Set/ProfunctorComp.v](../../theories/Instance/Set/ProfunctorComp.v) |
| `functor_hom_profunctor_dimap` | `fct_hom_prof_dimap` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `hasProfunctorCompCoend` | `hasProfCompCoend` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `hom_profunctor_dimap` | `hom_prof_dimap` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `hom_profunctor_lmap` | `hom_prof_lmap` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `hom_profunctor_rmap` | `hom_prof_rmap` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `hom_profunctor_strength` | `hom_prof_strength` | [Cat/Profunctor/Hom.v](../../theories/Cat/Profunctor/Hom.v) |
| `profunctor_comp_boundary_comp` | `prof_comp_boundary_comp` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_boundary_id` | `prof_comp_boundary_id` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_boundary_inject` | `prof_comp_boundary_inject` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_boundary_proper` | `prof_comp_boundary_proper` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_cowedge_gluing` | `prof_comp_cowedge_gluing` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_cowedge_η` | `prof_comp_cowedge_η` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_desc` | `prof_comp_desc` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_desc_input` | `prof_comp_desc_input` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_desc_unique` | `prof_comp_desc_unique` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_desc_β` | `prof_comp_desc_β` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_desc_η` | `prof_comp_desc_η` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_dimap_inject` | `prof_comp_dimap_inject` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_gluing` | `prof_comp_gluing` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_hom_ext` | `prof_comp_hom_ext` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_inject` | `prof_comp_inject` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_input_boundary` | `prof_comp_input_boundary` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_input_comp` | `prof_comp_input_comp` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_input_id` | `prof_comp_input_id` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_input_inject` | `prof_comp_input_inject` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_input_proper` | `prof_comp_input_proper` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_left_parameter_desc` | `prof_comp_left_parameter_desc` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_left_parameter_hom_ext` | `prof_comp_left_parameter_hom_ext` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_left_parameter_map` | `prof_comp_left_parameter_map` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_left_parameter_unique` | `prof_comp_left_parameter_unique` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_left_parameter_β` | `prof_comp_left_parameter_β` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_map_comp` | `prof_comp_map_comp` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_map_id` | `prof_comp_map_id` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_map_inject` | `prof_comp_map_inject` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_map_iso` | `prof_comp_map_iso` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_map_proper` | `prof_comp_map_proper` | [Cat/Profunctor/Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_parameter_boundary` | `prof_comp_parameter_boundary` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_parameter_change` | `prof_comp_parameter_change` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_parameter_desc` | `prof_comp_parameter_desc` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_parameter_hom_ext` | `prof_comp_parameter_hom_ext` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_parameter_map` | `prof_comp_parameter_map` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_parameter_proper` | `prof_comp_parameter_proper` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_parameter_unique` | `prof_comp_parameter_unique` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_comp_parameter_β` | `prof_comp_parameter_β` | [Cat/Profunctor/Parameter.v](../../theories/Cat/Profunctor/Parameter.v) |
| `profunctor_dimap` | `prof_dimap` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_dimap_comp` | `prof_dimap_comp` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_dimap_id` | `prof_dimap_id` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_dimap_l_r` | `prof_dimap_l_r` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_dimap_proper` | `prof_dimap_proper` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_dimap_r_l` | `prof_dimap_r_l` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_interchange` | `prof_interchange` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_left_unit_eval_boundary` | `prof_left_unit_eval_boundary` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_factor` | `prof_left_unit_factor` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_in` | `prof_left_unit_in` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_in_out` | `prof_left_unit_in_out` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_kernel_iso` | `prof_left_unit_kernel_iso` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_out` | `prof_left_unit_out` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_out_in` | `prof_left_unit_out_in` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_out_input` | `prof_left_unit_out_input` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_universal` | `prof_left_unit_universal` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unit_β` | `prof_left_unit_β` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unitor_inv_natural` | `prof_left_unitor_inv_natural` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_left_unitor_natural` | `prof_left_unitor_natural` | [Cat/Profunctor/LeftUnit.v](../../theories/Cat/Profunctor/LeftUnit.v) |
| `profunctor_lmap` | `prof_lmap` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_lmap_comp` | `prof_lmap_comp` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_lmap_id` | `prof_lmap_id` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_lmap_proper` | `prof_lmap_proper` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_natural` | `prof_natural` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_reindex_dimap` | `prof_reindex_dimap` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_reindex_iso` | `prof_reindex_iso` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_reindex_map` | `prof_reindex_map` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_right_unit_eval_boundary` | `prof_right_unit_eval_boundary` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_factor` | `prof_right_unit_factor` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_in` | `prof_right_unit_in` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_in_out` | `prof_right_unit_in_out` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_kernel_iso` | `prof_right_unit_kernel_iso` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_out` | `prof_right_unit_out` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_out_in` | `prof_right_unit_out_in` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_out_input` | `prof_right_unit_out_input` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_universal` | `prof_right_unit_universal` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unit_β` | `prof_right_unit_β` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unitor_inv_natural` | `prof_right_unitor_inv_natural` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_right_unitor_natural` | `prof_right_unitor_natural` | [Cat/Profunctor/RightUnit.v](../../theories/Cat/Profunctor/RightUnit.v) |
| `profunctor_rmap` | `prof_rmap` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_rmap_comp` | `prof_rmap_comp` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_rmap_id` | `prof_rmap_id` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_rmap_proper` | `prof_rmap_proper` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_scope` | `prof_scope` | [Cat/Profunctor/Core.v](../../theories/Cat/Profunctor/Core.v) |
| `profunctor_strength` | `prof_strength` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `profunctor_strengthN` | `prof_strengthN` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `profunctor_strength_assoc` | `prof_strength_assoc` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `profunctor_strength_context` | `prof_strength_context` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `profunctor_strength_natural` | `prof_strength_natural` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `profunctor_strength_unit` | `prof_strength_unit` | [Cat/Profunctor/Strength.v](../../theories/Cat/Profunctor/Strength.v) |

### Batch 4 validation

Before synchronization, the `7d6e9da` working tree passed project-switch
`dune build -j2 @all` and the temporary 359-signature/assumption audit, with all
reports closed. Its 368 retired-name probes, old/new scope checks, definitional
and strict-universe probes passed. These results describe that earlier WIP,
not the later synchronized baseline.

On the synchronized `bc446ab` working tree, project-switch
`dune build -j2 @all @install` passed with Rocq/Stdlib 9.2, OCaml 5.3.0 and
Dune 3.23.1. The regenerated temporary audit passed all 359 signatures with
printed universes and 359 closed assumption reports, 368 retired-name probes,
old/new scope checks, Prof alias/category definitional comparisons, both
strict carrier/equality universe orders, closure computations and the earlier
Graph/Vtx computation/coercion probes.

The source audit confirms 104 Rocq files reverse exactly to this new baseline,
with no extra edits; module imports and namespaces are unchanged. All 370 map
rows, referring to 359 declarations/fields and one scope, resolve to current
names and source files. A loader mirror containing only the 539 current source
modules passed three retired-ETCS `Fail Require` probes and direct imports of
the new modules; the install manifest contains no old paths. Current sources
and docs contain no retired ETCS imports or local links. Whitespace checks
passed. These are temporary audits; no new permanent tests or HTML/PDF export.
The user approved freezing this validated batch for submission. The batch was classified as an
L2 breaking public-name migration under the protocol then in force.

### Upstream client compatibility

The frozen source `315dbda` was rebased by the integrator onto `a92b026`,
yielding temporary result `98dec6e`. A separate compatibility branch starts
from that exact result and adapts the later
[iterated composition](../../theories/Cat/Profunctor/Iterated.v) and
[associator](../../theories/Cat/Profunctor/Associator.v) clients using only the
existing 195-entry map: 139 exact replacements, including their two scope
openings. Their new declarations keep their existing names; module paths,
ordinary prose, notation, proofs and mathematical choices are preserved.
The map remains 370 historical rows referring to 359 declarations/fields
and one scope. Across the original batch and this repair, all 106 changed
Rocq files reverse byte-for-byte to `a92b026`. The original source and
backups remain preserved. The integrator accepted and pushed the exact repair
as `76642d4`, which is also the final integration result.

The repaired tree passed project-switch compilation of both affected modules
and `dune build -j2 @all @install`. The original temporary audit was copied
unchanged and passed 359 universe signatures/closed assumption reports,
368 retired-name probes and its computation/coercion/strict-universe checks.
A supplementary audit passed 42 client signatures/closed reports (39 explicit
declarations and three record fields); importing the new clients also passed
the same 368 retired-name probes and old/new scope checks. The unchanged map,
source reverse comparison, guide links and whitespace checks passed. These
remain temporary checks; no new permanent tests or HTML/PDF export.

## Algebra interface ergonomics

This separate exact map implements the user-authorized ergonomic follow-up
to [architecture #42](https://github.com/Godalin/rocq-cats/issues/42), with
implementation in [#15](https://github.com/Godalin/rocq-cats/issues/15) and
[naming review in #38](https://github.com/Godalin/rocq-cats/issues/38#issuecomment-6908412626).
It starts at `hierarchy-packed-algebra-42@e30adfa`; the 54 entries below are
implemented and locally validated for the current user-review checkpoint.
This is not an extension of the historical 195-entry Batch 4 abbreviation
table or an integration
submission. Module paths, chosen data and multiplication notations stay
unchanged; no compatibility aliases are introduced.

| Old | New | Source |
| --- | --- | --- |
| `MagmaS` | `MagmaToSetC` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `SemigroupM` | `SemigroupToMagma` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |
| `MonoidSG` | `MonoidToSemigroup` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `GroupM` | `GroupToMonoid` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `magma_mul` | `bop` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `monoid_unit` | `bop_unit` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `magma_mul_proper` | `bop_proper` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `semigroup_assoc` | `assoc` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |
| `monoid_unit_l` | `unit_l` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `monoid_unit_r` | `unit_r` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `group_inv_l` | `inv_l` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_inv_r` | `inv_r` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `magma_mul_l_resp` | `bop_l_resp` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `magma_mul_r_resp` | `bop_r_resp` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `magma_mul_l_proper` | `bop_l_proper` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `magma_mul_r_proper` | `bop_r_proper` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `group_inv` | `inv` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_inv_unique` | `inv_unique` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_inv_proper` | `inv_proper` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_inv_unit` | `inv_unit` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_inv_inv` | `inv_inv` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_inv_mul` | `inv_bop` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_inv_resp` | `inv_resp` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `semigroup_mul_l_comp` | `bop_l_comp` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |
| `semigroup_mul_r_comp` | `bop_r_comp` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |
| `semigroup_mul_lr_comm` | `bop_lr_comm` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |
| `monoid_units_equiv` | `units_equiv` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `monoid_extension_inverse_unique` | `mul_ext_inv_unique` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `monoid_inverse_unique` | `bop_inv_unique` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `group_inverse_candidates_equiv` | `inv_candidates_equiv` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `group_extension_inv_unique` | `inv_unique` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `monoid_mul_comm` | `comm` | [Algebra/Magma/Commutative.v](../../theories/Algebra/Magma/Commutative.v) |
| `monoid_mul_interchange` | `interchange` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |
| `group_mul_cancel_l` | `cancel_l` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_cancel_r` | `cancel_r` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_l_solution` | `bop_l_solution` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_r_solution` | `bop_r_solution` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_l_solve_resp` | `bop_l_solve_resp` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_r_solve_resp` | `bop_r_solve_resp` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_l_solve_proper` | `bop_l_solve_proper` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_r_solve_proper` | `bop_r_solve_proper` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_l_solve_β` | `bop_l_solve_β` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_l_solve_η` | `bop_l_solve_η` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_r_solve_β` | `bop_r_solve_β` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `group_mul_r_solve_η` | `bop_r_solve_η` | [Algebra/Group/Equation.v](../../theories/Algebra/Group/Equation.v) |
| `HasMonoid`, `IsMonoid` | `HasUnit`, `IsUnit` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `HasGroup`, `IsGroup` | `HasInv`, `IsInv` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `hasMonoid`, `isMonoid`, `hasGroup`, `isGroup` | `Monoid_hasUnit`, `isUnit`, `Group_hasInv`, `isInv` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v), [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `is_monoid_object`, `monoid_object_laws` | `IsMonoidObj`, `isMonoidObj` | [Cat/Monoidal/Monoid.v](../../theories/Cat/Monoidal/Monoid.v) |
| `monoid_object_unit`, `monoid_object_mul` | `monoid_obj_unit`, `monoid_obj_mul` | [Cat/Monoidal/Monoid.v](../../theories/Cat/Monoidal/Monoid.v) |
| `monoid_object_unit_l`, `monoid_object_unit_r`, `monoid_object_assoc` | `monoid_obj_unit_l`, `monoid_obj_unit_r`, `monoid_obj_assoc` | [Cat/Monoidal/Monoid.v](../../theories/Cat/Monoidal/Monoid.v) |
| `IsCommutativeMonoid`, `IsCommMonoid` | `IsCommMagma` | [Algebra/Magma/Commutative.v](../../theories/Algebra/Magma/Commutative.v) |
| `BoolS_IsCommutativeMonoid` | `BoolS_IsCommMonoid` | [Instance/Bool/Commutative.v](../../theories/Instance/Bool/Commutative.v) |
| `BoolCocycleSphereClassS_IsCommutativeMonoid` | `BoolCocycleSphereClassS_IsCommMonoid` | [Instance/Bool/CocycleSphereGroup.v](../../theories/Instance/Bool/CocycleSphereGroup.v) |
| `cocycle_two_sphere_IsCommutativeMonoid` | `cocycle_two_sphere_IsCommMonoid` | [Instance/Set/Simplicial/Cocycle/SphereGroup.v](../../theories/Instance/Set/Simplicial/Cocycle/SphereGroup.v) |
| `cocycle_kan_IsCommutativeMonoid` | `cocycle_kan_IsCommMonoid` | [Instance/Set/Simplicial/Cocycle/SphereKanGroup.v](../../theories/Instance/Set/Simplicial/Cocycle/SphereKanGroup.v) |
| `MagmaFromExtension` | `MakeMagma` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `MonoidFromExtension` | `MonoidOfSemigroup` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `GroupFromExtension` | `GroupOfMonoid` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `SemigroupFromProperty` | `SemigroupOfMagma` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |

Each parent name denotes the same immediate `:>` projection; no direct
ancestor bypass is added. All stronger structures inherit one `bop` and
its laws from the weakest defining layer. `inv` is the one selected inverse;
`bop_unit` names the selected unit; bare `unit` conflicts
with Rocq's one-element type. When another theory uses a short name, qualify the algebra
declaration rather than adding a structure-specific alias.

Checkpoint `77a7cf0` validation with Rocq 9.3.0 / Stdlib 9.2.0:
`dune build -j2 @all @runtest
@install` passed; 218 temporary assumption reports are closed, including all
44 public names. All 44 retired-name probes and nine earlier transitional-name
probes passed. The 63 Rocq files contain only the mapped renames and three
formula line wraps; imports are unchanged. See the
[structure guide](../history/BundledInterfaces.md#complete-algebra-hierarchy-current-migration)
for the full validation scope. No export or shared environment changes.

### Shared algebra scope

The user-authorized follow-up to #42 combines the above field names with
one inherited notation scope. This is a separate scope migration, not an
extension of the historical 195-entry Batch 4 table. The identifier map
at that checkpoint had 45 entries, including the later user-requested `monoid_unit → mul_unit` change; scope changes are:

| Old | New | Source |
| --- | --- | --- |
| `magma_scope` | `algebra_scope` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `monoid_scope` | `algebra_scope` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `%magma` | `%alg` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `%monoid` | `%alg` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |

The multiplication and section glyphs are unchanged. Their interpretations
are declared once in the magma core and inherited by `Require Export`;
monoid and group add only unit and inverse notation in the same scope.
Local opening is explicit. No compatibility scopes or Notations modules
are retained; the chain-specific segment/substitution notations also move
to `algebra_scope`. The separate repository-wide reserved-notation work
is not replayed or taken over by this bounded algebra follow-up.

The local follow-up passes full build/tests/install, the original 218 closed
reports and 12 new notation reports. Old scopes are rejected; no mathematical
definitions, laws, parent projections or identifiers change in this follow-up.
This notation checkpoint was local review work, not an integration submission.

### Selected multiplicative unit

At the unit-renaming checkpoint, the user-requested `monoid_unit → mul_unit`
entry above was implemented
on the same local WIP, without a compatibility alias. The earlier 44 names
are unchanged; that checkpoint map had 45 entries. All 21 affected Rocq files
contain only this exact token replacement relative to the notation WIP.
Final full build/tests/install passed; the expanded audit has 231 closed
reports, and the retired unit name fails as intended. This was a local
review checkpoint, with no integration handoff.

The earlier readability checkpoint used the same 45 identifiers and scope
map; mathematical notation, inferred law arguments and actual rewriting
are simplified without local forwarding bindings. See the [structure guide](../history/BundledInterfaces.md#complete-algebra-hierarchy-current-migration).

### Comm, Ext and Of

The user-authorized algebra follow-up on local review commit `4814341`
uses `Comm` for commutativity, `Ext` / `ext` for extensions, and `Of`
for constructors previously named with `From`. The exact 11-name step is
below; two existing cumulative targets are shortened and nine new rows are
added, bringing the current algebra map to 54 entries. Earlier 45-name
checkpoint counts and the historical 195-entry table remain historical.
No compatibility aliases, module-path changes or mathematical changes are
introduced; Rocq's `From ... Require` command is unchanged.

| Old | New | Source |
| --- | --- | --- |
| `IsCommutativeMonoid`, `IsCommMonoid` | `IsCommMagma` | [Algebra/Magma/Commutative.v](../../theories/Algebra/Magma/Commutative.v) |
| `BoolS_IsCommutativeMonoid` | `BoolS_IsCommMonoid` | [Instance/Bool/Commutative.v](../../theories/Instance/Bool/Commutative.v) |
| `BoolCocycleSphereClassS_IsCommutativeMonoid` | `BoolCocycleSphereClassS_IsCommMonoid` | [Instance/Bool/CocycleSphereGroup.v](../../theories/Instance/Bool/CocycleSphereGroup.v) |
| `cocycle_two_sphere_IsCommutativeMonoid` | `cocycle_two_sphere_IsCommMonoid` | [Instance/Set/Simplicial/Cocycle/SphereGroup.v](../../theories/Instance/Set/Simplicial/Cocycle/SphereGroup.v) |
| `cocycle_kan_IsCommutativeMonoid` | `cocycle_kan_IsCommMonoid` | [Instance/Set/Simplicial/Cocycle/SphereKanGroup.v](../../theories/Instance/Set/Simplicial/Cocycle/SphereKanGroup.v) |
| `MagmaFromExtension` | `MagmaOfExt` | [Algebra/Magma/Core.v](../../theories/Algebra/Magma/Core.v) |
| `MonoidFromExtension` | `MonoidOfExt` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `GroupFromExtension` | `GroupOfExt` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |
| `SemigroupFromProperty` | `SemigroupOfProperty` | [Algebra/Semigroup/Core.v](../../theories/Algebra/Semigroup/Core.v) |
| `mul_extension_inv_unique` | `mul_ext_inv_unique` | [Algebra/Monoid/Core.v](../../theories/Algebra/Monoid/Core.v) |
| `inv_extension_unique` | `inv_unique` | [Algebra/Group/Core.v](../../theories/Algebra/Group/Core.v) |

All 29 renamed Rocq source/client targets compile with the project switch
and `-j2`. Eleven full signature/assumption checks are closed; all eleven
retired names fail lookup. Exact reverse substitution restores every
pre-rename file, including the earlier uncommitted proof cleanup, and
imports are unchanged. This step remains uncommitted review work; it is
not pushed or submitted for integration.

Other extension families (category extension and DTT context extension)
and constructors outside the reviewed algebra hierarchy remain pending
bounded migrations. Ordinary English and descriptive local helper names
are retained.

The final local closeout passes 34 concrete changed-module and regression
targets; exact snapshot substitution, retired-name and map/link checks pass.
Existing closed assumption reports are reused for unchanged inputs. The
interrupted full build is not a pass. See the [dated review record](../history/BundledInterfaces.md#local-review-closeout-2026-11-16)
for coverage, evidence and the remaining full-library integration check.

The algebra chain now uses `MakeMagma` to store a whole setoid.
Each subsequent step uses a direct-parent packer generated by `extends`.
The earlier 11-name step records the intermediate spellings.

| Previous | Current constructor or packer | Parent view |
| --- | --- | --- |
| `MagmaOfExt`, `MagmaOfSetC` | `MakeMagma` | `MagmaToSetC` |
| `SemigroupOfProperty` | `SemigroupOfMagma` | `SemigroupToMagma` |
| `MonoidOfExt` | `MonoidOfSemigroup` | `MonoidToSemigroup` |
| `GroupOfExt` | `GroupOfMonoid` | `GroupToMonoid` |

Each call takes the chosen base and its additional witness explicitly. See the
[constructor design](../history/BundledInterfaces.md#named-algebra-record-constructors).

The parent-named constructor checkpoint passes 34 concrete targets and
19 closed temporary assumption/pattern/signature reports. The four retired
intermediary names fail lookup; no aliases remain. The semigroup proof
formatting supplied during review is preserved. Evidence:
`/tmp/hierarchy42-parent-constructors`; this is uncommitted local work,
with no full build, push or integration handoff.

## Groupoid parent and constructor

The user-authorized follow-up on `4788f85` migrates the complete `Gpd`
from `Class` to `Record` and applies these two names. This is a separate
bounded map, outside the 54-row algebra map and the historical abbreviation
batches. The intermediate `GpdOfCat` became `MakeGpd` in the
[Groupoid Minks package](#groupoid-minks-package). The current property is
`IsGpd C`. See the [structure follow-up](../history/BundledInterfaces.md#groupoid-record-follow-up).

| Previous | Current | Source |
| --- | --- | --- |
| `GpdC` | `GpdToCat` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `GpdFromProperty` | `MakeGpd` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |

Actual clients and the bundled-groupoid regression migrate together.
Sixteen concrete project-switch targets pass; nine temporary assumption
reports are closed. The two retired names fail lookup, and fixed-category
inverse theory remains byte-for-byte unchanged. The changes remain
uncommitted for user review, with no push or integration handoff.

## Groupoid interface names

The user expanded the pending groupoid review batch to use `IsGpd`,
`Gpd_isGpd` and `gpd_*` throughout the public family, including related instance
and Boolean model names. The exact 48-name map below is separate from the
two parent/constructor names above and the 54-row algebra map. Module paths
and ordinary English/Chinese prose retain their descriptive spelling.
Earlier statements that `IsGroupoid` was unchanged describe the pre-rename
checkpoints, not the current interface.

| Previous | Current | Source |
| --- | --- | --- |
| `BoolGroupoid` | `BoolGpd` | [Instance/Bool/Action.v](../../theories/Instance/Bool/Action.v) |
| `BoolGroupoid_IsGroupoid` | `BoolGpd_IsGpd` | [Instance/Bool/Action.v](../../theories/Instance/Bool/Action.v) |
| `CodiscreteCat_IsGroupoid` | `CodiscreteCat_IsGpd` | [Cat/Groupoid/Preorder.v](../../theories/Cat/Groupoid/Preorder.v) |
| `EqGpd_IsGroupoid` | `EqGpd_IsGpd` | [Instance/Set/Groupoid.v](../../theories/Instance/Set/Groupoid.v) |
| `FctCat_IsGroupoid` | `FctCat_IsGpd` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `IsGroupoid` | `IsGpd` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `IsoShape_IsGroupoid` | `IsoShape_IsGpd` | [Cat/Shape/Order.v](../../theories/Cat/Shape/Order.v) |
| `MonoidCat_IsGroupoid` | `MonoidOneObjCat_IsGpd` | [Algebra/Group/Category.v](../../theories/Algebra/Group/Category.v) |
| `PreorderCat_IsGroupoid` | `PreorderThinCat_IsGpd` | [Cat/Groupoid/Preorder.v](../../theories/Cat/Groupoid/Preorder.v) |
| `ProdCat_IsGroupoid` | `ProdCat_IsGpd` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `VtxCat_IsGroupoid` | `VtxCat_IsGpd` | [Instance/Set/Simplicial/Vertex/Horn2.v](../../theories/Instance/Set/Simplicial/Vertex/Horn2.v) |
| `equivalence_IsGroupoid` | `equivalence_IsGpd` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `fully_faithful_IsGroupoid` | `fully_faithful_IsGpd` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `groupoid_HasLeftDivision` | `gpd_HasLeftDivision` | [Cat/Groupoid/Division.v](../../theories/Cat/Groupoid/Division.v) |
| `groupoid_HasRightDivision` | `gpd_HasRightDivision` | [Cat/Groupoid/Division.v](../../theories/Cat/Groupoid/Division.v) |
| `groupoid_arrow_iso` | `gpd_arrow_iso` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_fmap_inv` | `gpd_fmap_inv` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `groupoid_fmap_iso` | `gpd_fmap_iso` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `groupoid_initial_diagram_iso` | `gpd_initial_diagram_iso` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `groupoid_inv` | `gpd_inv` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_comp` | `gpd_inv_comp` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_id` | `gpd_inv_id` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_inv` | `gpd_inv_inv` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_l` | `gpd_inv_l` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_proper` | `gpd_inv_proper` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_r` | `gpd_inv_r` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_resp` | `gpd_inv_resp` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inv_unique` | `gpd_inv_unique` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `groupoid_inverse_square` | `gpd_inverse_square` | [Cat/Groupoid/Star.v](../../theories/Cat/Groupoid/Star.v) |
| `groupoid_iso` | `gpd_iso` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `horn2_0_IsGroupoid` | `horn2_0_IsGpd` | [Instance/Set/Simplicial/Vertex/Horn2.v](../../theories/Instance/Set/Simplicial/Vertex/Horn2.v) |
| `horn2_2_IsGroupoid` | `horn2_2_IsGpd` | [Instance/Set/Simplicial/Vertex/Horn2.v](../../theories/Instance/Set/Simplicial/Vertex/Horn2.v) |
| `isGroupoid` | `Gpd_isGpd` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `left_division_IsGroupoid` | `left_division_IsGpd` | [Cat/Groupoid/Division.v](../../theories/Cat/Groupoid/Division.v) |
| `left_division_groupoid_iff` | `left_division_gpd_iff` | [Cat/Groupoid/Division.v](../../theories/Cat/Groupoid/Division.v) |
| `nerve_groupoid_eq_iff` | `nerve_gpd_eq_iff` | [Instance/Set/Simplicial/Nerve.v](../../theories/Instance/Set/Simplicial/Nerve.v) |
| `op_IsGroupoid` | `op_IsGpd` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |
| `outer_horn2_groupoid_iff` | `outer_horn2_gpd_iff` | [Instance/Set/Simplicial/Vertex/Horn2.v](../../theories/Instance/Set/Simplicial/Vertex/Horn2.v) |
| `retract_IsGroupoid` | `retract_IsGpd` | [Cat/Groupoid/Functor.v](../../theories/Cat/Groupoid/Functor.v) |
| `right_division_IsGroupoid` | `right_division_IsGpd` | [Cat/Groupoid/Division.v](../../theories/Cat/Groupoid/Division.v) |
| `right_division_groupoid_iff` | `right_division_gpd_iff` | [Cat/Groupoid/Division.v](../../theories/Cat/Groupoid/Division.v) |
| `vertex_groupoid_HasKanFillers` | `vertex_gpd_HasKanFillers` | [Instance/Set/Simplicial/Vertex/Kan.v](../../theories/Instance/Set/Simplicial/Vertex/Kan.v) |
| `vertex_groupoid_higher_HasFillers` | `vertex_gpd_higher_HasFillers` | [Instance/Set/Simplicial/Vertex/Kan.v](../../theories/Instance/Set/Simplicial/Vertex/Kan.v) |
| `vertex_groupoid_horn2_HasFillers` | `vertex_gpd_horn2_HasFillers` | [Instance/Set/Simplicial/Vertex/Filling.v](../../theories/Instance/Set/Simplicial/Vertex/Filling.v) |
| `vertex_kan_IsGroupoid` | `vertex_kan_IsGpd` | [Instance/Set/Simplicial/Vertex/Outer.v](../../theories/Instance/Set/Simplicial/Vertex/Outer.v) |
| `vertex_kan_groupoid_iff` | `vertex_kan_gpd_iff` | [Instance/Set/Simplicial/Vertex/Kan.v](../../theories/Instance/Set/Simplicial/Vertex/Kan.v) |
| `vertex_outer_horn2_IsGroupoid` | `vertex_outer_horn2_IsGpd` | [Instance/Set/Simplicial/Vertex/Outer.v](../../theories/Instance/Set/Simplicial/Vertex/Outer.v) |
| `vertex_outer_horn2_groupoid_iff` | `vertex_outer_horn2_gpd_iff` | [Instance/Set/Simplicial/Vertex/Outer.v](../../theories/Instance/Set/Simplicial/Vertex/Outer.v) |

The former complete-bundle helper `gpd_inv` is removed; that name now
belongs to the general inverse operation on a supplied category with
`IsGpd` evidence. Choice-sensitive bundle clients explicitly pass their
stored `Gpd_isGpd` witness. This retains one operation at the weakest layer,
with no forwarding alias. All changes remain uncommitted for review.

The final naming batch passes 28 concrete targets and 48 closed public
signature/assumption reports; all 48 retired-name checks pass. Twenty ordinary
clients are exact substitutions; the core and bundle regression additionally
consolidate inverse access. Evidence: `/tmp/hierarchy42-gpd-names`. No full
build, commit, push or integration handoff is included.

## Division names

After the 48-name groupoid-family checkpoint above, the user approved
`Div` / `div` with right/left suffixes `R` / `L` and `_r` / `_l`. The nine
exact changes below include six intermediate targets from that earlier
checkpoint and three additional division-interface names. The earlier map
remains a historical step; this table specifies the current division names.
The `Division.v` path and descriptive prose are unchanged. No aliases remain.

| Previous | Current |
| --- | --- |
| `HasRightDivision` | `HasDivR` |
| `HasLeftDivision` | `HasDivL` |
| `right_division` | `div_r` |
| `gpd_HasRightDivision` | `gpd_HasDivR` |
| `gpd_HasLeftDivision` | `gpd_HasDivL` |
| `right_division_IsGpd` | `div_r_IsGpd` |
| `left_division_IsGpd` | `div_l_IsGpd` |
| `right_division_gpd_iff` | `div_r_gpd_iff` |
| `left_division_gpd_iff` | `div_l_gpd_iff` |

`HasDivL C` remains `HasDivR (C^op)` by definition. The ordinary word
right/left specifies which factor is divided; `_resp` remains the suffix
for respectful maps. All declarations are in
[Cat/Groupoid/Division.v](../../theories/Cat/Groupoid/Division.v); the horn client
[Vertex/Horn2.v](../../theories/Instance/Set/Simplicial/Vertex/Horn2.v) migrates
with the same equations and witnesses. This remains uncommitted review work.

This nine-name step passes six concrete targets, nine full public
signature/retired-name checks and ten closed temporary assumption reports
including the opposite-definition identity. Both Rocq files are exact
substitutions. Evidence: `/tmp/hierarchy42-div-names`; uncommitted for review.

User review of the groupoid/division batch is complete and a local
checkpoint commit is authorized. Earlier uncommitted-status notes retain
their historical meaning. The recorded targeted checks are reused for
unchanged inputs; this does not claim full-library integration acceptance.

### Division rings

Use `DivRing` in identifiers and “division ring” in prose. The declaration
in [Algebra/Ring/Division.v](../../theories/Algebra/Ring/Division.v)
also determines the constructor, projections, views and packers below.
The name `DivRingCat` is reserved for a future category of division rings.

| Previous | Current |
| --- | --- |
| `DivisionRing` | `DivRing` |
| `MakeDivisionRing` | `MakeDivRing` |
| `DivisionRingOfRing` | `DivRingOfRing` |
| `DivisionRingToMagma` | `DivRingToMagma` |
| `DivisionRingToMonoid` | `DivRingToMonoid` |
| `DivisionRingToRing` | `DivRingToRing` |
| `DivisionRingToRng` | `DivRingToRng` |
| `DivisionRingToSemigroup` | `DivRingToSemigroup` |
| `DivisionRingToSetC` | `DivRingToSetC` |
| `DivisionRing_hasAdd` | `DivRing_hasAdd` |
| `DivisionRing_hasMul` | `DivRing_hasMul` |
| `DivisionRing_hasNeg` | `DivRing_hasNeg` |
| `DivisionRing_hasOne` | `DivRing_hasOne` |
| `DivisionRing_hasReciprocal` | `DivRing_hasReciprocal` |
| `DivisionRing_hasZero` | `DivRing_hasZero` |
| `DivisionRing_isAddAssoc` | `DivRing_isAddAssoc` |
| `DivisionRing_isAddComm` | `DivRing_isAddComm` |
| `DivisionRing_isDistrib` | `DivRing_isDistrib` |
| `DivisionRing_isSemigroup` | `DivRing_isSemigroup` |
| `FieldOfDivisionRing` | `FieldOfDivRing` |
| `FieldToDivisionRing` | `FieldToDivRing` |

The local library and regression builds passed. A separate Rocq check
confirmed that the two paths from `Field` to `Ring` through `DivRing` and
`CommRing` still agree by reduction.

## Adj and Of follow-up

The user authorized completing the remaining `Adj` / `adj` family together
with the reviewed `From → Of` constructors. The exact 34-name table below
includes mathematical declarations and their directly named regression
helpers. Earlier tables that retained descriptive `adjunction_*` names are
historical checkpoints superseded for these reviewed entries. `adjunct`
and `unadjunct` retain their distinct Hom-transposition meaning; their
`from_hom` helpers become `of_hom`. Module paths and ordinary prose do not
change. This step is implemented alongside the first `Cat` Record slice,
without compatibility aliases. The user approved saving the reviewed work
as a local checkpoint; no push or integration handoff is included.

| Previous | Current | Source |
| --- | --- | --- |
| `AdjFromHom` | `AdjOfHom` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `ClosFromUniversal` | `ClosOfUniversal` | [Set/Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `FreeObjFromUniversal` | `FreeObjOfUniversal` | [Cat/FreeObject/Core.v](../../theories/Cat/FreeObject/Core.v) |
| `IdentityFromAdjunction` | `IdentityOfAdj` | [tests/Computations.v](../../tests/Computations.v) |
| `adjunct_from_hom` | `adjunct_of_hom` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_free_roundtrip_iso` | `adj_free_roundtrip_iso` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `adjunction_hom_iso` | `adj_hom_iso` | [Instance/Set/Adjunction.v](../../theories/Instance/Set/Adjunction.v) |
| `adjunction_hom_nat_iso` | `adj_hom_nat_iso` | [Instance/Set/Adjunction.v](../../theories/Instance/Set/Adjunction.v) |
| `adjunction_kleisli_fully_faithful` | `adj_kleisli_fully_faithful` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `adjunction_kleisli_unadjunct_comp` | `adj_kleisli_unadjunct_comp` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `adjunction_monad_mul` | `adj_monad_mul` | [Cat/Monad/Adjunction.v](../../theories/Cat/Monad/Adjunction.v) |
| `adjunction_β` | `adj_β` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `adjunction_η` | `adj_η` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |
| `free_adjunction_counit` | `free_adj_counit` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `free_adjunction_unit` | `free_adj_unit` | [Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `generator_adjunction_counit_iso` | `generator_adj_counit_iso` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `generator_adjunction_unit_iso` | `generator_adj_unit_iso` | [Cat/Diagram/Generator.v](../../theories/Cat/Diagram/Generator.v) |
| `high_eq_adjunction_hom` | `high_eq_adj_hom` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_colimit_adjunction` | `high_eq_colimit_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_exponential_adjunction` | `high_eq_exp_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_limit_adjunction` | `high_eq_limit_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `kleisli_adjunction_counit` | `kleisli_adj_counit` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `kleisli_adjunction_triangle_l` | `kleisli_adj_triangle_l` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `kleisli_adjunction_triangle_r` | `kleisli_adj_triangle_r` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `kleisli_adjunction_unit` | `kleisli_adj_unit` | [Cat/Monad/Kleisli.v](../../theories/Cat/Monad/Kleisli.v) |
| `low_eq_adjunction_hom` | `low_eq_adj_hom` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_colimit_adjunction` | `low_eq_colimit_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_exponential_adjunction` | `low_eq_exp_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_limit_adjunction` | `low_eq_limit_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `mixed_adjunction_comp` | `mixed_adj_comp` | [tests/Universes.v](../../tests/Universes.v) |
| `mixed_free_adjunction` | `mixed_free_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `preorder_adjunction_correspondence` | `preorder_adj_correspondence` | [Cat/Logic/Adjunction.v](../../theories/Cat/Logic/Adjunction.v) |
| `separated_closure_adjunction` | `separated_closure_adj` | [tests/relations/Closure.v](../../tests/relations/Closure.v) |
| `unadjunct_from_hom` | `unadjunct_of_hom` | [Cat/Adjunction.v](../../theories/Cat/Adjunction.v) |

## LiftT constructor

Single-field universe wrappers now have the explicit constructor `Lift`.
Use `Lift x` for a value or equality witness. The wrapper type,
projection `lower` and independent universe bounds are unchanged; no
compatibility alias for the autogenerated constructor is retained.
Native map recovery is exposed separately as `unlift_resp` / `f^↓S`.

| Previous | Current | Source |
| --- | --- | --- |
| `Build_LiftT` | `Lift` | [Set/Core.v](../../theories/Set/Core.v) |

## Selected components and generated views

| Previous use | Current use | Source |
| --- | --- | --- |
| `matching_value a i` | `a i` via `SieveMatchingToMatchingValues` | [Sieve/Matching.v](../../theories/Cat/Presheaf/Sieve/Matching.v) |
| `mor m` | `MonoToHom m`, or `m` at the expected Hom type | [Cat/Morphism.v](../../theories/Cat/Morphism.v) |
| `Build_Mono X Y f H` | `MakeMono f {\|mor_mono := H\|}` | [Cat/Morphism.v](../../theories/Cat/Morphism.v) |
| `object_of_Sub m` for `m : X ↣ Y` | Use the domain `X` directly. A subobject coerces to its own domain. | [Cat/Morphism.v](../../theories/Cat/Morphism.v) |
| `sub s` | `SubToCat_objects s`, or `s` at the expected object type | [Cat/Morphism.v](../../theories/Cat/Morphism.v) |
| `sub_mono _ s` | `sub_mono s`, or `s` at the expected Mono or Hom type | [Cat/Morphism.v](../../theories/Cat/Morphism.v) |
| `Build_Sub X A m` | `MakeSub A {\|sub_mono := m\|}` | [Cat/Morphism.v](../../theories/Cat/Morphism.v) |
| `SubFactorPreorder X` | The inferred `Sub_le_PreOrder` instance for `Sub_le X` | [Cat/Morphism.v](../../theories/Cat/Morphism.v) |
| `@Vtx G` | `G` as a type, or `Graph_carrier G` | [Graph/Core.v](../../theories/Graph/Core.v) |
| `@Edge G x y` | `x →[G] y` | [Graph/Core.v](../../theories/Graph/Core.v) |
| `@EdgeSet G x y` | `EdgeSet x y` for `x y : G` | [Graph/Core.v](../../theories/Graph/Core.v) |
| `Build_Graph V E` | `MakeGraph V {\|EdgeSet := E\|}` | [Graph/Core.v](../../theories/Graph/Core.v) |
| `is_closure R c` | `IsClos R c`, with named monotonicity, inflation and flattening witnesses | [Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `closure_map R c`, `closure_laws R c` | `c` as a function (or `ClosToClosMap c`), `Clos_isClos c` | [Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `Build_Clos X R c laws` | `MakeClos c laws` with `laws : IsClos R c` | [Closure/Core.v](../../theories/Set/Closure/Core.v) |
| `fam X A` | `A` as a function, or `FamSToFibers A` | [Fam/Core.v](../../theories/Instance/Set/Fam/Core.v) |
| `Build_FamS X F t i c` | `MakeFamS F {\|transpS := t; transpS_id := i; transpS_comp := c\|}` | [Fam/Core.v](../../theories/Instance/Set/Fam/Core.v) |
| `fam_map f` | `f` as a function, or `FamMapToFiberMaps f` | [Fam/Fixed.v](../../theories/Instance/Set/Fam/Fixed.v) |
| `Build_FamMap X A B f n` | `MakeFamMap f {\|fam_map_naturality := n\|}` | [Fam/Fixed.v](../../theories/Instance/Set/Fam/Fixed.v) |
| `famC_base U`, `famC_fam U` | `U` at `SetC` or `FamS U`, respectively | [Fam/Cat.v](../../theories/Instance/Set/Fam/Cat.v) |
| `Build_FamC X A` | `FixedFamC A` | [Fam/Cat.v](../../theories/Instance/Set/Fam/Cat.v) |
| `famF_base f` | `f` at the base map type, or `FamFToFunS_resp f` | [Fam/Cat.v](../../theories/Instance/Set/Fam/Cat.v) |
| `famF_fam f`, `famF_naturality f` | `fiber_map f`, `fam_map_naturality (fiber_map f)` | [Fam/Cat.v](../../theories/Instance/Set/Fam/Cat.v) |
| `Build_FamF U V f m n` | `MakeFamF f {\|fiber_map := MakeFamMap m {\|fam_map_naturality := n\|}\|}` | [Fam/Cat.v](../../theories/Instance/Set/Fam/Cat.v) |
| `section s` | `s` as a function, or `SectionS_respToSectionValues s` | [Fam/Section.v](../../theories/Instance/Set/Fam/Section.v) |
| `Build_SectionS_resp X A s p` | `MakeSectionS_resp s {\|section_proper := p\|}` | [Fam/Section.v](../../theories/Instance/Set/Fam/Section.v) |
| `section_map φ`, `section_map_over φ f` | `section_map_resp φ`, `section_map_over_resp φ f` with the same action notation | [Fam/SectionMap.v](../../theories/Instance/Set/Fam/SectionMap.v) |
| `vertex_map D` | `D` as a function, or `GraphMapToVtxMap D` | [Graph/Morphism.v](../../theories/Graph/Morphism.v) |
| `Build_GraphMap G H f m` | `MakeGraphMap f {\|edge_map := m\|}` at `G →G H` | [Graph/Morphism.v](../../theories/Graph/Morphism.v) |
| `slice_map f` | `SliceHomToHom f`, or `f` at the expected Hom type | [Slice/Core.v](../../theories/Cat/Slice/Core.v) |
| `element_map_base P f` | `ElementMapToHom f`, or `f` at the expected Hom type | [Presheaf/Elements.v](../../theories/Cat/Presheaf/Elements.v) |
| `element_map_eq P f` | `element_map_eq f` | [Presheaf/Elements.v](../../theories/Cat/Presheaf/Elements.v) |
| `ElementsBaseF_HasCartesianLift` | `ElementsBaseF_HasCartLift` | [Presheaf/Elements.v](../../theories/Cat/Presheaf/Elements.v) |
| `MakeContextMap T X Y square` | `ContextMapOfArrowHom T X Y square` | [DTT/Comprehension.v](../../theories/DTT/Comprehension.v) |
| `NatOfComponents` on a raw function and proof | `MakeNat` on the two components, or `NatOfComponents` on a packed family and its naturality | [Cat/Natural.v](../../theories/Cat/Natural.v) |

## Nat records and direct N constructions

On `828db11`, the user approved using direct `IdN` / `CompN` names and
`CartCat`. The original record constructor `NatOfComponents` is now the
generated packing function from `Components`. `IdN`, `CompN`, `InvN`, `WhiskerLN`,
`WhiskerRN`, `HCompN` and `OpN` are the construction definitions
themselves. The former `idN` notation and default transformation instances
are removed. Laws and the naturality field use the reviewed `nat_*`
names; genuine equivalence instances keep their subject/Class names.
The prism family is renamed together, including its boundary transformation.

The 40 rows below name 39 distinct current declarations because the old
definition and notation both become `IdN`. The autogenerated cartesian
constructor is included. Older tables retaining these names are historical
checkpoints, superseded only for these reviewed entries. Module paths,
ordinary mathematical prose, `⇒`, `≈N`, `≅N` and composition notation
are unchanged. `CartCat C` remains the current fixed-category choice
class: this is its naming migration, not its later complete-bundle change.
Parent views become `CartCatToCat` and `CCCToCartCat`, with the same
selected terminal object, products and exponentials. No compatibility
aliases are added.

| Previous | Current | Source |
| --- | --- | --- |
| `Build_CartesianCat` | `Build_CartCat` | [Cat/Cartesian/Core.v](../../theories/Cat/Cartesian/Core.v) |
| `CCCC` | `CCCToCartCat` | [Cat/CCC/Core.v](../../theories/Cat/CCC/Core.v) |
| `CartesianC` | `CartCatToCat` | [Cat/Cartesian/Core.v](../../theories/Cat/Cartesian/Core.v) |
| `CartesianCat` | `CartCat` | [Cat/Cartesian/Core.v](../../theories/Cat/Cartesian/Core.v) |
| `Gluing_CartesianCat` | `Gluing_CartCat` | [Cat/Gluing/Cartesian.v](../../theories/Cat/Gluing/Cartesian.v) |
| `NatIso_inv` | `InvN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `NatIso_inv_NatIso` | `nat_inv_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `NatIso_is_iso` | `nat_iso_is_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `NaturalPrismBoundaryN` | `NatPrismBoundaryN` | [Cat/Diagram/PrismReconstruction.v](../../theories/Cat/Diagram/PrismReconstruction.v) |
| `NaturalPrismF` | `NatPrismF` | [Cat/Diagram/Prism.v](../../theories/Cat/Diagram/Prism.v) |
| `NaturalPrismN` | `NatPrismN` | [Cat/Diagram/PrismReconstruction.v](../../theories/Cat/Diagram/PrismReconstruction.v) |
| `hasCartesian` | `hasCartCat` (historical Freyd field, retired) | [Cat/Computational/Freyd.v](../../theories/Cat/Computational/Freyd.v) |
| `idN` | `IdN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `is_NatIso_of` | `is_nat_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `is_iso_NatIso` | `is_iso_nat_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `iso_NatIso` | `fct_iso_iff_nat_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `mkNat` | `NatOfComponents` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_h` | `HCompN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_h_NatIso` | `nat_hcomp_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_h_alt` | `nat_hcomp_alt` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_h_id` | `nat_hcomp_id` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_h_interchange` | `nat_hcomp_interchange` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_h_proper` | `nat_hcomp_proper` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_v` | `CompN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_v_NatIso` | `nat_comp_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_comp_v_proper` | `nat_comp_proper` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_id` | `IdN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_id_NatIso` | `nat_id_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_naturality` | `nat_naturality` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_op` | `OpN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_op_NatIso` | `nat_op_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_op_comp_v` | `nat_op_comp` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_op_id` | `nat_op_id` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_op_proper` | `nat_op_proper` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_whisker_l` | `WhiskerLN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_whisker_l_NatIso` | `nat_whisker_l_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_whisker_l_proper` | `nat_whisker_l_proper` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_whisker_r` | `WhiskerRN` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_whisker_r_NatIso` | `nat_whisker_r_iso` | [Cat/Natural.v](../../theories/Cat/Natural.v) |
| `nt_whisker_r_proper` | `nat_whisker_r_proper` | [Cat/Natural.v](../../theories/Cat/Natural.v) |

## Packed cartesian and topos chain

The `ca985e0` follow-up makes `CartCat`, `CCC`, `Topos` and `ETCS`
complete records without category parameters. `CartCat` now stores a
whole `Cat`. The three stronger structures share their parent's fields
through `extends`. The following names supersede their earlier
entries; there are no compatibility aliases. See
[the hierarchy guide](../history/BundledInterfaces.md#packed-cartesian-and-topos-hierarchy)
for selected dependencies, fixed-data clients and universe boundaries.

| Previous | Current | Source |
| --- | --- | --- |
| `Build_CartCat` | `MakeCartCat` | [Cartesian/Core.v](../../theories/Cat/Cartesian/Core.v) |
| `CartCatOfCat` | `MakeCartCat` | [Cartesian/Core.v](../../theories/Cat/Cartesian/Core.v) |
| `Build_CCC` | `CCCOfCartCat` | [CCC/Core.v](../../theories/Cat/CCC/Core.v) |
| `Build_Topos` | `ToposOfCCC` | [Topos/Core.v](../../theories/Topos/Core.v) |
| `Build_ETCS` | `ETCSOfTopos` | [Topos/ETCS.v](../../theories/Topos/ETCS.v) |
| `ToposC` | `ToposToCCC` | [Topos/Core.v](../../theories/Topos/Core.v) |
| `ETCSC` | `ETCSToTopos` | [Topos/ETCS.v](../../theories/Topos/ETCS.v) |

The fixed-category Freyd field `hasCartCat` is removed. Its terminal and
product selections are retained separately as `hasValueTerminal` and
`hasValueProduct`; this changes the presentation, not their mathematical
requirements. Complete-model choices remain explicitly enabled.

## CCC theory module organization

The following module moves group constructions by their mathematical
role. Clients and source links move together, with no compatibility modules.

| Previous module | Current module |
| --- | --- |
| `Cat.CCC` | `Cat.CCC.Core` |
| `Cat.Functor.Closed` | `Cat.CCC.Functor` |
| `Cat.Functor.ProductPreservation` | `Cat.Functor.Product` |
| `Cat.Functor.ComparisonNaturality` | `Cat.Functor.Product` for `preserved_product_inv_boundary`, `Cat.Functor.Exponential` for `exp_cmp_natural` and `exp_cmp_boundary` |
| `Cat.Functor.ExponentialComparison`, `Cat.Functor.ExponentialPreservation` | `Cat.Functor.Exponential` |
| `Cat.Functor.Uncurry`, `Cat.Functor.OppositeProduct`, `Cat.Functor.IndexReversal` | `Cat.Functor.Bifct` |
| `Cat.Functor.RelationGluing` | `Instance.Set.RelationGluing` |

In [Cat/Functor/Bifct.v](../../theories/Cat/Functor/Bifct.v) the two
transformation renames also apply with the suffixes `_proper`, `_id`,
`_comp` and `_NatIso`. The names of the uncurrying operations and
`ProductOpF` stay unchanged.

| Previous identifier | Current identifier |
| --- | --- |
| `BifunctorOpF` | `BifctOpF` |
| `bifunctor_op_nt` | `bifct_op_nt` |
| `BifunctorIndexOpF` | `BifctIndexOpF` |
| `bifunctor_index_op_nt` | `bifct_index_op_nt` |

The three general wrappers `functor_exponential_comparison`, `functor_curry`
and `functor_eval` move from the former Closed module to
`Cat.Functor.Exponential`. Their weaker hypotheses and public
names remain; the comparison is a transparent view of the existing
`preserved_exponential_comparison` construction.

New declarations in `Cat.CCC.Category` are `CCCFctEq`,
`CCCFctEq_Equivalence`, `CCCFctS`, `CCCCat`, `CCCForgetF` and
`ccc_forget_faithful`. `CCCCat` concatenates `CCC` and
`Cat` (four leading Cs); the forgetful functor uses the subject prefix
and `F` suffix. No alternative spelling or extra notation is introduced.

## Cartesian/CCC functor records and fct/exp names

This local follow-up starts at `8aa3506`. `CartFct` and `CCCFct` are
complete records. Their primary parent views are `CCCFctToCartFct` and
`CartFctToFct`.
`MakeCartFct` is now the direct record constructor, replacing the old
preservation adapter. `CCCFctOfCartFct` directly extends a supplied cartesian
functor; `CCCFctOfIsCCCF` packages fixed-functor `IsCCCF` evidence. The two
presentations share their selected cartesian witnesses by conversion.
`IsCartF` and `IsCCCF` remain fixed-functor property classes. Complete
structured functors are supplied explicitly, not selected by importing models.

The exact six structural renames and 228 fct/exp identifier renames are
listed below, including actual test clients and local helpers. Replace
snake-case `functor` and `exponential` segments by `fct` and `exp`.
Use `cmp` for the reviewed exponential-comparison family, `fmap` for arrow
maps, `F` for concrete functor
suffixes, `HasExponential` and `CCC_hasExponential` for the existing choice
interface/field, and all module paths. Ordinary English prose and unreviewed
compound families such as `bifunctor_*` remain unchanged. No compatibility
aliases are introduced. The `isCartF` row below refers to the former
projection in `Cat.CCC.Functor`. The later `CartFct` field is covered by
the [component split](#cartesian-functor-components).

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `CartF` | `CartFctToFct` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CCCF` | `CCCFctToCartFct` | [theories/Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `cartesian_isCartF` | `CartFctToIsCartF` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `isCartF` | `IsCCCF_preservesTerminal`, `IsCCCF_preservesProduct` | [theories/Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `CartFctOfFct` | `CartFctOfIsCartF` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CartFctFromPreservation` | `CartFctOfIsCartF` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `CCCFctOfFct` | `CCCFctOfIsCCCF` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `CCCFct_IsCCCF` | `CCCFctToIsCCCF` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `ccc_isCartF` | `IsCCCF_preservesTerminal`, `IsCCCF_preservesProduct` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `ccc_fct_exp` | `fct_exp` | [Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `CCCFctFromPreservation` | `CCCFctOfIsCCCF` | [theories/Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `boolean_vertex_functor_round_trip` | `boolean_vertex_fct_round_trip` | [theories/Instance/Bool/Nerve.v](../../theories/Instance/Bool/Nerve.v) |
| `bundled_ccc_exponential_inverse_computes` | `bundled_ccc_exp_inverse_computes` | [tests/Computations.v](../../tests/Computations.v) |
| `bundled_functor_curry` | `bundled_fct_curry` | [tests/Interfaces.v](../../tests/Interfaces.v) |
| `cartesian_exponential_computes` | `cartesian_exp_computes` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `ccc_functor_exponential` | `fct_exp` | [theories/Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `comparison_unit_exponential_law` | `comparison_unit_exp_law` | [tests/gluing/ComparisonNaturality.v](../../tests/gluing/ComparisonNaturality.v) |
| `composition_empty_exponential_law` | `composition_empty_exp_law` | [tests/gluing/ComparisonComposition.v](../../tests/gluing/ComparisonComposition.v) |
| `composition_readers_exponential_law` | `composition_readers_exp_law` | [tests/gluing/ComparisonComposition.v](../../tests/gluing/ComparisonComposition.v) |
| `ctx_exponential` | `ctx_exp` | [theories/STLC/Exponential.v](../../theories/STLC/Exponential.v) |
| `discrete_functor_nat_iso` | `discrete_fct_nat_iso` | [theories/Cat/Diagram/Discrete.v](../../theories/Cat/Diagram/Discrete.v) |
| `empty_constant_exponential_comparison` | `empty_constant_exp_cmp` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `exponential_adjunct` | `exp_adjunct` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_app_comp` | `exp_app_comp` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_app_dimap` | `exp_app_dimap` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_app_proper` | `exp_app_proper` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_app_β` | `exp_app_β` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_app_η` | `exp_app_η` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_binary_apply` | `exp_binary_apply` | [theories/Cat/Exponential/Context.v](../../theories/Cat/Exponential/Context.v) |
| `exponential_comp` | `exp_comp` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_comp_app` | `exp_comp_app` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_comp_assoc` | `exp_comp_assoc` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_comp_id_l` | `exp_comp_id_l` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_comp_id_r` | `exp_comp_id_r` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_comp_proper` | `exp_comp_proper` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_comp_sub` | `exp_comp_sub` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_comparison_large_equality` | `exp_cmp_large_equality` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `exponential_comparison_small_equality` | `exp_cmp_small_equality` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `exponential_curry_comp_l` | `exp_curry_comp_l` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_curry_comp_r` | `exp_curry_comp_r` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_curry_dimap` | `exp_curry_dimap` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_curry_eq_iff` | `exp_curry_eq_iff` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_curry_eval` | `exp_curry_eval` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_curry_iff` | `exp_curry_iff` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_curry_proper` | `exp_curry_proper` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_curry_resp` | `exp_curry_resp` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_curry_twice` | `exp_curry_twice` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_curry_twice_proper` | `exp_curry_twice_proper` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_curry_twice_β` | `exp_curry_twice_β` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_curry_twice_η` | `exp_curry_twice_η` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_curry_unique` | `exp_curry_unique` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_dimap` | `exp_dimap` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_dimap_comp` | `exp_dimap_comp` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_dimap_eval` | `exp_dimap_eval` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_dimap_id` | `exp_dimap_id` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_dimap_id_r` | `exp_dimap_id_r` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_dimap_proper` | `exp_dimap_proper` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_eval_equiv` | `exp_eval_equiv` | [theories/Cat/Exponential/Transport.v](../../theories/Cat/Exponential/Transport.v) |
| `exponential_expand` | `exp_expand` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_expand_comp` | `exp_expand_comp` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_expand_proper` | `exp_expand_proper` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_expand_resp` | `exp_expand_resp` | [theories/Instance/Set/ExponentialHom.v](../../theories/Instance/Set/ExponentialHom.v) |
| `exponential_ext` | `exp_ext` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_ext_iso` | `exp_ext_iso` | [theories/Cat/Exponential/Transport.v](../../theories/Cat/Exponential/Transport.v) |
| `exponential_fixed_nat_iso` | `exp_fixed_nat_iso` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_flatten` | `exp_flatten` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_flatten_comp` | `exp_flatten_comp` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_flatten_map` | `exp_flatten_map` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_flatten_proper` | `exp_flatten_proper` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_flatten_resp` | `exp_flatten_resp` | [theories/Instance/Set/ExponentialHom.v](../../theories/Instance/Set/ExponentialHom.v) |
| `exponential_flatten_β` | `exp_flatten_β` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_flatten_η` | `exp_flatten_η` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_hom_iso` | `exp_hom_iso` | [theories/Instance/Set/ExponentialHom.v](../../theories/Instance/Set/ExponentialHom.v) |
| `exponential_hom_nat_iso` | `exp_hom_nat_iso` | [theories/Instance/Set/ExponentialHom.v](../../theories/Instance/Set/ExponentialHom.v) |
| `exponential_id` | `exp_id` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_id_app` | `exp_id_app` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_id_comp` | `exp_id_comp` | [theories/Cat/Exponential/InternalHom.v](../../theories/Cat/Exponential/InternalHom.v) |
| `exponential_iso` | `exp_iso` | [theories/Cat/Exponential/Transport.v](../../theories/Cat/Exponential/Transport.v) |
| `exponential_iso_eval` | `exp_iso_eval` | [theories/Cat/Exponential/Transport.v](../../theories/Cat/Exponential/Transport.v) |
| `exponential_iterated_comp` | `exp_iterated_comp` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_iterated_curry` | `exp_iterated_curry` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_iterated_hom_iso` | `exp_iterated_hom_iso` | [theories/Instance/Set/ExponentialHom.v](../../theories/Instance/Set/ExponentialHom.v) |
| `exponential_iterated_iso` | `exp_iterated_iso` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_iterated_nat_iso` | `exp_iterated_nat_iso` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_map` | `exp_map` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_map_comp` | `exp_map_comp` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_map_id` | `exp_map_id` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_map_proper` | `exp_map_proper` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_name` | `exp_name` | [theories/Cat/Exponential/Context.v](../../theories/Cat/Exponential/Context.v) |
| `exponential_name_app` | `exp_name_app` | [theories/Cat/Exponential/Context.v](../../theories/Cat/Exponential/Context.v) |
| `exponential_name_id` | `exp_name_id` | [theories/Cat/Exponential/Context.v](../../theories/Cat/Exponential/Context.v) |
| `exponential_name_proper` | `exp_name_proper` | [theories/Cat/Exponential/Context.v](../../theories/Cat/Exponential/Context.v) |
| `exponential_preserves_equalizer` | `exp_preserves_equalizer` | [theories/Cat/Limit/Exponential.v](../../theories/Cat/Limit/Exponential.v) |
| `exponential_preserves_limit` | `exp_preserves_limit` | [theories/Cat/Limit/Exponential.v](../../theories/Cat/Limit/Exponential.v) |
| `exponential_preserves_product` | `exp_preserves_product` | [theories/Cat/Limit/Exponential.v](../../theories/Cat/Limit/Exponential.v) |
| `exponential_preserves_pullback` | `exp_preserves_pullback` | [theories/Cat/Limit/Exponential.v](../../theories/Cat/Limit/Exponential.v) |
| `exponential_preserves_terminal` | `exp_preserves_terminal` | [theories/Cat/Limit/Exponential.v](../../theories/Cat/Limit/Exponential.v) |
| `exponential_product_app` | `exp_product_app` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_curry` | `exp_product_curry` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_eval` | `exp_product_eval` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_inv_curry` | `exp_product_inv_curry` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_iso` | `exp_product_iso` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_nat_iso` | `exp_product_nat_iso` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_natural` | `exp_product_natural` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_β1` | `exp_product_β1` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_product_β2` | `exp_product_β2` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_terminal_iso` | `exp_terminal_iso` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_transport` | `exp_transport` | [theories/Cat/Exponential/Transport.v](../../theories/Cat/Exponential/Transport.v) |
| `exponential_unadjunct` | `exp_unadjunct` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_uncurry_app` | `exp_uncurry_app` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_uncurry_comp_l` | `exp_uncurry_comp_l` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_uncurry_comp_r` | `exp_uncurry_comp_r` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_uncurry_dimap` | `exp_uncurry_dimap` | [theories/Cat/Exponential/Functor.v](../../theories/Cat/Exponential/Functor.v) |
| `exponential_uncurry_eq_iff` | `exp_uncurry_eq_iff` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_uncurry_proper` | `exp_uncurry_proper` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_uncurry_resp` | `exp_uncurry_resp` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_uncurry_twice` | `exp_uncurry_twice` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_uncurry_twice_comp` | `exp_uncurry_twice_comp` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_uncurry_twice_ext` | `exp_uncurry_twice_ext` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_uncurry_twice_proper` | `exp_uncurry_twice_proper` | [theories/Cat/Exponential/Currying.v](../../theories/Cat/Exponential/Currying.v) |
| `exponential_unit_eval` | `exp_unit_eval` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_unit_eval_curry` | `exp_unit_eval_curry` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_unit_iso` | `exp_unit_iso` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_unit_name` | `exp_unit_name` | [theories/Cat/Exponential/Context.v](../../theories/Cat/Exponential/Context.v) |
| `exponential_unit_nat_iso` | `exp_unit_nat_iso` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_unit_natural` | `exp_unit_natural` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_unit_product` | `exp_unit_product` | [theories/Cat/Exponential/Laws.v](../../theories/Cat/Exponential/Laws.v) |
| `exponential_unit_then` | `exp_unit_then` | [theories/Cat/Exponential/Context.v](../../theories/Cat/Exponential/Context.v) |
| `exponential_universal` | `exp_universal` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_β` | `exp_β` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `exponential_η` | `exp_η` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `forward_vertex_functor_set` | `forward_vertex_fct_set` | [tests/Universes.v](../../tests/Universes.v) |
| `free_functor_choice_iso` | `free_fct_choice_iso` | [theories/Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `free_functor_unit` | `free_fct_unit` | [theories/Cat/FreeObject/Adjunction.v](../../theories/Cat/FreeObject/Adjunction.v) |
| `FctOfMaps` | `MakeFct` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `F0` | `fobj` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `F1` | `fmap` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `Fct_IsFct` | `isFct` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `fct_map_comp` | `fmap_comp` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `fct_map_id` | `fmap_id` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `fct_map_proper` | `fmap_proper` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `fct_comp` | `fmap_comp` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `fct_id` | `fmap_id` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `fct_fmap_proper` | `fmap_proper` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_comp` | `fmap_comp` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_curry` | `fct_curry` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `functor_eval` | `fct_eval` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `functor_exponential` | `fct_exp` | [theories/Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `functor_exponential_comparison` | `fct_exp_cmp` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `functor_exponential_comparison_comp` | `fct_exp_cmp_comp` | [theories/Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `functor_fmap_proper` | `fmap_proper` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_fully_faithful_iff_hom_iso` | `fct_fully_faithful_iff_hom_iso` | [theories/Instance/Set/Hom.v](../../theories/Instance/Set/Hom.v) |
| `functor_id` | `fmap_id` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_is_iso` | `fct_is_iso` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_op_essentially_surjective` | `fct_op_essentially_surjective` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_op_full` | `fct_op_full` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_pair` | `fct_pair` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `functor_postcomp_proper` | `fct_postcomp_proper` | [theories/Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `functor_postcomp_resp` | `fct_postcomp_resp` | [theories/Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `functor_precomp_proper` | `fct_precomp_proper` | [theories/Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `functor_precomp_resp` | `fct_precomp_resp` | [theories/Instance/Set/Functor.v](../../theories/Instance/Set/Functor.v) |
| `functor_product` | `fct_product` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `functor_product_inv` | `fct_product_inv` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `functor_product_inv_comp` | `fct_product_inv_comp` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `functor_product_inv_natural` | `fct_product_inv_natural` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `functor_product_inv_β` | `fct_product_inv_β` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `functor_product_iso` | `fct_product_iso` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `functor_reflects_iso` | `fct_reflects_iso` | [theories/Cat/Functor/Core.v](../../theories/Cat/Functor/Core.v) |
| `functor_terminal` | `fct_terminal` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `generator_functor` | `generator_fct` | [theories/Cat/Shape/Finite.v](../../theories/Cat/Shape/Finite.v) |
| `gluing_exponential_base` | `gluing_exp_base` | [theories/Cat/Gluing/Exponential.v](../../theories/Cat/Gluing/Exponential.v) |
| `gluing_exponential_base_eval` | `gluing_exp_base_eval` | [theories/Cat/Gluing/Exponential.v](../../theories/Cat/Gluing/Exponential.v) |
| `gluing_exponential_large_equality` | `gluing_exp_large_equality` | [tests/gluing/GluingExponential.v](../../tests/gluing/GluingExponential.v) |
| `gluing_exponential_result` | `gluing_exp_result` | [theories/Cat/Gluing/Exponential.v](../../theories/Cat/Gluing/Exponential.v) |
| `gluing_exponential_small_equality` | `gluing_exp_small_equality` | [tests/gluing/GluingExponential.v](../../tests/gluing/GluingExponential.v) |
| `gluing_exponential_unique` | `gluing_exp_unique` | [theories/Cat/Gluing/Exponential.v](../../theories/Cat/Gluing/Exponential.v) |
| `gluing_exponential_universal` | `gluing_exp_universal` | [theories/Cat/Gluing/Exponential.v](../../theories/Cat/Gluing/Exponential.v) |
| `gluing_exponential_β` | `gluing_exp_β` | [theories/Cat/Gluing/Exponential.v](../../theories/Cat/Gluing/Exponential.v) |
| `high_eq_bundled_closed_functor` | `high_eq_bundled_closed_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_contravariant_exponential` | `high_eq_contravariant_exp` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_exponential_adj` | `high_eq_exp_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_exponential_bifunctor` | `high_eq_exp_bifunctor` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_exponential_hom` | `high_eq_exp_hom` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_exponential_laws` | `high_eq_exp_laws` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_exponential_limit` | `high_eq_exp_limit` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_exponential_nat` | `high_eq_exp_nat` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_family_functor` | `high_eq_family_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_fixed_exponential` | `high_eq_fixed_exp` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_lax_monoid_functor` | `high_eq_lax_monoid_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_limit_functor` | `high_eq_limit_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_nerve_functor` | `high_eq_nerve_fct` | [tests/nerve/functor/Universes.v](../../tests/nerve/functor/Universes.v) |
| `high_eq_vertex_functor_inverse` | `high_eq_vertex_fct_inverse` | [tests/Universes.v](../../tests/Universes.v) |
| `high_eq_vertex_functor_map` | `high_eq_vertex_fct_map` | [tests/Universes.v](../../tests/Universes.v) |
| `id_functor_product_inv` | `id_fct_product_inv` | [theories/Cat/Functor/Cartesian.v](../../theories/Cat/Functor/Cartesian.v) |
| `independent_exponential_boundary` | `independent_exp_boundary` | [tests/gluing/ComparisonNaturality.v](../../tests/gluing/ComparisonNaturality.v) |
| `independent_exponential_comp` | `independent_exp_comp` | [tests/gluing/ComparisonComposition.v](../../tests/gluing/ComparisonComposition.v) |
| `independent_exponential_natural` | `independent_exp_natural` | [tests/gluing/ComparisonNaturality.v](../../tests/gluing/ComparisonNaturality.v) |
| `is_exponential` | `is_exp` | [theories/Cat/Exponential/Core.v](../../theories/Cat/Exponential/Core.v) |
| `low_eq_bundled_closed_functor` | `low_eq_bundled_closed_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_contravariant_exponential` | `low_eq_contravariant_exp` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_exponential_adj` | `low_eq_exp_adj` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_exponential_bifunctor` | `low_eq_exp_bifunctor` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_exponential_hom` | `low_eq_exp_hom` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_exponential_laws` | `low_eq_exp_laws` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_exponential_limit` | `low_eq_exp_limit` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_exponential_nat` | `low_eq_exp_nat` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_family_functor` | `low_eq_family_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_fixed_exponential` | `low_eq_fixed_exp` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_functor_groupoid` | `low_eq_fct_groupoid` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_groupoid_inverse_functor` | `low_eq_groupoid_inverse_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_lax_monoid_functor` | `low_eq_lax_monoid_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_limit_functor` | `low_eq_limit_fct` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_nerve_functor` | `low_eq_nerve_fct` | [tests/nerve/functor/Universes.v](../../tests/nerve/functor/Universes.v) |
| `low_eq_vertex_functor_inverse` | `low_eq_vertex_fct_inverse` | [tests/Universes.v](../../tests/Universes.v) |
| `low_eq_vertex_functor_map` | `low_eq_vertex_fct_map` | [tests/Universes.v](../../tests/Universes.v) |
| `naturality_does_not_imply_exponential_preservation` | `naturality_does_not_imply_exp_preservation` | [tests/gluing/ComparisonNaturality.v](../../tests/gluing/ComparisonNaturality.v) |
| `ordinal_functor_iso_iff` | `ordinal_fct_iso_iff` | [theories/Cat/Shape/Ordinal.v](../../theories/Cat/Shape/Ordinal.v) |
| `ordinal_functor_monotone` | `ordinal_fct_monotone` | [theories/Cat/Shape/Ordinal.v](../../theories/Cat/Shape/Ordinal.v) |
| `ordinal_functor_rank_iso` | `ordinal_fct_rank_iso` | [theories/Cat/Shape/Ordinal.v](../../theories/Cat/Shape/Ordinal.v) |
| `ordinal_functor_rebuild_iso` | `ordinal_fct_rebuild_iso` | [theories/Cat/Shape/Ordinal.v](../../theories/Cat/Shape/Ordinal.v) |
| `preserved_exponential_boundary` | `exp_cmp_boundary` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_exponential_comparison` | `exp_cmp` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_exponential_comparison_comp` | `exp_cmp_comp` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_exponential_computes` | `preserved_exp_computes` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `preserved_exponential_natural` | `exp_cmp_natural` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `psh_exponential_unique` | `psh_exp_unique` | [theories/Cat/Presheaf/Exponential.v](../../theories/Cat/Presheaf/Exponential.v) |
| `psh_exponential_universal` | `psh_exp_universal` | [theories/Cat/Presheaf/Exponential.v](../../theories/Cat/Presheaf/Exponential.v) |
| `psh_exponential_β` | `psh_exp_β` | [theories/Cat/Presheaf/Exponential.v](../../theories/Cat/Presheaf/Exponential.v) |
| `reverse_native_nerve_functor` | `reverse_native_nerve_fct` | [tests/nerve/functor/Universes.v](../../tests/nerve/functor/Universes.v) |
| `reverse_vertex_functor_inverse` | `reverse_vertex_fct_inverse` | [tests/Universes.v](../../tests/Universes.v) |
| `reverse_vertex_functor_set` | `reverse_vertex_fct_set` | [tests/Universes.v](../../tests/Universes.v) |
| `reversed_exponential_boundary` | `reversed_exp_boundary` | [tests/gluing/ComparisonNaturality.v](../../tests/gluing/ComparisonNaturality.v) |
| `reversed_exponential_comp` | `reversed_exp_comp` | [tests/gluing/ComparisonComposition.v](../../tests/gluing/ComparisonComposition.v) |
| `reversed_exponential_natural` | `reversed_exp_natural` | [tests/gluing/ComparisonNaturality.v](../../tests/gluing/ComparisonNaturality.v) |
| `singleton_exponential` | `singleton_exp` | [theories/STLC/Exponential.v](../../theories/STLC/Exponential.v) |
| `terminal_functor_computes` | `terminal_fct_computes` | [tests/category/StructureUniverses.v](../../tests/category/StructureUniverses.v) |
| `type_exponential` | `type_exp` | [theories/STLC/TypeCategory.v](../../theories/STLC/TypeCategory.v) |
| `type_functor_exponential_ext` | `type_fct_exp_ext` | [theories/STLC/Free.v](../../theories/STLC/Free.v) |
| `type_interp_exponential_comparison` | `type_interp_exp_cmp` | [theories/STLC/TypeInterpretation.v](../../theories/STLC/TypeInterpretation.v) |
| `unchosen_set_cartesian_functor` | `unchosen_set_cartesian_fct` | [tests/Interfaces.v](../../tests/Interfaces.v) |
| `unchosen_set_ccc_functor` | `unchosen_set_ccc_fct` | [tests/Interfaces.v](../../tests/Interfaces.v) |
| `vertex_functor` | `VtxFctToFct` | [theories/Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `vertex_functor_iso` | `vertex_fct_iso` | [theories/Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `vertex_functor_ob_proper` | `vertex_fct_ob_proper` | [theories/Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `vertex_functor_ob_resp` | `vertex_fct_ob_resp` | [theories/Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `vertex_functor_reconstruction_computes` | `vertex_fct_reconstruction_computes` | [tests/Computations.v](../../tests/Computations.v) |
| `vertex_functor_transport` | `vertex_fct_transport` | [theories/Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `vertex_functor_transport_witness` | `vertex_fct_transport_witness` | [theories/Instance/Set/Vertex/Functor.v](../../theories/Instance/Set/Vertex/Functor.v) |
| `yoneda_func_natural_functor` | `yoneda_func_natural_fct` | [theories/Cat/Yoneda.v](../../theories/Cat/Yoneda.v) |

The record/naming checkpoint passed all 612 theory and 175 test modules with
`opam exec --switch=rocq-cats -- dune build -j 2 @check-library @check-tests`
(Rocq 9.3.0, Stdlib 9.2.0, Dune 3.23.1). Sixteen temporary assumption
reports are closed. Conversion checks retain constructor parents, selected
cartesian evidence and exponential inverses. The concise `1`, product and
projection notation still uses the supplied terminal/product choices, even
with alternative choices in scope. Both strict hom/equality size orders and
larger auxiliary functor bounds pass. Two explicit `CCCFct` universe instances
follow its newly inferred parameter order; they retain the strict bounds.
Source auditing separates exact identifier substitutions from the
record/notation/local-scope changes and explicit universe-instance updates;
a concurrent layout-only edit is preserved. No retired source identifiers remain. This batch is a local review checkpoint;
HTML/PDF export and installation are outside this validation.

The subsequent local-scope cleanup removes 29 `%ob` delimiters across
`Cat.Functor.Cartesian`, `ProductPreservation`, `ExponentialComparison` and
`Cat.CCC.Functor`. Eight public signatures and their universe constraints
are identical after excluding declaration locations. Temporary clients check
import isolation and mixed object/morphism product notation; the sixteen
choice, inverse and strict-universe reports were rechecked and are closed.
Affected modules and `Interfaces`, `Computations`, `Universes`, `CCCCategory`
and `StructureUniverses` regressions pass. The preserved `Uncurry.v`
layout edit and its universe client were also checked. This notation-only
step reuses the
preceding full-library/test result; it does not repeat the entire build.

## Exponential comparison maps: cmp

The user now selects `cmp` for comparison identifiers. The general map is
`exp_cmp`; its laws form the `exp_cmp_*` family. `fct_exp_cmp` is the
transparent adapter for `IsCartF`. Both retain their existing hypotheses,
universe independence and computational witnesses. This bounded follow-up
renames the twelve exact identifiers below, with no compatibility aliases.
Module paths, ordinary English and other comparison families are unchanged.
The earlier fct/exp table's targets are updated to these final names.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `preserved_exp_comparison` | `exp_cmp` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_exp_comparison_comp` | `exp_cmp_comp` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_eval` | `exp_cmp_eval` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_curry` | `exp_cmp_curry` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_exp_natural` | `exp_cmp_natural` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `preserved_exp_boundary` | `exp_cmp_boundary` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `fct_exp_comparison` | `fct_exp_cmp` | [theories/Cat/Functor/Exponential.v](../../theories/Cat/Functor/Exponential.v) |
| `fct_exp_comparison_comp` | `fct_exp_cmp_comp` | [theories/Cat/CCC/Functor.v](../../theories/Cat/CCC/Functor.v) |
| `empty_constant_exp_comparison` | `empty_constant_exp_cmp` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `exp_comparison_large_equality` | `exp_cmp_large_equality` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `exp_comparison_small_equality` | `exp_cmp_small_equality` | [tests/category/ProductPreservation.v](../../tests/category/ProductPreservation.v) |
| `type_interp_exp_comparison` | `type_interp_exp_cmp` | [theories/STLC/TypeInterpretation.v](../../theories/STLC/TypeInterpretation.v) |

The cmp follow-up passes all fifteen concrete affected-module/regression
build targets. All eleven modified Rocq files are exact identifier
substitutions from the preceding worktree state. Eight public signatures
and universe profiles are unchanged after renaming and excluding declaration
locations; eight assumption reports are closed. No retired identifiers in
this reviewed family remain in source. This step reuses the preceding broad
validation, keeps user formatting and is retained as a local review checkpoint.

## Lax monoidal functor record

`HasLaxMonoidalF F` gives a fixed functor its unit comparison,
natural tensorator and three coherence laws. `MakeLaxMonoidalFct F`
packs this choice. The bundle exposes its underlying functor through
`LaxMonoidalFctToFct` and its chosen comparisons through `LaxMonoidalFct_hasLaxMonoidalF`.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `LaxMonoidalFctOfFct` | `MakeLaxMonoidalFct` | [Cat.Monoidal.Functor](../../theories/Cat/Monoidal/Functor.v) |
| `LaxMonoidalF` | `LaxMonoidalFctToFct` | [Cat.Monoidal.Functor](../../theories/Cat/Monoidal/Functor.v) |
| `IdF_LaxMonoidalFct` | `IdLaxMonoidalF` | [Cat.Monoidal.Functor](../../theories/Cat/Monoidal/Functor.v) |
| `ConstF_LaxMonoidalFct` | `ConstLaxMonoidalF` | [Cat.Monoidal.Constant](../../theories/Cat/Monoidal/Constant.v) |

At the pre-Minks record migration, all twenty direct-interface and representative module/regression targets
pass with the project switch (Rocq 9.3.0, Stdlib 9.2.0, Dune 3.23.1).
Eleven public types are alpha-equivalent after the reviewed renames, and
all eleven universe profiles are identical. The generated self-argument
name changes from `LaxMonoidalFct` to `l`; no compatibility name is added.
All core proof blocks are unchanged. Nine other Rocq files are exact
identifier substitutions. Ten temporary assumption reports are closed,
covering constructor parent/unit/tensorator retention, ordinary functor and
object coercions, identity computations and both strict hom/equality orders
with object bounds strictly larger than law bounds. `tests/Interfaces.v`
still rejects implicit model selection; `tests/Computations.v` retains the
noninvertible constant comparisons and transported operations. Temporary
audits are not added as redundant permanent tests. No full-library/test,
export, install, commit or push is included in this task checkpoint.

## Monoidal functors

The unqualified name `MonoidalFct` denotes a strong monoidal functor in
[Cat.Monoidal.Functor](../../theories/Cat/Monoidal/Functor.v).
It extends `LaxMonoidalFct` with invertibility of its existing comparisons;
`LaxMonoidalFct` retains its explicit qualifier. No `StrongMonoidalFct`
alias is introduced. Tensorial strength is a different notion.

| Public name | Role |
| --- | --- |
| `MonoidalFctOfLaxMonoidalFct` | Pack invertibility over a lax functor |
| `MonoidalFctToLaxMonoidalFct` | Unique parent projection |
| `monoidal_unit_iso`, `monoidal_tensor_iso` | Inverse witnesses for the parent's comparisons |
| `MonoidalUnitIso`, `MonoidalTensorIso` | Transparent isomorphism views |
| `MonoidalTensorInvN` | Derived natural inverse tensorator |
| `IdMonoidalF` | Explicitly selected monoidal identity |

## Applicative record

`Applicative` is a complete record extending one cartesian
`LaxMonoidalFct`. Its parent packing function is `ApplicativeOfLaxMonoidalFct`;
the natural pure map and both compatibility laws remain on that exact
parent. The `ReaderA`, `MonadA`, `ArrowA`, `SetLaxA` and `OperationsA`
clients migrate together. Module paths and operation notation stay unchanged;
no compatibility projection or record-parent instance is added.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `ApplicativeLax` | `ApplicativeToLaxMonoidalFct` | [Cat.Applicative.Core](../../theories/Cat/Applicative/Core.v) |
| `OpsF` | `ApplicativeOpsToFct` | [Cat.Applicative.Operations](../../theories/Cat/Applicative/Operations.v) |
| `ApF` | `ApplicativeApToFct` | [Cat.Applicative.Application](../../theories/Cat/Applicative/Application.v) |

The Applicative record checkpoint passes all thirty-five direct and
representative targets with the project switch (Rocq 9.3.0, Stdlib 9.2.0,
Dune 3.23.1). Ten public types are alpha-equivalent after the projection
rename and generated self-binder change; their ten universe profiles are
identical. Existing core proofs are unchanged, and the five direct
construction clients are exact projection substitutions. Temporary audits
check exact parent/pure retention, Reader and State reductions, operation
reconstruction, native environment levels and both strict Hom/equality
orders with larger object universes. All seventeen assumption reports are
closed. The retained interface regression rejects implicit Applicative
selection. No full-library build, export, commit or push is included.

## Binoidal choices and complete categories

`BinoidalCat` now names the complete record owning one category and one
`HasBinoidal` choice. `HasBinoidal C` retains the named-category extension.
The reusable `IsFct` property on fixed maps groups each context action's
respectfulness, identity and composition laws. `HasFct` stores `fobj`,
`fmap` and `isFct`. The generated `MakeFct` constructor packs that choice
and the `Fct_hasFct` coercion exposes it on an ordinary functor.

| Earlier presentation | Current presentation |
| --- | --- |
| `Build_SetC` | `MakeSetC A E` with `E : HasEquiv A` |
| Setoid fields `carrier`, `carrier_equiv`, `carrier_setoid` | `SetC_carrier` (written `carrier`) and the packed views of `set_equiv` and `set_equivalence` |
| `Build_FunS_resp` | `MakeFunS_resp M` with `M : HasResp X Y` |
| Map fields `func`, `func_proper` | Construct with `resp_func` and `resp_proper`. Use `f x` and `func_proper f x y e` on packed maps. |
| `Build_Cat` | `MakeCat O A` with `A : HasCat O` |
| Object field `Ob` | `Cat_objects`, written `Ob` or supplied by coercion |
| `@Hom_SetC C X Y` | `HomSet X Y` or `@HomSet C X Y` in [Cat/Core.v](../../theories/Cat/Core.v) |
| `SubToOb`, `MonoidObjToOb` | `SubToCat_objects`, `MonoidObjToCat_objects` or the coercion to the object type |
| `BinoidalCat C` | `HasBinoidal C`; the complete `BinoidalCat` owns `C` |
| `BinoidalC` | Stored `BinoidalCatToCat` |
| `PremonoidalB` | `PremonoidalCatToBinoidalCat` on the complete record |
| Fixed-category `BifunctorBinoidal` | `Bifct_HasBinoidal`; `BifctBinoidalCat` is the complete bundle |
| Fixed-category `ArrowBinoidal` | `ArrowHasBinoidal`; `ArrowBinoidal` is the complete bundle |

`MakeBinoidalCat` is the direct constructor. `BinoidalCat_hasBinoidal` selects the
stored extension; `isBinoidalL` and `isBinoidalR` retain its two
`IsFct` law groups. Subject-specific `binoidal_*` laws remain derived
public mathematics, not compatibility projections. The premonoidal record now uses independent associator and unitor
choices; the monoidal category bundle remains a subsequent bounded migration.

The same batch normalizes left/right names to `l/r` in helpers and
`L/R` in constructions and chosen-evidence fields. Module paths stay
unchanged; the exact coordinated map is below.

| Previous identifier | Current identifier |
| --- | --- |
| `BinoidalLeftF` | `BinoidalLF` |
| `BinoidalRightF` | `BinoidalRF` |
| `TensorLeftF` | `Tensor3LF` |
| `TensorRightF` | `Tensor3RF` |
| `isBinoidalLeft` | `isBinoidalL` |
| `isBinoidalRight` | `isBinoidalR` |
| `binoidal_left` | `binoidal_l` |
| `binoidal_right` | `binoidal_r` |
| `binoidal_left_eq_to_hom` | `binoidal_l_eq_to_hom` |
| `binoidal_right_eq_to_hom` | `binoidal_r_eq_to_hom` |
| `binoidal_left_proper` | `binoidal_l_proper` |
| `binoidal_right_proper` | `binoidal_r_proper` |
| `binoidal_left_id` | `binoidal_l_id` |
| `binoidal_right_id` | `binoidal_r_id` |
| `binoidal_left_comp` | `binoidal_l_comp` |
| `binoidal_right_comp` | `binoidal_r_comp` |

The stable binoidal/RL checkpoint passes the complete library build
(613 theory modules) and `Interfaces`, `Computations`, `Universes` regression
targets with Rocq 9.3.0, Stdlib 9.2.0 and Dune 3.23.1. This incremental
validation took about 6 minutes 10 seconds; it is not a clean-build benchmark.
Temporary checks cover actual category/object coercions, converging
premonoidal/monoidal choices, explicit stored evidence beside another choice
on the same category, setoid rewriting, concrete left/right computations,
and opposite strict hom/equality orders with larger object universes.
All twenty assumption reports are closed. Twenty Rocq files in the RL
follow-up are exact identifier substitutions from their pre-rename state.
The Core file additionally retains the final notation-line wrap; its token
sequence matches the library-validated version and the current module was
recompiled in a temporary output tree.
The Day round-trip proof also fixes its supplied functors and Day choice to
avoid expensive inference through reconstructed structures. No HTML/PDF,
installation, full test suite, commit or push is part of this checkpoint.

## Pending batches

The approved Clos/ClosOp, Exp, Cart and Prof work is integrated in Batch 4 above.
The following optional candidates remain outside that naming batch; structural
work follows the separate user-authorized bundled-interface migration.

| Family | Pending examples | Boundary |
| --- | --- | --- |
| Optional names | `IsStrictTwoCat → IsStrict2Cat`, `ContextCategoryEquivalence → CtxCatEquiv`, NNO | Separate user approval |
| Other notation | Repository-wide reserved syntax beyond the algebra slice above | Separate review; no replay of #31 |

## Preserved interfaces and collisions

- Keep source paths such as `Cat/Functor/Core.v`, `Cat/Adjunction.v` and
  `Instance/Set/Vertex/Functor.v`. Import paths are not public declaration names.
- At the Batch 4 checkpoint, the structures were parameterized `MonoidalCat C`, `CartCat C`
  and `CCC C`; the historical name `MonoidalCategory C` in #38 is stale.
  This batch does not change their parameters, parents, fields or choices.
- The fixed-category property interface is now `IsGpd C`; the complete
  groupoid and its naming follow-up have separate review records above.
  Repository-wide `Reserved Notation` work remains separate.
- Keep the natural-number setoid `NatS`; a natural-transformation setoid
  cannot be renamed to it.
- `EndofunctorMonoidal` was renamed to `EndofctMonoidal` for endofunctor
  composition. The general `EndoMonoidal` was subsequently renamed to
  `Endo_HasMonoidal`: it names the assembled interface on the endohom category.
- Preserve Type-valued equality/witnesses, universes, transparent computations,
  mathematical statements, canonical/typeclass registrations and explicit
  enabling of model choices.

## Batch 1 validation and delivery

These checks describe the first-batch checkpoint before Batch 2; the
second batch has its own validation record above.

- Tool resolution checked in the existing `rocq-cats` opam switch:
  Rocq/Stdlib 9.2, OCaml 5.3.0, Dune 3.23.1.
- `opam exec --switch=rocq-cats -- dune build @all` passed, compiling the
  library and existing regression modules. Only identifier substitutions
  changed 285 Rocq files; reversing the exact map recovers their baseline
  text apart from eight nested-record closing-indent adjustments. All import
  commands are unchanged; retired names are absent from executable source.
- A temporary, uncommitted compilation checked all 69 new public signatures
  with universes printed and all 69 `Print Assumptions` reports closed under
  the global context. Seven retired-name checks passed. Definitional probes
  identify `Ob (FctCat C D)` with `Fct C D` and its arrows with `Nat`; the
  cartesian functor coercion and its stored preservation instance also passed.
- The 69 exact document rows agree with the migration map; every source link
  resolves and its owner contains the new name. `git diff --check` passed.
  Temporary audits are not retained regression tests. No HTML/PDF export ran.
- The first-batch checkpoint was initially retained locally; the later user
  instruction authorizes releasing both completed batches together.

## Premonoidal choices and natural-isomorphism views

`PremonoidalCat` names the complete record. `HasTensorAssoc` and
`HasTensorUnitors` are independent choices on the same tensor, with properties
`IsTensorAssoc` and `IsTensorUnitors`. `IsPremonoidal` gives their triangle
compatibility. Constructors and stored parent projections supply ordinary
inheritance conversions without forwarding wrappers.

| Previous identifier | Current identifier |
| --- | --- |
| `PremonoidalCat C`, `HasPremonoidal C BC` | `HasTensorAssoc`, `HasTensorUnitors`, `IsPremonoidal` on the same tensor |
| `PremonoidalB` | `PremonoidalCatToBinoidalCat` |
| `MonoidalP` | `MonoidalCatToPremonoidalCat` for the complete structure |
| `SymmetricPremonoidalCat C`, `HasSymmetricPremonoidal C` | `HasSymPremonoidal C`; the complete structure is `SymPremonoidalCat` |
| `SymmetricPremonoidalP`, `SymmetricPremonoidalToHasPremonoidal`, `SymmetricPremonoidalCatToPremonoidalCat` | `SymPremonoidalCatToPremonoidalCat` on complete structures |
| `HasPremonoidalSymmetry` | `HasTensorSym`, `IsSymHexagon`, `IsSymUnit` |
| `PremonoidalSymmetryIso`, `premonoidal_symmetry`, `premonoidal_symmetry_*` | `TensorSymIso`, `tensor_sym`, `tensor_sym_*` |
| `ArrowSymmetricPremonoidal`, `hasSymmetricPremonoidal` | `ArrowSymPremonoidal`, `hasSymPremonoidal` |
| `premonoidal_left_unitor` | `premonoidal_unitor_l` |
| `premonoidal_right_unitor` | `premonoidal_unitor_r` |
| `PremonoidalLeftUnitorN` | `(PremonoidalUnitorLIso UC).1` |
| `PremonoidalContextAssociatorN` | `(PremonoidalAssocRIso X Y).1` |
| `premonoidal_right_symmetry`, `premonoidal_r_symmetry` | `tensor_r_sym` |
| Fixed-category `ArrowPremonoidal`, `ArrowHasPremonoidal` | `ArrowHasAssociator`, `ArrowHasUnitors`, `ArrowIsPremonoidal` |

`PremonoidalAssocRIso` stores the primary last-variable natural
isomorphism. `PremonoidalAssocLIso` and `PremonoidalAssocMIso` derive the
other two views with the same components and inverses, using the general
`IsNatIso` and `NatIsoOfComponents` interface. `PremonoidalUnitorLIso` and
`PremonoidalUnitorRIso` are stored directly. Module paths remain unchanged;
new associator, unitor and bifunctor assembly modules keep these independent
constructions close to their theory.

## Monoidal categories and fixed choices

`MagmoidalCat` adds `IsMagmoidal` to `BinoidalCat`, and
`SemigroupalCat` adds the associator to `MagmoidalCat`.
`MonoidalCat` merges `SemigroupalCat` and `PremonoidalCat` on the shared
tensor and associator. Minks generates `MakeMonoidalCat` and the parent
and ancestor views. The bundled interchange field is `Magmoidal.isMagmoidal`.

| Previous interface | Current interface |
| --- | --- |
| `MonoidalCat C` | `HasMonoidal C` |
| `MonoidalToHasPremonoidal`, `monoidal_hasPremonoidal`, `HasMonoidalToHasPremonoidal` | `HasMonoidal_associator`, `HasMonoidal_unitors`, `HasMonoidal_isPremonoidal` |
| `BifunctorMonoidal` on a fixed category | `Bifct_HasMonoidal` |
| `CartMonoidal` on a fixed category, `CartHasMonoidal` | `CartCat_HasMonoidal` |
| `binoidal_scope`, `premonoidal_scope` | `monoidal_scope` (`%monoidal`) |
| `⊗m` | `⊗` in `hom_scope` |
| `IsAssociator`, `IsAssoc`, `isAssociator`, `isAssoc` | `IsTensorAssoc`, `isTensorAssoc` |
| `HasAssociator`, `HasAssoc` | `HasTensorAssoc` |
| `hasAssociator`, `hasAssoc` | The generated `associator` projection of the enclosing structure |
| `HasUnitors`, `IsUnitors`, `isUnitors` | `HasTensorUnitors`, `IsTensorUnitors`, `isTensorUnitors` |
| `BifunctorHasAssociator` | `Bifct_HasTensorAssoc` |
| `binoidal_tensor`, `binoidal_l`, `binoidal_r` | `tensor`, `tensor_l`, `tensor_r` |
| `binoidal_l_*`, `binoidal_r_*`, `binoidal_context_eq` | `tensor_l_*`, `tensor_r_*`, `tensor_context_eq` |
| `BinoidalLF`, `BinoidalRF` | `TensorAtLF`, `TensorAtRF` |
| `binoidal_sequence` and its laws | `tensor_sequence`, `tensor_sequence_*` |
| `PremonoidalUnit` | `tensor_unit` (notation |
| `premonoidal_associator`, `premonoidal_assoc_*`, `premonoidal_pentagon` | `tensor_assoc`, `tensor_assoc_*`, `tensor_assoc_pentagon` |
| `PremonoidalAssocLIso`, `PremonoidalAssocMIso`, `PremonoidalAssocRIso` | `TensorAssocLIso`, `TensorAssocMIso`, `TensorAssocRIso` |
| `premonoidal_unitor_l/r`, `premonoidal_unit_l/r_*` | `tensor_unitor_l/r`, `tensor_unitor_l/r_*` |
| `PremonoidalUnitorLIso`, `PremonoidalUnitorRIso` | `TensorUnitorLIso`, `TensorUnitorRIso` |
| `left_unitor`, `right_unitor` | `unitor_l`, `unitor_r` |
| `left_unitor_iso`, `right_unitor_iso` | `unitor_l_iso`, `unitor_r_iso` |
| `left_unitor_naturality`, `right_unitor_naturality` | `unitor_l_naturality`, `unitor_r_naturality` |
| `left_unitor_strict`, `right_unitor_strict` | `unitor_l_strict`, `unitor_r_strict` |
| `EndoLeftUnitorN`, `EndoRightUnitorN` | `EndoUnitorLN`, `EndoUnitorRN` |
| `DayLeftUnitor`, `DayRightUnitor` | `DayUnitorLIsoN`, `DayUnitorRIsoN` |
| `DayLeftUnitorN`, `DayRightUnitorN` | `DayUnitorLN`, `DayUnitorRN` |
| `DayLeftUnitorFct`, `DayRightUnitorFct` | `DayUnitorLFctIsoN`, `DayUnitorRFctIsoN` |
| `DayLeftUnitorFctN`, `DayRightUnitorFctN` | `DayUnitorLFctN`, `DayUnitorRFctN` |
| `premonoidal_compatible_triangle`, `premonoidal_triangle`, `tensor_triangle_coherence` | `tensor_triangle` |
| `IsMonoidal`, `monoidal_interchange`, `monoidal_arrow_central` | `IsMagmoidal`, `tensor_interchange`, `tensor_arrow_central` |
| `monoidal_isMonoidal`, `isMonoidal` | `isMagmoidal` |
| `monoidal_hasInterchange`, `monoidal_isMagmoidal` | `isMagmoidal` |
| `monoidalCat_hasInterchange`, `monoidalCat_isMagmoidal` | `MonoidalCat_interchange` |
| `monoidal_associator`, `monoidal_left_unitor`, `monoidal_right_unitor` | `TensorAssocIsoN`, `TensorUnitorLIsoN`, `TensorUnitorRIsoN` |
| `monoidal_pentagon`, `monoidal_triangle` | `tensor_pentagon`, `tensor_map_triangle` |
| `bifunctor_monoidal_iso` | `BifctTensorIso` |
| `tensorF MC` for a fixed monoidal structure | `tensorF (isMagmoidal MC)` |

Use `Bifct` and `bifct_` for the reviewed Monoidal tensor family. This
includes the assembly module `Bifct.v` under [Cat/Monoidal](../../theories/Cat/Monoidal).

| Previous identifier | Current identifier |
| --- | --- |
| `BifunctorBinoidal`, `BifctBinoidal` | `BifctBinoidalCat` |
| `BifunctorHasAssoc`, `BifctHasAssoc` | `Bifct_HasTensorAssoc` |
| `BifunctorHasBinoidal`, `BifctHasBinoidal` | `Bifct_HasBinoidal` |
| `BifunctorHasMonoidal`, `BifctHasMonoidal` | `Bifct_HasMonoidal` |
| `BifunctorHasPremonoidal`, `BifctHasPremonoidal` | `Bifct_HasTensorAssoc`, `Bifct_HasTensorUnitors` |
| `BifctIsPremonoidal` | `Bifct_IsPremonoidal` supplies the triangle locally |
| `BifctMagmoidal`, `BifctSemigroupal` | Use `MakeMagmoidalCat` or `MakeSemigroupalCat` with the selected components |
| `BifunctorHasUnitors`, `BifctHasUnitors` | `Bifct_HasTensorUnitors` |
| `BifunctorMonoidal`, `BifctMonoidal` | `BifctMonoidalCat` |
| `BifunctorTensorInterchange`, `BifctTensorInterchange` | `Bifct_IsMagmoidal` |
| `BifunctorTensorN` | `BifctTensorN` |
| `bifunctor_arrow_central`, `bifct_arrow_central` | `tensor_arrow_central` via `Bifct_IsMagmoidal` |
| `bifunctor_sequence` | `bifct_sequence` |
| `bifunctor_tensor_iso`, `bifct_tensor_iso` | `BifctTensorIso` |

The triple tensor functors `Tensor3LF` and `Tensor3RF` share the source
`(C ×C C) ×C C`. In `monoidal_scope`, applying them to an explicit triple
prints as `T (T (X, Y), Z)` and `T (X, T (Y, Z))` respectively.

The functor `(X ⊗-)` fixes the left factor, and `(-⊗ X)` fixes the right.
Both notations live in `monoidal_scope` and use the chosen binoidal actions.

The object tensor `X ⊗ Y` uses `ob_scope`. With interchange, the arrow
notation `f ⊗ g` in `hom_scope` denotes `tensor_map f g`, which computes
as `tensor_sequence f g`. The component notation `α`, `λ`, and
`ρ` reads the forward arrows of the selected isomorphisms. Their inverse
witnesses are the second projections of the same isomorphisms.

`Bifct_HasMonoidal` and `BifctMonoidalCat` use the same selected components
without constructing intermediate named bundles. Likewise, `CartMonoidalCat`
returns a complete `MonoidalCat` from the cartesian components.
Fixed-category clients such as strength and monoid objects take `HasMonoidal`
on their supplied categories.

## Wedge and coend constructors

| Previous identifier | Current identifier |
| --- | --- |
| `Build_Wedge`, `WedgeOfLegs` | `MakeWedge` with native legs and an `IsWedge` component |
| `wedge_leg` | `WedgeToWedgeLegs`; evaluate a wedge directly as `κ X` |
| `Build_Cowedge` | `CowedgeOfOpWedge` |
| `Build_HasCoend`, `OpEndCoend`, `HasCoendOfOpEnd` | A named `hasOpEnd` field with the supplied opposite-end evidence |

`wedge_comm κ f` selects the bundled wedge's own component; a caller
with a fixed leg family can also apply the law directly to its `IsWedge`
component. Cowedge construction and the ordinary-direction laws still read
the same opposite wedge.

## Clients added after the packed-hierarchy baseline

`Cat.Exponential.Equalizing`, `Cat.Gluing.ChangeExponential` and
`tests/gluing/GluingChangeExponential.v` use the existing exact mappings above for
`exp_*`, `exp_cmp*`, `gluing_exp_*`, `is_exp`, `fct_*` and `nat_naturality`.
Their module paths and the current functor type `Fct` are unchanged. This
client migration adds no rename family or compatibility alias; the equalizing
tests, transported pullback choices and downstream Topos coequalizers retain
their original mathematics.

## Product projections and partial application

The index of `π1F` or `π2F` now denotes the component projected from a
product category. The side in `AtLF` or `AtRF` denotes where an object is
supplied to a bifunctor.

| Previous identifier | Current identifier |
| --- | --- |
| `FstF C D` | `π1F C D` |
| `SndF C D` | `π2F C D` |
| `π2F F X` | `AtLF F X`, the functor `F(X,-)` |
| `π1F F Y` | `AtRF F Y`, the functor `F(-,Y)` |
| `π2F_proper` | `AtLF_proper` |
| `π1F_proper` | `AtRF_proper` |

## Explicit arguments in category notation

Square brackets mark the supplied object, endpoint or choice. Native Rocq
explicit applications such as `@id C X`, `@Hom C X Y` and `@Ob C` use the
original projections.

| Previous notation | Current notation |
| --- | --- |
| `@id X` | `id[X]` |
| `@Hom C` as notation | `Hom[C]` |
| `@Ob C` as notation | `Ob C` or the category coercion in type position |
| `@HomEq[X,Y]` | `≈[X,Y]` |
| `@! X` | `![X]` |
| `@π1 X Y`, `@π2 X Y` | `π1[X,Y]`, `π2[X,Y]` |
| `@eval X Y` | `eval[X,Y]` |
| `@×[f,g]` | `Pb[f,g]` |
| `@pb1 f g`, `@pb2 f g` | `pb1[f,g]`, `pb2[f,g]` |

## Strong profunctor Minks bundle

The Prof migration replaces the complete `StrongProf` class with its Minks
bundle and keeps ordinary `Prof` as the existing mixed-variance functor view.
The fixed-data `HasProfStrength`, `HasProfComp` and `ProfTripleCowedge`
interfaces are Minks mixins. Module paths and their operations/laws are unchanged.
No compatibility aliases are retained.

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `Build_StrongProf` | `MakeStrongProf` | [Strength.v](../../theories/Cat/Profunctor/Strength.v) |
| `StrongProfF` | `StrongProfToFct` | [Strength.v](../../theories/Cat/Profunctor/Strength.v) |

## Vertex-functor package

The Minks migration replaces the intermediate `vertex_fct` projection by
`VtxFctToFct` in [Vertex.Functor](../../theories/Instance/Set/Vertex/Functor.v).
`MakeVtxFct` takes the supplied functor and its fixed-functor
`IsVtxFct` witness. `VtxFct_isVtxFct` extracts that same stored witness.
`vertex_fct_ob_proper` and `vertex_fct_transport` now take this witness
explicitly; they remain the only definitions of the two laws. No old
projection or constructor alias is retained.

## Vertex-presentation package

The Minks migration replaces `vertex_labels` by the generated
`VtxPresentationToSetC` view in
[Vertex.Category](../../theories/Instance/Set/Vertex/Category.v).
`MakeVtxPresentation` takes the original label setoid and one `HasVtxAction`
component. `VtxPresentation_hasVtxAction` is the stored component projection; the existing
`vertex_ambient` and `vertex_action` fields now belong to that fixed-label
mixin. The component projection and action field provide the callable
coercion path without a forwarding wrapper. The ambient category remains
explicit. The old `vertex_labels` projection and `Build_VtxPresentation`
constructor are removed.

## Two-horn presentation package

The Minks migration of
[Vertex.Filling](../../theories/Instance/Set/Simplicial/Vertex/Filling.v)
replaces `Build_Horn2Presentation` by `MakeHorn2Presentation`.
`HasHorn2Presentation T h` stores the three vertices, local horn and its
realization witness for the supplied entire horn `h`. The complete
`Horn2Presentation T h` stores this component once; `Horn2Presentation_hasHorn2Presentation`
recovers it. The original five `horn2_*` fields belong to the component,
with the generated component projection providing their package view.
Reconstruction and actual filling retain their original three missing-face
cases and selected witnesses. No old constructor alias is retained.

## Groupoid Minks package

The Minks migration of [Groupoid.Core](../../theories/Cat/Groupoid/Core.v)
stores a whole `Cat` with `over` and one fixed-category `IsGpd` component.
`GpdToCat` and `Gpd_isGpd` retain their existing mathematical roles and recover
the supplied category and inverse witnesses by conversion. The generated
constructor takes precisely those two inputs; no forwarding alias remains.
This supersedes the constructor spelling in the earlier groupoid-parent
review above.

| Previous name | Current name | Owner |
| --- | --- | --- |
| `GpdOfCat` | `MakeGpd` | [Cat/Groupoid/Core.v](../../theories/Cat/Groupoid/Core.v) |

`IsGpd` and `HasDivR` are now registered Minks components on a supplied
category. Their operations remain `gpd_iso` and `div_r`; inversion and its
derived respectfulness are still defined once by the original theory.
`HasDivL C` remains `HasDivR (C^op)` by definition. Neither the component
registrations nor the complete package select a global model or identify
distinct choices of inverse arrows, division solutions or Type-valued law
witnesses. The existing thin, single-object, opposite, product, functor and
horn/Kan clients use these same supplied choices.

## Interval homotopy package

In [Cat.Homotopy.Core](../../theories/Cat/Homotopy/Core.v), `IsHomotopy I f g h`
contains the endpoint laws of the supplied cylinder map `h`. The complete
`Homotopy I f g` reuses that native map as its parent and stores this one
component. Its generated constructor infers the fixed interval and boundary
maps from the expected type, then takes the actual map and its endpoint
component. `Homotopy_isHomotopy` recovers that selected component; the existing
`homotopy_endpoint` law belongs only to the component and can read a package
through its component coercion. No endpoint-law forwarding lemma is added.

| Previous name | Current name | Owner |
| --- | --- | --- |
| `Build_Homotopy` | `MakeHomotopy` | [Cat/Homotopy/Core.v](../../theories/Cat/Homotopy/Core.v) |
| `homotopy_map` | `HomotopyToHom` | [Cat/Homotopy/Core.v](../../theories/Cat/Homotopy/Core.v) |

Use `MakeHomotopy h {|homotopy_endpoint b := ...|}` to package a map.
The data coercion reads that same `h`, while `HomotopyEq` still compares
only underlying maps in the specified hom equality. Constant, endpoint
replacement, pre/postcomposition and same-time horizontal composition use
the generated constructor. The native `Interval` record, chosen terminal
and product structures, and all original operations and laws are retained.
No old constructor or projection alias is kept; no global interval or
homotopy is selected.

## Recovered profunctor interface names

| Previous identifier | Current identifier | Source |
| --- | --- | --- |
| `ProfunctorTripleLeftInjection` | `ProfTripleLeftInjection` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `ProfunctorTripleRightInjection` | `ProfTripleRightInjection` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator` | `prof_associator` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator_inv` | `prof_associator_inv` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator_β` | `prof_associator_β` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator_inv_β` | `prof_associator_inv_β` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator_inv_l` | `prof_associator_inv_l` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator_inv_r` | `prof_associator_inv_r` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `ProfunctorAssociatorIso` | `ProfAssociatorIso` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_triple_left_boundary` | `prof_triple_left_boundary` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_triple_right_boundary` | `prof_triple_right_boundary` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `ProfunctorAssociatorN` | `ProfAssociatorN` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `ProfunctorAssociator` | `ProfAssociator` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `ProfunctorAssociatorInvN` | `ProfAssociatorInvN` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_triple_left_input` | `prof_triple_left_input` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_triple_right_input` | `prof_triple_right_input` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator_natural` | `prof_associator_natural` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_associator_inv_natural` | `prof_associator_inv_natural` | [Associator.v](../../theories/Cat/Profunctor/Associator.v) |
| `profunctor_triangle` | `prof_triangle` | [Coherence.v](../../theories/Cat/Profunctor/Coherence.v) |
| `profunctor_quad_left_hom_ext` | `prof_quad_left_hom_ext` | [Coherence.v](../../theories/Cat/Profunctor/Coherence.v) |
| `profunctor_pentagon_short_β` | `prof_pentagon_short_β` | [Coherence.v](../../theories/Cat/Profunctor/Coherence.v) |
| `profunctor_pentagon_long_β` | `prof_pentagon_long_β` | [Coherence.v](../../theories/Cat/Profunctor/Coherence.v) |
| `profunctor_pentagon` | `prof_pentagon` | [Coherence.v](../../theories/Cat/Profunctor/Coherence.v) |
| `ProfunctorTripleCowedge` | `ProfTripleCowedge` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_comp_lmap_inject` | `prof_comp_lmap_inject` | [Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `profunctor_comp_rmap_inject` | `prof_comp_rmap_inject` | [Compose.v](../../theories/Cat/Profunctor/Compose.v) |
| `ProfunctorTripleLeftSlice` | `ProfTripleLeftSlice` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_left_slice_proper` | `prof_triple_left_slice_proper` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_left_leg` | `prof_triple_left_leg` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_left_balance` | `prof_triple_left_balance` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `ProfunctorTripleLeftCowedge` | `ProfTripleLeftCowedge` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_left_desc` | `prof_triple_left_desc` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_left_outer_β` | `prof_triple_left_outer_β` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_left_β` | `prof_triple_left_β` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_left_hom_ext` | `prof_triple_left_hom_ext` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `ProfunctorTripleRightSlice` | `ProfTripleRightSlice` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_right_slice_proper` | `prof_triple_right_slice_proper` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_right_leg` | `prof_triple_right_leg` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_right_balance` | `prof_triple_right_balance` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `ProfunctorTripleRightCowedge` | `ProfTripleRightCowedge` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_right_desc` | `prof_triple_right_desc` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_right_outer_β` | `prof_triple_right_outer_β` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_right_β` | `prof_triple_right_β` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |
| `profunctor_triple_right_hom_ext` | `prof_triple_right_hom_ext` | [Iterated.v](../../theories/Cat/Profunctor/Iterated.v) |

## Day parameters and extensions

In the Day theory, use `Param` / `param` for a fixed parameter and
`Ext` / `ext` for the shared root of *extend* and *extension*. Keep
descriptive prose and the `Cat.Day.Parameter` module path unchanged.
This mapping is limited to the Day family and its callers.

| Old | New | Source |
| --- | --- | --- |
| `day_extend_leg` | `day_ext_leg` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `DayExtendCowedge` | `DayExtCowedge` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `DayExtendN` | `DayExtN` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `day_extend_β` | `day_ext_β` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `day_extend_proper` | `day_ext_proper` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `day_restrict_extend` | `day_restrict_ext` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `day_extend_restrict` | `day_ext_restrict` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `day_extend_unique` | `day_ext_unique` | [Cat/Day/Universal.v](../../theories/Cat/Day/Universal.v) |
| `DayParameterF` | `DayParamF` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `DayParameterSliceN` | `DayParamSliceN` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `day_parameter_cowedge_proper` | `day_param_cowedge_proper` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `day_parameter_extend` | `day_param_ext` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `DayParameterExtendN` | `DayParamExtN` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `day_parameter_extend_β` | `day_param_ext_β` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `day_parameter_hom_ext` | `day_param_hom_ext` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `day_parameter_extend_unique` | `day_param_ext_unique` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `day_parameter_extend_proper` | `day_param_ext_proper` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `day_parameter_extend_change` | `day_param_ext_change` | [Cat/Day/Parameter.v](../../theories/Cat/Day/Parameter.v) |
| `DayTripleLeftExtendN` | `DayTripleLeftExtN` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `day_triple_left_extend_β` | `day_triple_left_ext_β` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `DayTripleRightExtendN` | `DayTripleRightExtN` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `day_triple_right_extend_β` | `day_triple_right_ext_β` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `day_triple_left_extend_gen` | `day_triple_left_ext_gen` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `day_triple_left_extend_unique` | `day_triple_left_ext_unique` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `day_triple_right_extend_gen` | `day_triple_right_ext_gen` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `day_triple_right_extend_unique` | `day_triple_right_ext_unique` | [Cat/Day/Iterated.v](../../theories/Cat/Day/Iterated.v) |
| `DayUnitExtendN` | `DayUnitExtN` | [Cat/Day/Monoid.v](../../theories/Cat/Day/Monoid.v) |
| `day_unit_value_extend` | `day_unit_value_ext` | [Cat/Day/Monoid.v](../../theories/Cat/Day/Monoid.v) |
| `day_unit_extend_value` | `day_unit_ext_value` | [Cat/Day/Monoid.v](../../theories/Cat/Day/Monoid.v) |
| `day_unit_extend_proper` | `day_unit_ext_proper` | [Cat/Day/Monoid.v](../../theories/Cat/Day/Monoid.v) |
