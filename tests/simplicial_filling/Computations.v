From Cats Require Import Data.Bool.CocycleNerveProduct.
From Cats.Set.Simplicial Require Import
  Filling
  Vertex.Product
  Vertex.Coskeletal.
From Cats.Set.Category Require Import Product.
From Cats Require Import
  Cat.Core
  Cat.Preorder
  Cat.Functor.Core
  Cat.Functor.FiniteProducts
  Cat.Natural.

Local Open Scope nat_scope.
Local Open Scope ordinal_scope.

(** * Registered Sieve Choices Retain Membership Computations *)

Definition TokenCat := CodiscreteCat unit.

Program Definition TokenSieve (flip : bool) : Sieve TokenCat tt
  :=
  {|sieve_member X f := bool
  ; sieve_precomp X Y f g w := if flip then negb w else w
  |}.
Next Obligation. intros f g E. split; exact (λ w, w). Qed.

Minks.Struct SieveChoices (C : Cat) (A : C)
  with  firstSieve : Sieve [C, A],
        secondSieve : Sieve [C, A].

Definition ChosenSieves
  := MakeSieveChoices TokenCat tt (TokenSieve false) (TokenSieve true).

Example independent_membership_transports
  : (@sieve_precomp TokenCat tt (SieveChoices_firstSieve _ _ ChosenSieves)
        tt tt tt tt false,
      @sieve_precomp TokenCat tt (SieveChoices_secondSieve _ _ ChosenSieves)
        tt tt tt tt false) = (false, true)
  := eq_refl.

(** ** Actual Mixed Kan Filling

    A two-horn retains only edges in the cocycle coordinate. Its chosen
    filler can therefore have coefficient zero even for a nonzero input. *)

Definition MixedTriangle : BoolCocycleNerveProduct 2
  := (bool_cocycle_sphere.1,
      BoolVtxComparison 2 {|lower := bool_nerve_double_loop|}).

Definition mixed_filler (i : Ordinal 2) : BoolCocycleNerveProduct 2
  := (@horn_fill _ 2 i
      (@hasHornFillers _ BoolCocycleNerveProduct_HasKanFillers 1 i)
      (MixedTriangle↾Λ[BoolCocycleNerveProduct; 2; i])).1.

Example mixed_selected_coefficient (i : Ordinal 2)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (fst (mixed_filler i)) = false.
Proof. reflexivity. Qed.

Example mixed_input_is_nonzero
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid) (fst MixedTriangle)
      = true
  := eq_refl.

Example mixed_inner_arrows_compute
  : (fmap (lower (snd (mixed_filler fin_first⁺))) (ordinal_step fin_first),
      fmap (lower (snd (mixed_filler fin_first⁺)))
        (ordinal_step (fin_next fin_first))) = (true, true).
Proof. reflexivity. Qed.

Example mixed_retraction_computes
  : BoolCocycleProjectionN 2
      (BoolCocycleSectionN 2 (fst MixedTriangle)) = fst MixedTriangle
  := eq_refl.

Definition actual_nonzero_class
  : ¬ (bool_cocycle_nerve_sphere ≈S
      two_sphere_base BoolCocycleNerveProduct bool_cocycle_nerve_base)
  := bool_cocycle_nerve_sphere_not_null.

Definition actual_loop_distinction
  : ¬ (bool_cocycle_nerve_loop ≈S bool_cocycle_nerve_id)
  := bool_cocycle_nerve_loop_not_id.

Fail Definition unchosen_mixed_kan
  : HasKanFillers BoolCocycleNerveProduct
  := ltac:(typeclasses eauto).

(** ** Actual Unique Product Filling *)

Definition PairedNerve
  := @PointwiseProductF _ _ SetCat_HasProduct BoolVtxNerve BoolVtxNerve.

Definition PairedNerveCoskeletal : IsCoskeletal PairedNerve 2
  := product_IsCoskeletal BoolVtxNerve_IsCoskeletal BoolVtxNerve_IsCoskeletal.

Definition PairedTetrahedron : PairedNerve 3
  := (BoolVtxComparison 3 {|lower := true ∷S false ∷S true ∷S []S|},
      BoolVtxComparison 3 {|lower := false ∷S true ∷S true ∷S []S|}).

Definition paired_boundary_filler : PairedNerve 3
  := @coskeletal_fill_resp PairedNerve 2 PairedNerveCoskeletal 0
      (PairedTetrahedron↾∂[PairedNerve; 3]).

Example unique_product_arrows_compute
  : (fmap (lower (fst paired_boundary_filler)) (ordinal_step fin_first),
      fmap (lower (snd paired_boundary_filler)) (ordinal_step fin_first))
      = (true, false).
Proof. reflexivity. Qed.

(** The genuine one-sided retraction also transports the product choices. *)

Definition RetractedCocycleKan : HasKanFillers BoolCocycleModel
  := retract_HasKanFillers BoolCocycleProjectionN BoolCocycleSectionN
      bool_cocycle_product_retract BoolCocycleNerveProduct_HasKanFillers.

Example retracted_filler_computes (i : Ordinal 2)
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (@horn_fill BoolCocycleModel 2 i
        (@hasHornFillers _ RetractedCocycleKan 1 i)
        (bool_cocycle_sphere.1↾Λ[BoolCocycleModel; 2; i])).1 = false.
Proof. reflexivity. Qed.

Definition actual_one_sided_retraction
  : ¬ ((BoolCocycleSectionN ∘Nv BoolCocycleProjectionN) ≈N IdN)
  := bool_cocycle_product_section_not_inverse.

(** An actual product-nerve comparison transports the same unique fibers. *)

Definition IsoPairedNerveCoskeletal : IsCoskeletal PairedNerve 2
  := nat_iso_IsCoskeletal
      (vertex_nerve_product_iso (MonoidObjF BoolS_Monoid)
        (MonoidObjF BoolS_Monoid))
      (vertex_IsCoskeletal
        (VtxProductObjF (MonoidObjF BoolS_Monoid) (MonoidObjF BoolS_Monoid))).

Example natural_comparison_fillers_agree
  : @coskeletal_fill_resp PairedNerve 2 PairedNerveCoskeletal 0
      (PairedTetrahedron↾∂[PairedNerve; 3]) ≈S
    @coskeletal_fill_resp PairedNerve 2 IsoPairedNerveCoskeletal 0
      (PairedTetrahedron↾∂[PairedNerve; 3]).
Proof. apply coskeletal_fill_choices. Qed.

Example natural_comparison_filler_computes
  : let z := @coskeletal_fill_resp PairedNerve 2 IsoPairedNerveCoskeletal 0
      (PairedTetrahedron↾∂[PairedNerve; 3]) in
    (fmap (lower (fst z)) (ordinal_step fin_first),
      fmap (lower (snd z)) (ordinal_step fin_first)) = (true, false).
Proof. reflexivity. Qed.
