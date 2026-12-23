From Cats.Set.Simplicial Require Import Cocycle.Category.
From Cats Require Import
  Data.Bool.CocycleProductMaps
  Data.Bool.CocycleEquivalences
  Cat.Cartesian.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Product.Transport.

Definition Models := CocycleModelCat@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _}.
Definition ModelsCart := CocycleModelCart@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _}.
Definition Pairing : @Hom Models BoolS_Monoid (CocycleProductMonoid BoolS_Monoid BoolS_Monoid)
  := @pair Models CocycleModel_HasProduct BoolS_Monoid BoolS_Monoid BoolS_Monoid IdN IdN.

Example chosen_pair_computes
  : two_cocycle_triangle_value_resp (M := BoolPairMonoid)
      (Pairing 2 bool_cocycle_triangle) = (true, true).
Proof. reflexivity. Qed.
Example native_inclusion (c : BoolCocycleModel 2)
  : fmap (CocycleModelInclusionF@{Set Set Set Set Set _ _ _ _ _ _ _ _ _ _ _ _}) Pairing 2 c = Pairing 2 c.
Proof. reflexivity. Qed.
Example stored_product_component
  : CartCat_hasProduct ModelsCart
    = CocycleModel_HasProduct@{Set Set Set Set Set
        _ _ _ _ _ _ _ _ _ _ _ _}.
Proof. reflexivity. Qed.
Example terminal_label_computes
  : two_cocycle_triangle_value_resp (M := CocycleUnitMonoid@{Set Set Set})
      ((@term Models CocycleModel_HasTerminal BoolS_Monoid) 2 bool_cocycle_triangle) = tt.
Proof. reflexivity. Qed.


Definition LeftTripleTriangle
  : (Z²(CocycleProductMonoid BoolPairMonoid BoolS_Monoid) :
      Fct (Δ^op) SetCat@{Set Set _ _}) 2
  := two_cocycle_triangle_resp (M := CocycleProductMonoid BoolPairMonoid BoolS_Monoid) ((true, false), true).
Definition GenericAssociator
  := @product_assoc Models CocycleModel_HasProduct BoolS_Monoid BoolS_Monoid BoolS_Monoid.
Example generic_associator_computes
  : two_cocycle_triangle_value_resp
      (M := CocycleProductMonoid BoolS_Monoid BoolPairMonoid)
      (GenericAssociator.1 2 LeftTripleTriangle) = (true, (false, true)).
Proof. reflexivity. Qed.
Example generic_associator_inverse_computes
  : two_cocycle_triangle_value_resp
      (M := CocycleProductMonoid BoolPairMonoid BoolS_Monoid)
      (GenericAssociator.2.1 2 (GenericAssociator.1 2 LeftTripleTriangle))
      = ((true, false), true).
Proof. reflexivity. Qed.
