From Cats Require Import
  Cat.ObjectEquality
  Cat.Bicategory.Thin
  Cat.Bicategory.Strict
  Cat.Bicategory.Core
  Instance.Set.Vertex.Core
  Instance.Nat.TwoCat.

Local Open Scope bicat_scope.

(** A change of representatives respects setoid rewriting. Neither object
    equality nor equality of its witnesses is Rocq equality. *)
Section Transport.
Context (C : EqCat) {X X' Y Y' : C} (p : X ≈₀ X') (q : Y ≈₀ Y')
  (f g : Hom X Y).

Example transport_rewrite (e : f ≈ g) : f⟦p,q⟧₀ ≈ g⟦p,q⟧₀.
Proof. rewrite e. reflexivity. Qed.

Example recover_comparison
  : fmap (ObEqF C) (X := X) (Y := X') p = ob_eq_hom p
  := eq_refl.

End Transport.

(** A labelled category keeps both the original labels and their transport. *)
Section Labels.
Context {X : SetC} {C : Cat} (T : Fct (EqGpd X) C)
  {x y : X} (p : x ≈S y).

Example selected_label : @ObEq (VtxEqCat T) _ x y = (x ≈S y)
  := eq_refl.
Example selected_transport
  : @ob_eq_hom (VtxEqCat T) _ x y p = fmap T p
  := eq_refl.

End Labels.

(** Forgetting higher structure must preserve the actual operations. *)
Section Thin.
Context (C : Cat) {X Y Z : C} (g : Hom Y Z) (f : Hom X Y).
Let K := ThinStrictTwoCat C.

Example shared_horizontal
  : StrictTwoCatToSemibicat K = BicatToSemibicat (StrictTwoCatToBicat K)
  := eq_refl.
Example original_composition : @comp (StrictCellCat K) X Y Z g f = g ∘ f
  := eq_refl.
Example original_equality : @HomEq (StrictCellCat K) X Y = @HomEq C X Y
  := eq_refl.

End Thin.

(** The strict structure does not force all two-cells to be invertible. *)
Example comparison_zero
  : @cell1_eq_to_cell2 NatStrictTwoCat _ _ tt tt tt tt tt = 0
  := eq_refl.
