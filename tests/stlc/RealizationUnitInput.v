From Cats Require Import
  STLC.RealizationUnitInput
  STLC.CategoricalGluing
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  Cat.Exponential.Core
  Cat.Core
  Cat.Natural
  Cat.Induced
  Cat.Terminal
  Cat.Product.Core
  Cat.Cartesian.Core
  Cat.Functor.Cartesian
  Cat.Gluing.Cartesian
  Cat.Functor.FiniteProducts
  Instance.Set.Core
  Instance.Set.Lift
  Instance.Set.Product
  Instance.Set.Terminal.

(** * Actual Unit-Input Relation Exponentials *)

(** ** larger_semantics

    Keep the original semantic and equation levels strictly distinct. *)

Section larger_semantics.
Universes b r s l e u p.
Constraint b < r, r < e, e < s, s < p, p < u, u < l.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
Local Instance larger_semantics_pointwise_products : HasProduct P
  := @FctCat_HasProduct _ _ SetCat_HasProduct.
Local Instance larger_semantics_pointwise_terminal : HasTerminal P
  := @FctCat_HasTerminal _ _ SetCat_HasTerminal.
Let G := Gluing (@IdF P).
Let O (A : Ty B) : Ob G := NormalizationRelationOb@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _} A.
Let products (X Y : P) := @product_universal P larger_semantics_pointwise_products X Y.
Local Instance larger_semantics_gluing_products : HasProduct G := Gluing_HasProduct IdF products.
Local Instance larger_semantics_gluing_terminal : HasTerminal G := Gluing_HasTerminal IdF.

Definition larger_semantics_map (A : Ty B)
  : @Hom G (O (ty_arr ty_unit A)) (O A) := RealizationUnitInputM A.
Definition larger_semantics_iso (A : Ty B) : is_iso (larger_semantics_map A)
  := realization_unit_input_is_iso A.
Definition larger_semantics_exp (A : Ty B)
  : @is_exp G larger_semantics_gluing_products (O ty_unit) (O A)
      (O (ty_arr ty_unit A)) (RealizationGluingAppM ty_unit A)
  := realization_unit_input_exp A.
Example larger_semantics_inverse_syntax (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O A) Γ)
  : lower (comma_right (larger_semantics_iso A).1 Γ t) = tm_lam (rename (lower t) ren_weaken)
  := eq_refl.
Example larger_semantics_inverse_value (A : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ)
    (z : comma_left_ob (O A) Γ) (w : SemF ty_unit Δ)
  : lower (snd (comma_left (larger_semantics_iso A).1 Γ z).1) Δ ρ w =
      fmap (SemF A) ρ (lower (snd z.1)) := eq_refl.
Example larger_semantics_forward_syntax (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr ty_unit A)) Γ)
  : lower (comma_right (larger_semantics_map A) Γ t) = tm_app (lower t) tm_unit := eq_refl.
Example larger_semantics_roundtrip (A : Ty B)
  : (larger_semantics_iso A).1 ∘ larger_semantics_map A ≈ id.
Proof. exact (fst (larger_semantics_iso A).2). Qed.
Example larger_semantics_rewrite (A : Ty B) (Γ : Ctx B)
    (x y : comma_left_ob (O A) Γ) (h : x ≈S y)
  : comma_left (larger_semantics_iso A).1 Γ x ≈S comma_left (larger_semantics_iso A).1 Γ y.
Proof. rewrite h. reflexivity. Qed.
Fail Definition larger_semantics_native_roundtrip (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr ty_unit A)) Γ)
  : comma_right ((larger_semantics_iso A).1 ∘ larger_semantics_map A) Γ t = t := eq_refl.
Context (HE : HasExponential larger_semantics_gluing_products).
Local Existing Instance HE.
Definition larger_semantics_comparison (A : Ty B)
  : @Hom G (O (ty_arr ty_unit A)) (O A ^ O ty_unit)
  := RealizationArrowComparisonM HE ty_unit A.
Definition larger_semantics_comparison_iso (A : Ty B) : is_iso (larger_semantics_comparison A)
  := realization_unit_input_comparison_iso HE A.
Example larger_semantics_stored_inverse (A : Ty B)
  : (larger_semantics_comparison_iso A).1 = (larger_semantics_exp A (O A ^ O ty_unit)%ob eval).1
  := eq_refl.
End larger_semantics.

(** ** larger_equations

    Keep the original semantic and equation levels strictly distinct. *)

Section larger_equations.
Universes b r s l e u p.
Constraint r < b, b < l, l < s, s < e, e < u, u < p.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
Local Instance larger_equations_pointwise_products : HasProduct P
  := @FctCat_HasProduct _ _ SetCat_HasProduct.
Local Instance larger_equations_pointwise_terminal : HasTerminal P
  := @FctCat_HasTerminal _ _ SetCat_HasTerminal.
Let G := Gluing (@IdF P).
Let O (A : Ty B) : Ob G := NormalizationRelationOb@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _} A.
Let products (X Y : P) := @product_universal P larger_equations_pointwise_products X Y.
Local Instance larger_equations_gluing_products : HasProduct G := Gluing_HasProduct IdF products.
Local Instance larger_equations_gluing_terminal : HasTerminal G := Gluing_HasTerminal IdF.

Definition larger_equations_map (A : Ty B)
  : @Hom G (O (ty_arr ty_unit A)) (O A) := RealizationUnitInputM A.
Definition larger_equations_iso (A : Ty B) : is_iso (larger_equations_map A)
  := realization_unit_input_is_iso A.
Definition larger_equations_exp (A : Ty B)
  : @is_exp G larger_equations_gluing_products (O ty_unit) (O A)
      (O (ty_arr ty_unit A)) (RealizationGluingAppM ty_unit A)
  := realization_unit_input_exp A.
Example larger_equations_inverse_syntax (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O A) Γ)
  : lower (comma_right (larger_equations_iso A).1 Γ t) = tm_lam (rename (lower t) ren_weaken)
  := eq_refl.
Example larger_equations_inverse_value (A : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ)
    (z : comma_left_ob (O A) Γ) (w : SemF ty_unit Δ)
  : lower (snd (comma_left (larger_equations_iso A).1 Γ z).1) Δ ρ w =
      fmap (SemF A) ρ (lower (snd z.1)) := eq_refl.
Example larger_equations_forward_syntax (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr ty_unit A)) Γ)
  : lower (comma_right (larger_equations_map A) Γ t) = tm_app (lower t) tm_unit := eq_refl.
Example larger_equations_roundtrip (A : Ty B)
  : (larger_equations_iso A).1 ∘ larger_equations_map A ≈ id.
Proof. exact (fst (larger_equations_iso A).2). Qed.
Example larger_equations_rewrite (A : Ty B) (Γ : Ctx B)
    (x y : comma_left_ob (O A) Γ) (h : x ≈S y)
  : comma_left (larger_equations_iso A).1 Γ x ≈S comma_left (larger_equations_iso A).1 Γ y.
Proof. rewrite h. reflexivity. Qed.
Fail Definition larger_equations_native_roundtrip (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr ty_unit A)) Γ)
  : comma_right ((larger_equations_iso A).1 ∘ larger_equations_map A) Γ t = t := eq_refl.
Context (HE : HasExponential larger_equations_gluing_products).
Local Existing Instance HE.
Definition larger_equations_comparison (A : Ty B)
  : @Hom G (O (ty_arr ty_unit A)) (O A ^ O ty_unit)
  := RealizationArrowComparisonM HE ty_unit A.
Definition larger_equations_comparison_iso (A : Ty B) : is_iso (larger_equations_comparison A)
  := realization_unit_input_comparison_iso HE A.
Example larger_equations_stored_inverse (A : Ty B)
  : (larger_equations_comparison_iso A).1 = (larger_equations_exp A (O A ^ O ty_unit)%ob eval).1
  := eq_refl.
End larger_equations.
