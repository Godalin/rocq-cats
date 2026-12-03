From Cats Require Import
  STLC.RealizationTerminalArrow
  STLC.CategoricalGluing
  STLC.LogicalRelation
  Instance.Set.Kripke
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

(** * Unit-Codomain Relation Exponentials *)

(** ** larger_semantics

    Independent semantic and equational bounds remain strict. *)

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

Definition larger_semantics_terminal (A : Ty B)
  : @is_terminal G (O (ty_arr A ty_unit))
  := realization_unit_arrow_terminal A.
Definition larger_semantics_exponential (A : Ty B)
  : @is_exp G larger_semantics_gluing_products (O A) (O ty_unit)
      (O (ty_arr A ty_unit)) (RealizationGluingAppM A ty_unit)
  := realization_unit_arrow_exp A.
Example larger_semantics_syntax (A : Ty B) (Γ : Ctx B) (z : comma_left_ob (@Term G larger_semantics_gluing_terminal) Γ)
  : lower (fst (comma_left (RealizationUnitArrowM A) Γ z).1) = tm_lam tm_unit
  := eq_refl.
Example larger_semantics_value (A : Ty B) (Γ Δ : Ctx B)
    (z : comma_left_ob (@Term G larger_semantics_gluing_terminal) Γ)
    (ρ : Ren Δ Γ) (a : SemF A Δ)
  : lower (snd (comma_left (RealizationUnitArrowM A) Γ z).1) Δ ρ a = tt
  := eq_refl.
Example larger_semantics_witness (A : Ty B) (Γ Δ : Ctx B)
    (z : comma_left_ob (@Term G larger_semantics_gluing_terminal) Γ)
    (ρ : Ren Δ Γ) (a : Tm Δ A) (v : SemF A Δ) (h : Realizes A Δ a v)
  : (comma_left (RealizationUnitArrowM A) Γ z).2 Δ ρ a v h = tt := eq_refl.
Context (HE : HasExponential larger_semantics_gluing_products).
Local Existing Instance HE.
Definition larger_semantics_comparison (A : Ty B)
  : @Hom G (O (ty_arr A ty_unit)) (O ty_unit ^ O A)
  := RealizationArrowComparisonM HE A ty_unit.
Definition larger_semantics_comparison_iso (A : Ty B)
  : is_iso (larger_semantics_comparison A)
  := realization_unit_arrow_comparison_iso HE A.
Example larger_semantics_inverse_syntax (A : Ty B) (Γ : Ctx B)
    (z : comma_right_ob (O ty_unit ^ O A) Γ)
  : lower (comma_right (larger_semantics_comparison_iso A).1 Γ z) = tm_lam tm_unit
  := eq_refl.
Example larger_semantics_inverse_rewrite (A : Ty B) (Γ : Ctx B)
    (x y : comma_right_ob (O ty_unit ^ O A) Γ) (h : x ≈S y)
  : comma_right (larger_semantics_comparison_iso A).1 Γ x ≈S
      comma_right (larger_semantics_comparison_iso A).1 Γ y.
Proof. rewrite h. reflexivity. Qed.
Fail Definition larger_semantics_native_roundtrip (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A ty_unit)) Γ)
  : comma_right ((larger_semantics_comparison_iso A).1 ∘ larger_semantics_comparison A) Γ t = t
  := eq_refl.
End larger_semantics.

(** ** larger_equations

    Independent semantic and equational bounds remain strict. *)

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

Definition larger_equations_terminal (A : Ty B)
  : @is_terminal G (O (ty_arr A ty_unit))
  := realization_unit_arrow_terminal A.
Definition larger_equations_exponential (A : Ty B)
  : @is_exp G larger_equations_gluing_products (O A) (O ty_unit)
      (O (ty_arr A ty_unit)) (RealizationGluingAppM A ty_unit)
  := realization_unit_arrow_exp A.
Example larger_equations_syntax (A : Ty B) (Γ : Ctx B) (z : comma_left_ob (@Term G larger_equations_gluing_terminal) Γ)
  : lower (fst (comma_left (RealizationUnitArrowM A) Γ z).1) = tm_lam tm_unit
  := eq_refl.
Example larger_equations_value (A : Ty B) (Γ Δ : Ctx B)
    (z : comma_left_ob (@Term G larger_equations_gluing_terminal) Γ)
    (ρ : Ren Δ Γ) (a : SemF A Δ)
  : lower (snd (comma_left (RealizationUnitArrowM A) Γ z).1) Δ ρ a = tt
  := eq_refl.
Example larger_equations_witness (A : Ty B) (Γ Δ : Ctx B)
    (z : comma_left_ob (@Term G larger_equations_gluing_terminal) Γ)
    (ρ : Ren Δ Γ) (a : Tm Δ A) (v : SemF A Δ) (h : Realizes A Δ a v)
  : (comma_left (RealizationUnitArrowM A) Γ z).2 Δ ρ a v h = tt := eq_refl.
Context (HE : HasExponential larger_equations_gluing_products).
Local Existing Instance HE.
Definition larger_equations_comparison (A : Ty B)
  : @Hom G (O (ty_arr A ty_unit)) (O ty_unit ^ O A)
  := RealizationArrowComparisonM HE A ty_unit.
Definition larger_equations_comparison_iso (A : Ty B)
  : is_iso (larger_equations_comparison A)
  := realization_unit_arrow_comparison_iso HE A.
Example larger_equations_inverse_syntax (A : Ty B) (Γ : Ctx B)
    (z : comma_right_ob (O ty_unit ^ O A) Γ)
  : lower (comma_right (larger_equations_comparison_iso A).1 Γ z) = tm_lam tm_unit
  := eq_refl.
Example larger_equations_inverse_rewrite (A : Ty B) (Γ : Ctx B)
    (x y : comma_right_ob (O ty_unit ^ O A) Γ) (h : x ≈S y)
  : comma_right (larger_equations_comparison_iso A).1 Γ x ≈S
      comma_right (larger_equations_comparison_iso A).1 Γ y.
Proof. rewrite h. reflexivity. Qed.
Fail Definition larger_equations_native_roundtrip (A : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A ty_unit)) Γ)
  : comma_right ((larger_equations_comparison_iso A).1 ∘ larger_equations_comparison A) Γ t = t
  := eq_refl.
End larger_equations.

