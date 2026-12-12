From Cats Require Import
  STLC.RealizationFunctionProduct
  STLC.CategoricalGluing
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  Cat.Exponential.Product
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

(** * Actual Functions into Products, with Independent Bounds *)

(** ** larger_semantics

    Test the original family without a global exponential choice. *)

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

Definition larger_semantics_map (A U V : Ty B)
  : @Hom G (O (ty_arr A (ty_prod U V))) (O (ty_arr A U) × O (ty_arr A V))
  := RealizationFunctionProductM A U V.
Definition larger_semantics_iso (A U V : Ty B) : is_iso (larger_semantics_map A U V)
  := realization_function_product_is_iso A U V.
Example larger_semantics_syntax (A U V : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A (ty_prod U V))) Γ)
  : comma_right (larger_semantics_map A U V) Γ t =
      ({|lower := function_fst_tm (lower t)|}, {|lower := function_snd_tm (lower t)|})
  := eq_refl.
Example larger_semantics_inverse_syntax (A U V : Ty B) (Γ : Ctx B)
    (f : comma_right_ob (O (ty_arr A U)) Γ) (g : comma_right_ob (O (ty_arr A V)) Γ)
  : lower (comma_right (larger_semantics_iso A U V).1 Γ (f,g)) =
      function_pair_tm (lower f) (lower g) := eq_refl.
Example larger_semantics_first_value (A U V : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ) (a : SemF A Δ)
    (z : comma_left_ob (O (ty_arr A (ty_prod U V))) Γ)
  : lower (snd (fst (comma_left (larger_semantics_map A U V) Γ z)).1) Δ ρ a =
      fst (lower (snd z.1) Δ ρ a) := eq_refl.
Example larger_semantics_inverse_value (A U V : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ) (a : SemF A Δ)
    (f : comma_left_ob (O (ty_arr A U)) Γ) (g : comma_left_ob (O (ty_arr A V)) Γ)
  : lower (snd (comma_left (larger_semantics_iso A U V).1 Γ (f,g)).1) Δ ρ a =
      (lower (snd f.1) Δ ρ a, lower (snd g.1) Δ ρ a) := eq_refl.
Example larger_semantics_roundtrip (A U V : Ty B)
  : (larger_semantics_iso A U V).1 ∘ larger_semantics_map A U V ≈ id.
Proof. exact (fst (larger_semantics_iso A U V).2). Qed.
Example larger_semantics_rewrite (A U V : Ty B) (Γ : Ctx B)
    (x y : comma_left_ob ((O (ty_arr A U) × O (ty_arr A V))%ob) Γ) (h : x ≈S y)
  : comma_left (larger_semantics_iso A U V).1 Γ x ≈S comma_left (larger_semantics_iso A U V).1 Γ y.
Proof. rewrite h. reflexivity. Qed.
Fail Definition larger_semantics_native_roundtrip (A U V : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A (ty_prod U V))) Γ)
  : comma_right ((larger_semantics_iso A U V).1 ∘ larger_semantics_map A U V) Γ t = t := eq_refl.
Definition larger_semantics_variable (A U V : Ty B)
  : comma_left_ob (O (ty_arr A (ty_prod U V)))
      (ctx_snoc ctx_empty (ty_arr A (ty_prod U V)))
  := OpenEvaluationGlueN (ty_arr A (ty_prod U V)) _ ({|lower := tm_var var_zero|}).
Example larger_semantics_variable_roundtrip (A U V : Ty B)
  : lower (fst (comma_left ((larger_semantics_iso A U V).1 ∘ larger_semantics_map A U V) _
      (larger_semantics_variable A U V)).1) =
      function_pair_tm (function_fst_tm (tm_var var_zero))
        (function_snd_tm (tm_var var_zero)) := eq_refl.
Definition larger_semantics_clause (A U : Ty B) : Type
  := @is_exp G larger_semantics_gluing_products (O A) (O U) (O (ty_arr A U))
      (RealizationGluingAppM A U).
Definition larger_semantics_product_clause (A U V : Ty B)
    (HU : larger_semantics_clause A U) (HV : larger_semantics_clause A V)
  : larger_semantics_clause A (ty_prod U V)
  := realization_function_product_exp A U V HU HV.
Definition larger_semantics_actual_unit_input (U V : Ty B)
  : larger_semantics_clause ty_unit (ty_prod U V)
  := larger_semantics_product_clause ty_unit U V
      (realization_unit_input_exp U) (realization_unit_input_exp V).
Example larger_semantics_selected_transpose (A U V : Ty B)
    (HU : larger_semantics_clause A U) (HV : larger_semantics_clause A V)
    (Z : Ob G) (f : Hom (Z × O A) (O (ty_prod U V)))
  : (larger_semantics_product_clause A U V HU HV Z f).1 =
      (larger_semantics_iso A U V).1 ∘ (realization_product_exp A U V HU HV Z f).1 := eq_refl.
Example larger_semantics_stored_witness (A U V : Ty B) (Γ : Ctx B)
    (f : comma_left_ob (O (ty_arr A U)) Γ) (g : comma_left_ob (O (ty_arr A V)) Γ)
  : (comma_left (larger_semantics_iso A U V).1 Γ (f,g)).2 =
      @function_pair_realizes B Γ A U V
        (lower (fst f.1)) (lower (fst g.1))
        (lower (snd f.1)) (lower (snd g.1)) f.2 g.2 := eq_refl.
Example larger_semantics_unit_witness (A : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ)
    (a : Tm Δ A) (v : SemF A Δ) (h : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} A Δ a v)
    (f g : comma_left_ob (O (ty_arr A ty_unit)) Γ)
  : (comma_left (larger_semantics_iso A ty_unit ty_unit).1 Γ (f,g)).2 Δ ρ a v h = (tt,tt)
  := eq_refl.
End larger_semantics.

(** ** larger_equations

    Test the original family without a global exponential choice. *)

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

Definition larger_equations_map (A U V : Ty B)
  : @Hom G (O (ty_arr A (ty_prod U V))) (O (ty_arr A U) × O (ty_arr A V))
  := RealizationFunctionProductM A U V.
Definition larger_equations_iso (A U V : Ty B) : is_iso (larger_equations_map A U V)
  := realization_function_product_is_iso A U V.
Example larger_equations_syntax (A U V : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A (ty_prod U V))) Γ)
  : comma_right (larger_equations_map A U V) Γ t =
      ({|lower := function_fst_tm (lower t)|}, {|lower := function_snd_tm (lower t)|})
  := eq_refl.
Example larger_equations_inverse_syntax (A U V : Ty B) (Γ : Ctx B)
    (f : comma_right_ob (O (ty_arr A U)) Γ) (g : comma_right_ob (O (ty_arr A V)) Γ)
  : lower (comma_right (larger_equations_iso A U V).1 Γ (f,g)) =
      function_pair_tm (lower f) (lower g) := eq_refl.
Example larger_equations_first_value (A U V : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ) (a : SemF A Δ)
    (z : comma_left_ob (O (ty_arr A (ty_prod U V))) Γ)
  : lower (snd (fst (comma_left (larger_equations_map A U V) Γ z)).1) Δ ρ a =
      fst (lower (snd z.1) Δ ρ a) := eq_refl.
Example larger_equations_inverse_value (A U V : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ) (a : SemF A Δ)
    (f : comma_left_ob (O (ty_arr A U)) Γ) (g : comma_left_ob (O (ty_arr A V)) Γ)
  : lower (snd (comma_left (larger_equations_iso A U V).1 Γ (f,g)).1) Δ ρ a =
      (lower (snd f.1) Δ ρ a, lower (snd g.1) Δ ρ a) := eq_refl.
Example larger_equations_roundtrip (A U V : Ty B)
  : (larger_equations_iso A U V).1 ∘ larger_equations_map A U V ≈ id.
Proof. exact (fst (larger_equations_iso A U V).2). Qed.
Example larger_equations_rewrite (A U V : Ty B) (Γ : Ctx B)
    (x y : comma_left_ob ((O (ty_arr A U) × O (ty_arr A V))%ob) Γ) (h : x ≈S y)
  : comma_left (larger_equations_iso A U V).1 Γ x ≈S comma_left (larger_equations_iso A U V).1 Γ y.
Proof. rewrite h. reflexivity. Qed.
Fail Definition larger_equations_native_roundtrip (A U V : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A (ty_prod U V))) Γ)
  : comma_right ((larger_equations_iso A U V).1 ∘ larger_equations_map A U V) Γ t = t := eq_refl.
Definition larger_equations_variable (A U V : Ty B)
  : comma_left_ob (O (ty_arr A (ty_prod U V)))
      (ctx_snoc ctx_empty (ty_arr A (ty_prod U V)))
  := OpenEvaluationGlueN (ty_arr A (ty_prod U V)) _ ({|lower := tm_var var_zero|}).
Example larger_equations_variable_roundtrip (A U V : Ty B)
  : lower (fst (comma_left ((larger_equations_iso A U V).1 ∘ larger_equations_map A U V) _
      (larger_equations_variable A U V)).1) =
      function_pair_tm (function_fst_tm (tm_var var_zero))
        (function_snd_tm (tm_var var_zero)) := eq_refl.
Definition larger_equations_clause (A U : Ty B) : Type
  := @is_exp G larger_equations_gluing_products (O A) (O U) (O (ty_arr A U))
      (RealizationGluingAppM A U).
Definition larger_equations_product_clause (A U V : Ty B)
    (HU : larger_equations_clause A U) (HV : larger_equations_clause A V)
  : larger_equations_clause A (ty_prod U V)
  := realization_function_product_exp A U V HU HV.
Definition larger_equations_actual_unit_input (U V : Ty B)
  : larger_equations_clause ty_unit (ty_prod U V)
  := larger_equations_product_clause ty_unit U V
      (realization_unit_input_exp U) (realization_unit_input_exp V).
Example larger_equations_selected_transpose (A U V : Ty B)
    (HU : larger_equations_clause A U) (HV : larger_equations_clause A V)
    (Z : Ob G) (f : Hom (Z × O A) (O (ty_prod U V)))
  : (larger_equations_product_clause A U V HU HV Z f).1 =
      (larger_equations_iso A U V).1 ∘ (realization_product_exp A U V HU HV Z f).1 := eq_refl.
Example larger_equations_stored_witness (A U V : Ty B) (Γ : Ctx B)
    (f : comma_left_ob (O (ty_arr A U)) Γ) (g : comma_left_ob (O (ty_arr A V)) Γ)
  : (comma_left (larger_equations_iso A U V).1 Γ (f,g)).2 =
      @function_pair_realizes B Γ A U V
        (lower (fst f.1)) (lower (fst g.1))
        (lower (snd f.1)) (lower (snd g.1)) f.2 g.2 := eq_refl.
Example larger_equations_unit_witness (A : Ty B) (Γ Δ : Ctx B) (ρ : Ren Δ Γ)
    (a : Tm Δ A) (v : SemF A Δ) (h : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} A Δ a v)
    (f g : comma_left_ob (O (ty_arr A ty_unit)) Γ)
  : (comma_left (larger_equations_iso A ty_unit ty_unit).1 Γ (f,g)).2 Δ ρ a v h = (tt,tt)
  := eq_refl.
End larger_equations.
