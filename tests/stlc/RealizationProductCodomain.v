From Cats Require Import
  STLC.RealizationProductCodomain
  STLC.CategoricalGluing
  STLC.LogicalRelation
  Instance.Set.Kripke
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

(** * Candidate Products on the Actual Relation Objects *)

(** ** larger_semantics

    Independent equation and semantic bounds remain strict. *)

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

Definition larger_semantics_eval (U V : Ty B)
  : @Hom G ((O (ty_arr ty_unit U) × O (ty_arr ty_unit V)) × O ty_unit)
      (O (ty_prod U V)) := RealizationProductEvalM ty_unit U V
      (evU := RealizationGluingAppM ty_unit U) (evV := RealizationGluingAppM ty_unit V).
Definition larger_semantics_exp (U V : Ty B)
  : @is_exp G larger_semantics_gluing_products (O ty_unit) (O (ty_prod U V))
      (O (ty_arr ty_unit U) × O (ty_arr ty_unit V)) (larger_semantics_eval U V)
  := realization_unit_input_product_exp U V.
Definition larger_semantics_iso (U V : Ty B)
  : O (ty_arr ty_unit (ty_prod U V)) ≅ (O (ty_arr ty_unit U) × O (ty_arr ty_unit V))
  := realization_unit_input_product_iso U V.
Example larger_semantics_syntax (U V : Ty B) (Γ : Ctx B)
    (f : comma_right_ob (O (ty_arr ty_unit U)) Γ)
    (g : comma_right_ob (O (ty_arr ty_unit V)) Γ) (a : comma_right_ob (O ty_unit) Γ)
  : lower (comma_right (larger_semantics_eval U V) Γ ((f,g),a)) =
      tm_pair (tm_app (lower f) (lower a)) (tm_app (lower g) (lower a)) := eq_refl.
Example larger_semantics_values (U V : Ty B) (Γ : Ctx B)
    (f : comma_left_ob (O (ty_arr ty_unit U)) Γ)
    (g : comma_left_ob (O (ty_arr ty_unit V)) Γ) (a : comma_left_ob (O ty_unit) Γ)
  : lower (snd (comma_left (larger_semantics_eval U V) Γ ((f,g),a)).1) =
      (kripke_eval (SemF ty_unit) (SemF U) (lower (snd f.1)) (lower (snd a.1)),
       kripke_eval (SemF ty_unit) (SemF V) (lower (snd g.1)) (lower (snd a.1)))
  := eq_refl.
Example larger_semantics_selected_inverse (U V : Ty B)
  : (larger_semantics_iso U V).2.1 =
      (realization_unit_input_exp (ty_prod U V) _ (larger_semantics_eval U V)).1 := eq_refl.
Example larger_semantics_rewrite (U V : Ty B) (Γ : Ctx B)
    (x y : comma_right_ob (((O (ty_arr ty_unit U) × O (ty_arr ty_unit V)) × O ty_unit)%ob) Γ)
    (h : x ≈S y)
  : comma_right (larger_semantics_eval U V) Γ x ≈S comma_right (larger_semantics_eval U V) Γ y.
Proof. rewrite h. reflexivity. Qed.
End larger_semantics.

(** ** larger_equations

    Independent equation and semantic bounds remain strict. *)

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

Definition larger_equations_eval (U V : Ty B)
  : @Hom G ((O (ty_arr ty_unit U) × O (ty_arr ty_unit V)) × O ty_unit)
      (O (ty_prod U V)) := RealizationProductEvalM ty_unit U V
      (evU := RealizationGluingAppM ty_unit U) (evV := RealizationGluingAppM ty_unit V).
Definition larger_equations_exp (U V : Ty B)
  : @is_exp G larger_equations_gluing_products (O ty_unit) (O (ty_prod U V))
      (O (ty_arr ty_unit U) × O (ty_arr ty_unit V)) (larger_equations_eval U V)
  := realization_unit_input_product_exp U V.
Definition larger_equations_iso (U V : Ty B)
  : O (ty_arr ty_unit (ty_prod U V)) ≅ (O (ty_arr ty_unit U) × O (ty_arr ty_unit V))
  := realization_unit_input_product_iso U V.
Example larger_equations_syntax (U V : Ty B) (Γ : Ctx B)
    (f : comma_right_ob (O (ty_arr ty_unit U)) Γ)
    (g : comma_right_ob (O (ty_arr ty_unit V)) Γ) (a : comma_right_ob (O ty_unit) Γ)
  : lower (comma_right (larger_equations_eval U V) Γ ((f,g),a)) =
      tm_pair (tm_app (lower f) (lower a)) (tm_app (lower g) (lower a)) := eq_refl.
Example larger_equations_values (U V : Ty B) (Γ : Ctx B)
    (f : comma_left_ob (O (ty_arr ty_unit U)) Γ)
    (g : comma_left_ob (O (ty_arr ty_unit V)) Γ) (a : comma_left_ob (O ty_unit) Γ)
  : lower (snd (comma_left (larger_equations_eval U V) Γ ((f,g),a)).1) =
      (kripke_eval (SemF ty_unit) (SemF U) (lower (snd f.1)) (lower (snd a.1)),
       kripke_eval (SemF ty_unit) (SemF V) (lower (snd g.1)) (lower (snd a.1)))
  := eq_refl.
Example larger_equations_selected_inverse (U V : Ty B)
  : (larger_equations_iso U V).2.1 =
      (realization_unit_input_exp (ty_prod U V) _ (larger_equations_eval U V)).1 := eq_refl.
Example larger_equations_rewrite (U V : Ty B) (Γ : Ctx B)
    (x y : comma_right_ob (((O (ty_arr ty_unit U) × O (ty_arr ty_unit V)) × O ty_unit)%ob) Γ)
    (h : x ≈S y)
  : comma_right (larger_equations_eval U V) Γ x ≈S comma_right (larger_equations_eval U V) Γ y.
Proof. rewrite h. reflexivity. Qed.
End larger_equations.
