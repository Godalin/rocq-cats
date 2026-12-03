From Cats Require Import
  STLC.RealizationApplication
  STLC.CategoricalGluing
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

(** * Native Application on the Actual Relation Objects *)

(** ** larger_semantics

    Keep semantic and equational witnesses at separate strict bounds. *)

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

Definition larger_semantics_application (A U : Ty B)
  : @Hom G (O (ty_arr A U) × O A) (O U)
  := RealizationGluingAppM A U.
Definition larger_semantics_indexed_application (A U : Ty B)
  : @Hom G (O (ty_prod (ty_arr A U) A)) (O U)
  := RealizationApplicationM A U.

Example larger_semantics_syntax (A U : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A U)) Γ) (a : comma_right_ob (O A) Γ)
  : lower (comma_right (larger_semantics_application A U) Γ (t,a)) =
      tm_app (lower t) (lower a) := eq_refl.

Example larger_semantics_values (A U : Ty B) (Γ : Ctx B)
    (t : comma_left_ob (O (ty_arr A U)) Γ) (a : comma_left_ob (O A) Γ)
  : lower (snd (comma_left (larger_semantics_application A U) Γ (t,a)).1) =
      kripke_eval (SemF A) (SemF U) (lower (snd t.1)) (lower (snd a.1))
  := eq_refl.

Example larger_semantics_rewrite (A U : Ty B) (Γ : Ctx B)
    (x y : comma_left_ob (O (ty_arr A U)) Γ) (a : comma_left_ob (O A) Γ)
    (h : x ≈S y)
  : comma_left (larger_semantics_application A U) Γ (x,a) ≈S
      comma_left (larger_semantics_application A U) Γ (y,a).
Proof.
  assert (H : (x,a) ≈S (y,a)) by (split; [exact h | reflexivity]).
  rewrite H. reflexivity.
Qed.
Example larger_semantics_unit_witness (A : Ty B) (Γ : Ctx B)
    (t : comma_left_ob (O (ty_arr A ty_unit)) Γ) (a : comma_left_ob (O A) Γ)
  : (comma_left (larger_semantics_application A ty_unit) Γ (t,a)).2 = tt.
Proof. destruct t as [[[t] [v]] h], a as [[[a] [w]] k]. exact eq_refl. Qed.
Context (HE : HasExponential larger_semantics_gluing_products).
Local Existing Instance HE.
Definition larger_semantics_comparison (A U : Ty B)
  : @Hom G (O (ty_arr A U)) (O U ^ O A)
  := RealizationArrowComparisonM HE A U.
Example larger_semantics_comparison_eval (A U : Ty B)
  : eval ∘ (larger_semantics_comparison A U × id) ≈ larger_semantics_application A U.
Proof. exact (realization_arrow_comparison_eval HE A U). Qed.
End larger_semantics.

(** ** larger_equations

    Keep semantic and equational witnesses at separate strict bounds. *)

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

Definition larger_equations_application (A U : Ty B)
  : @Hom G (O (ty_arr A U) × O A) (O U)
  := RealizationGluingAppM A U.
Definition larger_equations_indexed_application (A U : Ty B)
  : @Hom G (O (ty_prod (ty_arr A U) A)) (O U)
  := RealizationApplicationM A U.

Example larger_equations_syntax (A U : Ty B) (Γ : Ctx B)
    (t : comma_right_ob (O (ty_arr A U)) Γ) (a : comma_right_ob (O A) Γ)
  : lower (comma_right (larger_equations_application A U) Γ (t,a)) =
      tm_app (lower t) (lower a) := eq_refl.

Example larger_equations_values (A U : Ty B) (Γ : Ctx B)
    (t : comma_left_ob (O (ty_arr A U)) Γ) (a : comma_left_ob (O A) Γ)
  : lower (snd (comma_left (larger_equations_application A U) Γ (t,a)).1) =
      kripke_eval (SemF A) (SemF U) (lower (snd t.1)) (lower (snd a.1))
  := eq_refl.

Example larger_equations_rewrite (A U : Ty B) (Γ : Ctx B)
    (x y : comma_left_ob (O (ty_arr A U)) Γ) (a : comma_left_ob (O A) Γ)
    (h : x ≈S y)
  : comma_left (larger_equations_application A U) Γ (x,a) ≈S
      comma_left (larger_equations_application A U) Γ (y,a).
Proof.
  assert (H : (x,a) ≈S (y,a)) by (split; [exact h | reflexivity]).
  rewrite H. reflexivity.
Qed.
Example larger_equations_unit_witness (A : Ty B) (Γ : Ctx B)
    (t : comma_left_ob (O (ty_arr A ty_unit)) Γ) (a : comma_left_ob (O A) Γ)
  : (comma_left (larger_equations_application A ty_unit) Γ (t,a)).2 = tt.
Proof. destruct t as [[[t] [v]] h], a as [[[a] [w]] k]. exact eq_refl. Qed.
Context (HE : HasExponential larger_equations_gluing_products).
Local Existing Instance HE.
Definition larger_equations_comparison (A U : Ty B)
  : @Hom G (O (ty_arr A U)) (O U ^ O A)
  := RealizationArrowComparisonM HE A U.
Example larger_equations_comparison_eval (A U : Ty B)
  : eval ∘ (larger_equations_comparison A U × id) ≈ larger_equations_application A U.
Proof. exact (realization_arrow_comparison_eval HE A U). Qed.
End larger_equations.

