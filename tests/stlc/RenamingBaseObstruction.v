From Cats Require Import
  STLC.RenamingBaseObstruction
  STLC.CategoricalGluing
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  Cat.Exponential.Core
  Cat.CCC.Core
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

(** * A Genuine Base-Codomain Obstruction *)

(** ** larger_semantics

    Keep the actual relation objects and independent evidence bounds. *)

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

Context (label : B).
Let T := ty_base label.
Let Γf : Ctx B := ctx_snoc ctx_empty (ty_arr T T).
Let Γx : Ctx B := ctx_snoc Γf T.
Let f0 : Var Γf (ty_arr T T) := @var_zero B ctx_empty (ty_arr T T).
Let fx : Var Γx (ty_arr T T) := @ren_weaken B Γf T (ty_arr T T) f0.
Let xx : Var Γx T := @var_zero B Γf T.
Definition larger_semantics_probe : @Hom G (O (ty_arr T T) × O T) (O T)
  := NormalizedBaseProbeM label.
Definition larger_semantics_not_exp
  : @is_exp G larger_semantics_gluing_products (O T) (O T) (O (ty_arr T T))
      (RealizationGluingAppM T T) → False := normalization_base_not_exp label.
Example larger_semantics_variable_branch
  : lower (comma_right larger_semantics_probe Γx ({|lower := tm_var fx|}, {|lower := tm_var xx|})) =
      tm_app (tm_var fx) (tm_var xx) := eq_refl.
Example larger_semantics_application_branch
  : lower (comma_right larger_semantics_probe Γx
      ({|lower := tm_var fx|}, {|lower := tm_app (tm_var fx) (tm_var xx)|})) =
      tm_app (tm_var fx) (tm_var xx) := eq_refl.
Let rf : comma_left_ob (O (ty_arr T T)) Γx := OpenEvaluationGlueN (ty_arr T T) Γx {|lower := tm_var fx|}.
Let rx : comma_left_ob (O T) Γx := OpenEvaluationGlueN T Γx {|lower := tm_var xx|}.
Example larger_semantics_realized_syntax
  : lower (fst (comma_left larger_semantics_probe Γx (rf,rx)).1) = tm_app (tm_var fx) (tm_var xx) := eq_refl.
Example larger_semantics_realized_value
  : lower (lower (snd (comma_left larger_semantics_probe Γx (rf,rx)).1)) =
      ne_app (ne_var fx) (nf_base (ne_var xx)) := eq_refl.
Example larger_semantics_rewrite (Γ : Ctx B)
    (x y : comma_right_ob ((O (ty_arr T T) × O T)%ob) Γ) (h : x ≈S y)
  : comma_right larger_semantics_probe Γ x ≈S comma_right larger_semantics_probe Γ y.
Proof. rewrite h. reflexivity. Qed.
End larger_semantics.

(** ** larger_equations

    Keep the actual relation objects and independent evidence bounds. *)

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

Context (label : B).
Let T := ty_base label.
Let Γf : Ctx B := ctx_snoc ctx_empty (ty_arr T T).
Let Γx : Ctx B := ctx_snoc Γf T.
Let f0 : Var Γf (ty_arr T T) := @var_zero B ctx_empty (ty_arr T T).
Let fx : Var Γx (ty_arr T T) := @ren_weaken B Γf T (ty_arr T T) f0.
Let xx : Var Γx T := @var_zero B Γf T.
Definition larger_equations_probe : @Hom G (O (ty_arr T T) × O T) (O T)
  := NormalizedBaseProbeM label.
Definition larger_equations_not_exp
  : @is_exp G larger_equations_gluing_products (O T) (O T) (O (ty_arr T T))
      (RealizationGluingAppM T T) → False := normalization_base_not_exp label.
Example larger_equations_variable_branch
  : lower (comma_right larger_equations_probe Γx ({|lower := tm_var fx|}, {|lower := tm_var xx|})) =
      tm_app (tm_var fx) (tm_var xx) := eq_refl.
Example larger_equations_application_branch
  : lower (comma_right larger_equations_probe Γx
      ({|lower := tm_var fx|}, {|lower := tm_app (tm_var fx) (tm_var xx)|})) =
      tm_app (tm_var fx) (tm_var xx) := eq_refl.
Let rf : comma_left_ob (O (ty_arr T T)) Γx := OpenEvaluationGlueN (ty_arr T T) Γx {|lower := tm_var fx|}.
Let rx : comma_left_ob (O T) Γx := OpenEvaluationGlueN T Γx {|lower := tm_var xx|}.
Example larger_equations_realized_syntax
  : lower (fst (comma_left larger_equations_probe Γx (rf,rx)).1) = tm_app (tm_var fx) (tm_var xx) := eq_refl.
Example larger_equations_realized_value
  : lower (lower (snd (comma_left larger_equations_probe Γx (rf,rx)).1)) =
      ne_app (ne_var fx) (nf_base (ne_var xx)) := eq_refl.
Example larger_equations_rewrite (Γ : Ctx B)
    (x y : comma_right_ob ((O (ty_arr T T) × O T)%ob) Γ) (h : x ≈S y)
  : comma_right larger_equations_probe Γ x ≈S comma_right larger_equations_probe Γ y.
Proof. rewrite h. reflexivity. Qed.
End larger_equations.


(** ** An Actually Supplied Full Ambient CCC

    World laws lie above the common ambient carrier/equality bound. *)

Section ActualAmbientCCC.
Universes b r s l e u.
Constraint b < r, r < e, e < s, s < u, u < l.
Context {B : Type@{b}} (label : B).
Let M := RenamingGluing_CCC@{b r l u
  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} B.
Let G : Cat := M.
Local Instance actual_ambient_products
  : HasProduct G
  := CartCat_hasProduct M.
Let HE : HasExponential actual_ambient_products := CCC_hasExponential M.
Local Existing Instance HE.
Let O (A : Ty B) : Ob G := NormalizationRelationOb@{b r s l e u u
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _} A.
Let T := ty_base label.
Definition actual_ambient_comparison : Hom (O (ty_arr T T)) (O T ^ O T)
  := RealizationArrowComparisonM HE T T.
Definition actual_ambient_not_iso : is_iso actual_ambient_comparison → False
  := normalization_base_comparison_not_iso label HE.
End ActualAmbientCCC.


(** ** Opposite Evidence Order with an Actual Ambient Choice *)

Section ActualAmbientDual.
Universes b r s l e u.
Constraint r < b, b < l, l < s, s < e, e < u.
Context {B : Type@{b}} (label : B).
Let M := RenamingGluing_CCC@{b r l u
  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} B.
Let G : Cat := M.
Local Instance actual_ambient_products_dual
  : HasProduct G
  := CartCat_hasProduct M.
Let HE
  : HasExponential actual_ambient_products_dual
  := CCC_hasExponential M.
Local Existing Instance HE.
Let O (A : Ty B) : Ob G := NormalizationRelationOb@{b r s l e u u
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _} A.
Let T := ty_base label.
Definition actual_ambient_comparison_dual : Hom (O (ty_arr T T)) (O T ^ O T)
  := RealizationArrowComparisonM HE T T.
Definition actual_ambient_not_iso_dual : is_iso actual_ambient_comparison_dual → False
  := normalization_base_comparison_not_iso label HE.
End ActualAmbientDual.
