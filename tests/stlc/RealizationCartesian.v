From Cats Require Import
  STLC.RealizationCartesian
  STLC.CategoricalGluing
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

(** * Complete Realization Gluing Comparisons and Their Induced Model *)

(** ** larger_semantics

    Separate original semantics, equations and ambient bounds strictly. *)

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

Definition larger_semantics_product_map (A U : Ty B)
  : @Hom G (O (ty_prod A U)) ((O A × O U)%ob)
  := RealizationGluingProductM A U.
Definition larger_semantics_product_iso (A U : Ty B) : is_iso (larger_semantics_product_map A U)
  := realization_gluing_product_iso A U.
Definition larger_semantics_unit_map : @Hom G (O ty_unit) (@Term G larger_semantics_gluing_terminal)
  := RealizationGluingUnitM.
Definition larger_semantics_unit_iso : is_iso larger_semantics_unit_map := realization_gluing_unit_iso.

(** The complete model keeps exactly the selected object family. *)

Definition larger_semantics_model := RealizationCartCat@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (B := B).
Example larger_semantics_same_carrier
  : (larger_semantics_model : Cat) = InducedCat (Ty B) O
  := eq_refl.
Definition larger_semantics_inclusion
  : @IsCartF _ _ (CartCat_hasTerminal larger_semantics_model)
      (CartCat_hasProduct larger_semantics_model)
      (InducedInclusionF (Ty B) O)
  := RealizationInclusion_IsCartF.

(** Both sides' saved inverse operations retain their explicit syntax. *)

Example larger_semantics_base_inverse (A U : Ty B) (Γ : Ctx B) (t : Tm Γ A) (v : Tm Γ U)
  : lower (comma_right (larger_semantics_product_iso A U).1 Γ ({|lower := t|}, {|lower := v|}))
      = tm_pair t v
  := eq_refl.

(** The chosen model projection keeps the first original Type witness. *)

Example larger_semantics_projection_witness (A U : Ty B) (Γ : Ctx B)
    (z : comma_left_ob (O (ty_prod A U)) Γ)
  : (comma_left (@Cats.Cat.Product.Core.π1 larger_semantics_model
    (CartCat_hasProduct larger_semantics_model) A U) Γ z).2
      = fst z.2
  := eq_refl.

Example larger_semantics_unit_inverse_witness (Γ : Ctx B)
  : (comma_left larger_semantics_unit_iso.1 Γ tt).2 = tt
  := eq_refl.
(** The complete chosen product mediator computes on original syntax. *)

Example larger_semantics_model_pair (A : Ty B) (Γ : Ctx B) (z : comma_left_ob (O A) Γ)
  : lower (fst ((comma_left
      (@Cats.Cat.Product.Core.pair larger_semantics_model
        (CartCat_hasProduct larger_semantics_model) A A A id id)
      Γ z).1)) = tm_pair (lower (fst z.1)) (lower (fst z.1))
  := eq_refl.

Example larger_semantics_unit_base (Γ : Ctx B)
  : lower (comma_right larger_semantics_unit_iso.1 Γ tt) = tm_unit
  := eq_refl.
(** A whole-object round trip on a genuine product variable. *)

Let variable_world : Ctx B := ctx_snoc ctx_empty (ty_prod ty_unit ty_unit).
Definition larger_semantics_variable : comma_left_ob (O (ty_prod ty_unit ty_unit)) variable_world
  := (({|lower := tm_var var_zero|}, {|lower := (tt, tt)|}); (tt, tt)).
Definition larger_semantics_left_roundtrip
  := comma_left (larger_semantics_product_iso ty_unit ty_unit).1 variable_world
      (comma_left (larger_semantics_product_map ty_unit ty_unit) variable_world larger_semantics_variable).
Definition larger_semantics_base_roundtrip
  := comma_right (larger_semantics_product_iso ty_unit ty_unit).1 variable_world
      (comma_right (larger_semantics_product_map ty_unit ty_unit) variable_world
        {|lower := tm_var var_zero|}).

Example larger_semantics_matching_syntax
  : lower (fst larger_semantics_left_roundtrip.1) = lower larger_semantics_base_roundtrip
  := eq_refl.
Example larger_semantics_eta_syntax
  : lower larger_semantics_base_roundtrip =
      tm_pair (tm_fst (tm_var var_zero)) (tm_snd (tm_var var_zero))
  := eq_refl.
Example larger_semantics_roundtrip_specified : larger_semantics_left_roundtrip ≈S larger_semantics_variable.
Proof. exact (fst (fst (larger_semantics_product_iso ty_unit ty_unit).2) variable_world larger_semantics_variable). Qed.
Fail Example larger_semantics_roundtrip_native
  : lower larger_semantics_base_roundtrip = tm_var var_zero
  := eq_refl.
(** The complete terminal mediator retains the chosen unit witness. *)

Example larger_semantics_model_terminal (A : Ty B) (Γ : Ctx B)
    (z : comma_left_ob (O A) Γ)
  : (comma_left (@term larger_semantics_model
    (CartCat_hasTerminal larger_semantics_model) A) Γ z).2
    = tt
  := eq_refl.
(** Actual setoid rewriting through the selected syntax inverse. *)

Example larger_semantics_inverse_rewrite (A U : Ty B) (Γ : Ctx B)
    (x y : comma_right_ob (O A) Γ) (v : comma_right_ob (O U) Γ) (h : x ≈S y)
  : comma_right (larger_semantics_product_iso A U).1 Γ (x, v) ≈S
      comma_right (larger_semantics_product_iso A U).1 Γ (y, v).
Proof.
  assert (H : (x, v) ≈S (y, v)) by (split; [exact h | reflexivity]).
  rewrite H. reflexivity.
Qed.
End larger_semantics.

(** ** larger_equations

    Separate original semantics, equations and ambient bounds strictly. *)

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

Definition larger_equations_product_map (A U : Ty B)
  : @Hom G (O (ty_prod A U)) ((O A × O U)%ob)
  := RealizationGluingProductM A U.
Definition larger_equations_product_iso (A U : Ty B) : is_iso (larger_equations_product_map A U)
  := realization_gluing_product_iso A U.
Definition larger_equations_unit_map : @Hom G (O ty_unit) (@Term G larger_equations_gluing_terminal)
  := RealizationGluingUnitM.
Definition larger_equations_unit_iso : is_iso larger_equations_unit_map := realization_gluing_unit_iso.

(** The complete model keeps exactly the selected object family. *)

Definition larger_equations_model := RealizationCartCat@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (B := B).
Example larger_equations_same_carrier
  : (larger_equations_model : Cat) = InducedCat (Ty B) O
  := eq_refl.
Definition larger_equations_inclusion
  : @IsCartF _ _ (CartCat_hasTerminal larger_equations_model)
      (CartCat_hasProduct larger_equations_model)
      (InducedInclusionF (Ty B) O)
  := RealizationInclusion_IsCartF.

(** Both sides' saved inverse operations retain their explicit syntax. *)

Example larger_equations_base_inverse (A U : Ty B) (Γ : Ctx B) (t : Tm Γ A) (v : Tm Γ U)
  : lower (comma_right (larger_equations_product_iso A U).1 Γ ({|lower := t|}, {|lower := v|}))
      = tm_pair t v
  := eq_refl.

(** The chosen model projection keeps the first original Type witness. *)

Example larger_equations_projection_witness (A U : Ty B) (Γ : Ctx B)
    (z : comma_left_ob (O (ty_prod A U)) Γ)
  : (comma_left (@Cats.Cat.Product.Core.π1 larger_equations_model
    (CartCat_hasProduct larger_equations_model) A U) Γ z).2
      = fst z.2
  := eq_refl.

Example larger_equations_unit_inverse_witness (Γ : Ctx B)
  : (comma_left larger_equations_unit_iso.1 Γ tt).2 = tt
  := eq_refl.
(** The complete chosen product mediator computes on original syntax. *)

Example larger_equations_model_pair (A : Ty B) (Γ : Ctx B) (z : comma_left_ob (O A) Γ)
  : lower (fst ((comma_left
      (@Cats.Cat.Product.Core.pair larger_equations_model
        (CartCat_hasProduct larger_equations_model) A A A id id)
      Γ z).1)) = tm_pair (lower (fst z.1)) (lower (fst z.1))
  := eq_refl.

Example larger_equations_unit_base (Γ : Ctx B)
  : lower (comma_right larger_equations_unit_iso.1 Γ tt) = tm_unit
  := eq_refl.
(** A whole-object round trip on a genuine product variable. *)

Let variable_world : Ctx B := ctx_snoc ctx_empty (ty_prod ty_unit ty_unit).
Definition larger_equations_variable : comma_left_ob (O (ty_prod ty_unit ty_unit)) variable_world
  := (({|lower := tm_var var_zero|}, {|lower := (tt, tt)|}); (tt, tt)).
Definition larger_equations_left_roundtrip
  := comma_left (larger_equations_product_iso ty_unit ty_unit).1 variable_world
      (comma_left (larger_equations_product_map ty_unit ty_unit) variable_world larger_equations_variable).
Definition larger_equations_base_roundtrip
  := comma_right (larger_equations_product_iso ty_unit ty_unit).1 variable_world
      (comma_right (larger_equations_product_map ty_unit ty_unit) variable_world
        {|lower := tm_var var_zero|}).

Example larger_equations_matching_syntax
  : lower (fst larger_equations_left_roundtrip.1) = lower larger_equations_base_roundtrip
  := eq_refl.
Example larger_equations_eta_syntax
  : lower larger_equations_base_roundtrip =
      tm_pair (tm_fst (tm_var var_zero)) (tm_snd (tm_var var_zero))
  := eq_refl.
Example larger_equations_roundtrip_specified : larger_equations_left_roundtrip ≈S larger_equations_variable.
Proof. exact (fst (fst (larger_equations_product_iso ty_unit ty_unit).2) variable_world larger_equations_variable). Qed.
Fail Example larger_equations_roundtrip_native
  : lower larger_equations_base_roundtrip = tm_var var_zero
  := eq_refl.
(** The complete terminal mediator retains the chosen unit witness. *)

Example larger_equations_model_terminal (A : Ty B) (Γ : Ctx B)
    (z : comma_left_ob (O A) Γ)
  : (comma_left (@term larger_equations_model
    (CartCat_hasTerminal larger_equations_model) A) Γ z).2
    = tt
  := eq_refl.
(** Actual setoid rewriting through the selected syntax inverse. *)

Example larger_equations_inverse_rewrite (A U : Ty B) (Γ : Ctx B)
    (x y : comma_right_ob (O A) Γ) (v : comma_right_ob (O U) Γ) (h : x ≈S y)
  : comma_right (larger_equations_product_iso A U).1 Γ (x, v) ≈S
      comma_right (larger_equations_product_iso A U).1 Γ (y, v).
Proof.
  assert (H : (x, v) ≈S (y, v)) by (split; [exact h | reflexivity]).
  rewrite H. reflexivity.
Qed.
End larger_equations.

(** Merely importing the model enables no product choice. *)

Fail Definition automatic_realization_products
  : HasProduct (RealizationCat (B := unit))
  := ltac:(typeclasses eauto).
