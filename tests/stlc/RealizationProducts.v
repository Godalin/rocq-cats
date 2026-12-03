From Cats Require Import
  STLC.RealizationProducts
  Cat.Core
  Cat.Natural
  Cat.Diagram.Core
  Cat.Product.Core
  Cat.Terminal
  Cat.Functor.FiniteProducts
  Instance.Set.Core
  Instance.Set.Lift
  Instance.Set.Product
  Instance.Set.Terminal.

(** * Selected Witnesses in the Specified Relation Family *)

(** ** higher_semantics

    Preserve independent original semantic, equation and ambient bounds. *)

Section higher_semantics.
Universes b r s l e u p.
Constraint b < r, r < e, e < s, s < p, p < u, u < l.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
Let target {X Y : Ob P} (_ : @Hom P X Y) : Ob P := Y.
Let evaluation (A : Ty B) : @Hom P _ _
  := OpenEvaluationGlueN@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _} A.
Let R (A : Ty B) : Ob P := target (evaluation A).
Let split_relation (A U : Ty B)
  : R (ty_prod A U) ⇒ PointwiseProductF (R A) (R U)
  := RealizationProductN A U.
Let pair_relation (A U : Ty B)
  : PointwiseProductF (R A) (R U) ⇒ R (ty_prod A U)
  := RealizationProductInvN A U.

Definition higher_semantics_product_iso (A U : Ty B)
  : R (ty_prod A U) ≅N PointwiseProductF (R A) (R U)
  := realization_product_iso A U.

Definition higher_semantics_product_universal (A U : Ty B)
  : @is_product P (R A) (R U) (R (ty_prod A U))
      (PointwiseFstN (W^op) SetCat (R A) (R U) ∘Nv split_relation A U)
      (PointwiseSndN (W^op) SetCat (R A) (R U) ∘Nv split_relation A U)
  := realization_product_universal A U.

Definition higher_semantics_unit_iso : R ty_unit ≅N ConstF (W^op) UnitS
  := realization_unit_iso.
Definition higher_semantics_unit_terminal : @is_terminal P (R ty_unit)
  := realization_unit_terminal.

(** Abstract relation proofs are projected directly, never inspected. *)

Example higher_semantics_selected_first (A U : Ty B) (Γ : Ctx B) (z : R (ty_prod A U) Γ)
  : (fst (split_relation A U Γ z)).2 = fst z.2
  := eq_refl.
Example higher_semantics_selected_second (A U : Ty B) (Γ : Ctx B) (z : R (ty_prod A U) Γ)
  : (snd (split_relation A U Γ z)).2 = snd z.2
  := eq_refl.

(** The transported universal mediator pairs the actual syntax values. *)

Example higher_semantics_mediator_computes (A : Ty B) (Γ : Ctx B) (z : R A Γ)
  : lower (fst (((higher_semantics_product_universal A A (R A) IdN IdN).1 Γ z).1)) =
      tm_pair (lower (fst z.1)) (lower (fst z.1))
  := eq_refl.

Definition higher_semantics_old_evaluation (A U : Ty B) (Γ : Ctx B)
    (t : Tm Γ (ty_prod A U))
  : split_relation A U Γ (evaluation (ty_prod A U) Γ {|lower := t|}) ≈S
      (evaluation A Γ {|lower := tm_fst t|}, evaluation U Γ {|lower := tm_snd t|})
  := realization_product_evaluation A U Γ t.
End higher_semantics.

(** ** higher_equations

    Preserve independent original semantic, equation and ambient bounds. *)

Section higher_equations.
Universes b r s l e u p.
Constraint b < r, r < l, l < s, s < e, e < u, u < p.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
Let target {X Y : Ob P} (_ : @Hom P X Y) : Ob P := Y.
Let evaluation (A : Ty B) : @Hom P _ _
  := OpenEvaluationGlueN@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _} A.
Let R (A : Ty B) : Ob P := target (evaluation A).
Let split_relation (A U : Ty B)
  : R (ty_prod A U) ⇒ PointwiseProductF (R A) (R U)
  := RealizationProductN A U.
Let pair_relation (A U : Ty B)
  : PointwiseProductF (R A) (R U) ⇒ R (ty_prod A U)
  := RealizationProductInvN A U.

Definition higher_equations_product_iso (A U : Ty B)
  : R (ty_prod A U) ≅N PointwiseProductF (R A) (R U)
  := realization_product_iso A U.

Definition higher_equations_product_universal (A U : Ty B)
  : @is_product P (R A) (R U) (R (ty_prod A U))
      (PointwiseFstN (W^op) SetCat (R A) (R U) ∘Nv split_relation A U)
      (PointwiseSndN (W^op) SetCat (R A) (R U) ∘Nv split_relation A U)
  := realization_product_universal A U.

Definition higher_equations_unit_iso : R ty_unit ≅N ConstF (W^op) UnitS
  := realization_unit_iso.
Definition higher_equations_unit_terminal : @is_terminal P (R ty_unit)
  := realization_unit_terminal.

(** Abstract relation proofs are projected directly, never inspected. *)

Example higher_equations_selected_first (A U : Ty B) (Γ : Ctx B) (z : R (ty_prod A U) Γ)
  : (fst (split_relation A U Γ z)).2 = fst z.2
  := eq_refl.
Example higher_equations_selected_second (A U : Ty B) (Γ : Ctx B) (z : R (ty_prod A U) Γ)
  : (snd (split_relation A U Γ z)).2 = snd z.2
  := eq_refl.

(** The transported universal mediator pairs the actual syntax values. *)

Example higher_equations_mediator_computes (A : Ty B) (Γ : Ctx B) (z : R A Γ)
  : lower (fst (((higher_equations_product_universal A A (R A) IdN IdN).1 Γ z).1)) =
      tm_pair (lower (fst z.1)) (lower (fst z.1))
  := eq_refl.

Definition higher_equations_old_evaluation (A U : Ty B) (Γ : Ctx B)
    (t : Tm Γ (ty_prod A U))
  : split_relation A U Γ (evaluation (ty_prod A U) Γ {|lower := t|}) ≈S
      (evaluation A Γ {|lower := tm_fst t|}, evaluation U Γ {|lower := tm_snd t|})
  := realization_product_evaluation A U Γ t.
End higher_equations.

(** ** A Genuine Non-Native Product Round Trip

    The stored syntax is a product variable. Splitting and reassembling
    gives its eta expansion, specified-equal but natively different. *)

Section ProductVariable.
Let comparison := realization_product_iso (B := unit) ty_unit ty_unit.
Let Γ : Ctx unit := ctx_snoc ctx_empty (ty_prod ty_unit ty_unit).
Let domain {X Y : SetC} (_ : X →r Y) : SetC := X.

Definition RealizedProductVariable : domain (comparison.1 Γ)
  := (({|lower := tm_var var_zero|}, {|lower := (tt, tt)|}); (tt, tt)).

Definition RealizedProductRoundtrip
  := (comparison.2 Γ).1 (comparison.1 Γ RealizedProductVariable).

Example realization_roundtrip_eta_syntax
  : lower (fst RealizedProductRoundtrip.1) =
      tm_pair (tm_fst (tm_var var_zero)) (tm_snd (tm_var var_zero))
  := eq_refl.

Example realization_roundtrip_specified
  : RealizedProductRoundtrip ≈S RealizedProductVariable.
Proof. exact (fst (comparison.2 Γ).2 RealizedProductVariable). Qed.

Fail Example realization_roundtrip_native_identity
  : lower (fst RealizedProductRoundtrip.1) = tm_var var_zero
  := eq_refl.

Example realization_unit_inverse_witness (Δ : Ctx unit)
  : ((realization_unit_iso (B := unit)).2 Δ).1 tt =
      (({|lower := tm_unit|}, {|lower := tt|}); tt)
  := eq_refl.
End ProductVariable.
