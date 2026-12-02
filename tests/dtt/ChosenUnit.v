From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Instance.Set.Core
  Instance.Set.CwF
  Instance.Set.UnitTypes
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat
  DTT.CwF
  DTT.Context.Conversion
  DTT.Context.Pullback
  DTT.Unit.

(* The mixin keeps code/term sizes independent of both native Hom orders. *)
Section ChosenUnitLevels.
Universes o h p l a b c d.
Constraint Set < h.
Constraint h < p.
Constraint p < l.
Constraint l < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < o.
Context (C : Cat@{o h p l l}) (D : Cat@{o p h l l}).
Context (T : Fct (C^op) FamCat@{_ _ _ _ _ a c _ b d _ _ _ _ _ _})
  (U : Fct (D^op) FamCat@{_ _ _ _ _ c a _ d b _ _ _ _ _ _}).

Fail Definition no_automatic_units : HasUnitType T := ltac:(typeclasses eauto).

Context (HU : HasUnitType T) (KU : HasUnitType U).
Local Existing Instance HU.
Local Existing Instance KU.

Definition chosen_high_equality_intro (Γ : C)
  : Tm T Γ (UnitTy T Γ)
  := unit_intro T Γ.

Definition chosen_high_equality_candidate (Γ : C)
  : is_unit_type T (UnitTy T Γ)
  := chosen_unit_type T Γ.

Definition chosen_high_equality_sub {Γ Δ : C} (σ : Hom Δ Γ)
  : unit_ty_sub T σ ▸[T] (unit_intro T Γ)[σ]Tm[T] ≈S unit_intro T Δ
  := unit_intro_sub T σ.

Definition chosen_low_equality_intro (Γ : D)
  : Tm U Γ (UnitTy U Γ)
  := unit_intro U Γ.

Definition chosen_low_equality_candidate (Γ : D)
  : is_unit_type U (UnitTy U Γ)
  := chosen_unit_type U Γ.

Definition chosen_low_equality_sub {Γ Δ : D} (σ : Hom Δ Γ)
  : unit_ty_sub U σ ▸[U] (unit_intro U Γ)[σ]Tm[U] ≈S unit_intro U Δ
  := unit_intro_sub U σ.

Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.

Definition chosen_high_equality_section (Γ : C)
  : Hom Γ (Γ ▹[T] UnitTy T Γ)
  := unit_context_section T Γ.

Definition chosen_high_equality_iso (Γ : C)
  : is_iso (context_proj T (UnitTy T Γ))
  := unit_context_iso T Γ.

Definition chosen_high_equality_section_sub {Γ Δ : C} (σ : Hom Δ Γ)
  : σ^+[T, UnitTy T Γ] ∘ (symmetry (unit_ty_sub T σ))^Ext[T]
      ∘ unit_context_section T Δ ≈ unit_context_section T Γ ∘ σ
  := unit_context_section_sub T σ.

Definition chosen_low_equality_section (Γ : D)
  : Hom Γ (Γ ▹[U] UnitTy U Γ)
  := unit_context_section U Γ.

Definition chosen_low_equality_iso (Γ : D)
  : is_iso (context_proj U (UnitTy U Γ))
  := unit_context_iso U Γ.

Definition chosen_low_equality_section_sub {Γ Δ : D} (σ : Hom Δ Γ)
  : σ^+[U, UnitTy U Γ] ∘ (symmetry (unit_ty_sub U σ))^Ext[U]
      ∘ unit_context_section U Δ ≈ unit_context_section U Γ ∘ σ
  := unit_context_section_sub U σ.

End ChosenUnitLevels.

(* Concrete unit models also retain independent ambient equality sizes. *)
Section CodeUnitLevels.
Universes a b c d u r l.
Constraint Set < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < u.
Constraint u < r.
Constraint r < l.
Context (Code : SetC@{a c}) (El : FamS@{a c l b d} Code)
  (code : Code) (v : El code) (Hv : is_unique_element v).

Definition code_units_high_equality
  : HasUnitType (CodeTyTmF El
      : Fct ((SetCat@{u r _ _ _ _ _})^op) FamCat)
  := CodeUnitTypes El code v Hv.

Definition code_units_low_equality
  : HasUnitType (CodeTyTmF El
      : Fct ((SetCat@{r u _ _ _ _ _})^op) FamCat)
  := CodeUnitTypes El code v Hv.

Context (OtherCode : SetC@{c a}) (OtherEl : FamS@{c a l d b} OtherCode)
  (other_code : OtherCode) (other_v : OtherEl other_code)
  (other_unique : is_unique_element other_v).

Definition opposite_code_units_high_equality
  : HasUnitType (CodeTyTmF OtherEl
      : Fct ((SetCat@{u r _ _ _ _ _})^op) FamCat)
  := CodeUnitTypes OtherEl other_code other_v other_unique.

Definition opposite_code_units_low_equality
  : HasUnitType (CodeTyTmF OtherEl
      : Fct ((SetCat@{r u _ _ _ _ _})^op) FamCat)
  := CodeUnitTypes OtherEl other_code other_v other_unique.

End CodeUnitLevels.
