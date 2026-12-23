From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Pullback
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Gluing.CCC
  Cat.Functor.Pullback.
From Cats.Set.Category Require Import
  Core
  Lift
  Pullback
  Product.
From Cats Require Import
  Cat.Presheaf.Exponential
  STLC.CCC
  STLC.TypeInterpretation
  STLC.CategoricalGluing
  STLC.GluingInterpretation.

(** * A Genuine Existing Relation as a Lifted Base Input

    Use the existing realization projection, without a normalization
    theorem or a new closure claim for that particular relation family. *)

Section RealizationInput.
Let W := RenamingCat unit.
Let P := Psh_CCC W.
Local Instance relation_pullbacks : HasPullback P
  := @FctCat_HasPullback _ _ SetCat_HasPullback.
Let products (X Y
  : P)
  := @product_universal P (CartCat_hasProduct P) X Y.
Let pullbacks := GluingExpPullback (@IdF P) products.
Let G := Gluing_CCC (@IdF P) products pullbacks.

Definition RealizationBase : unit → Ob G
  := λ _, NormalizationRelationOb (ty_base tt).

Definition realization_projected_interpretation
  := ProjectedGluingInterpretF P (@IdF P) products pullbacks RealizationBase.

Definition realization_projection_universal
  := gluing_interpretation_base_universal P (@IdF P) products pullbacks RealizationBase.

Definition realization_projection_iso
  := gluing_interpretation_base_iso P (@IdF P) products pullbacks RealizationBase.

Definition RealizationInterpretationN
  := GluingInterpretationN P (@IdF P) products pullbacks RealizationBase.

Example realization_base_relation
  : RealizationInterpretationN (ty_base tt) ≈
      comma_arrow (RealizationBase tt).
Proof. apply gluing_interpretation_base. Qed.

(** The complete projection has the original base action by conversion. *)

Example realization_projection_functor
  : @CCCFctToFct _ _ (GluingRightCCCF P (@IdF P) products pullbacks)
      = GluingRightF (@IdF P)
  := eq_refl.

(** The selected exponential inverse is literally identity, even with
    the realization object as the argument and result. *)

Example realization_projection_inverse
  : (fct_exp (PreservesExp := CCCFct_preservesExp
      (GluingRightCCCF P (@IdF P) products pullbacks))
      (RealizationBase tt) (RealizationBase tt)).1 = id
  := eq_refl.

(** Use an actual related variable from the old fundamental lemma. *)

Local Open Scope stlc_ctx_scope.

Definition realization_variable_point
  : comma_left_ob (RealizationBase tt) (ctx_snoc ctx_empty (ty_base tt))
  := comma_left (CategoricalEvaluationM (ty_base tt))
      (ctx_snoc ctx_empty (ty_base tt)) {|lower := tm_var var_zero|}.

Example realization_structure_computes
  : lower (RealizationInterpretationN (ty_base tt)
      (ctx_snoc ctx_empty (ty_base tt)) realization_variable_point) = tm_var var_zero
  := eq_refl.

(** Duplicate a related variable through the actual lifted syntactic
    product arrow. Its first component retains the old syntax projection. *)

Definition RealizationDuplicateM
  := fmap (@TypeInterpretF unit G RealizationBase)
      (@pair (TyCat unit) (TyCat_HasProduct unit)
        (ty_base tt) (ty_base tt) (ty_base tt) id id).

Example realization_duplicate_first
  : lower (GluingSyntaxN (ty_base tt) (ctx_snoc ctx_empty (ty_base tt))
      (fst (comma_left RealizationDuplicateM (ctx_snoc ctx_empty (ty_base tt))
        realization_variable_point))) = tm_var var_zero
  := eq_refl.

Definition realization_arrow_compatibility {A U : Ty unit}
    (f : @Hom (TyCat unit) A U)
  := nat_naturality RealizationInterpretationN f.

End RealizationInput.
