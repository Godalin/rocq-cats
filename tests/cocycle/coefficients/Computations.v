From Cats Require Import
  Instance.Bool.CocycleCoefficients.

Local Open Scope ordinal_scope.

Minks.Struct CocycleChoices (J : Cat) (M : Monoid)
  with firstCocycle : TwoCocycle [J, M],
       secondCocycle : TwoCocycle [J, M].

Definition StoredCocycles
  := MakeCocycleChoices [Ord 2] BoolS_Monoid
      (lower bool_cocycle_triangle) (lower bool_cocycle_unit_triangle).

Example two_stored_label_maps_compute
  : (ordinal_cocycle_triangle_value
        (CocycleChoices_firstCocycle _ _ StoredCocycles),
      ordinal_cocycle_triangle_value
        (CocycleChoices_secondCocycle _ _ StoredCocycles)) = (true, false).
Proof. reflexivity. Qed.

Example actual_collapse_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      (BoolCocycleCollapseN 2 bool_cocycle_triangle) = false.
Proof. reflexivity. Qed.

Example successive_collapse_computes
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((CocycleCoefficientN (BoolCollapseF ∘F BoolCollapseF)) 2
        bool_cocycle_triangle) = false.
Proof. reflexivity. Qed.

Example identity_retains_nonzero_triangle
  : two_cocycle_triangle_value_resp (M := BoolS_Monoid)
      ((CocycleCoefficientN (IdF : Fct B(BoolS_Monoid) B(BoolS_Monoid)))
        2 bool_cocycle_triangle) = true.
Proof. reflexivity. Qed.

Definition not_even_generated_homotopic
  : ¬ ((IdN : CocycleHomotopyMapS BoolCocycleModel) ≈S BoolCocycleCollapseN)
  := bool_cocycle_identity_not_collapse.

Example coefficient_maps_detect_arrow_action
  : ¬ ((CocycleCoefficientN (IdF : Fct B(BoolS_Monoid) B(BoolS_Monoid)) :
      BoolCocycleModel ⇒ BoolCocycleModel) ≈N CocycleCoefficientN BoolCollapseF).
Proof.
  intro E.
  pose proof (fst (cocycle_coefficient_eq_iff _ _) E true) as H.
  discriminate H.
Qed.

(** A computation fixture with Type-valued equality witnesses. It is not
    a claim about a new mathematical model. *)

Definition TokenS : SetC
  := {|carrier := unit
     ; carrier_equiv _ _ := bool
     ; carrier_setoid :=
         {|Equivalence_Reflexive _ := false
         ; Equivalence_Symmetric _ _ w := w
         ; Equivalence_Transitive _ _ _ w _ := w
         |}
     |}.

Definition TokenCat : Cat
  := MakeCat unit
    {|CatHomSet _ _ := TokenS
    ; cat_id _ := tt
    ; cat_comp _ _ _ _ _ := tt
    ; cat_comp_proper _ _ _ _ _ _ _ _ _ := false
    ; cat_comp_id_r _ _ _ := false
    ; cat_comp_id_l _ _ _ := false
    ; cat_comp_assoc _ _ _ _ _ _ _ := false
    |}.

Definition TokenM := EndMonoid TokenCat tt.

Program Definition TokenCocycle (b : bool) : TwoCocycle TokenCat TokenM
  := {|two_cocycle_triangle _ _ _ _ _ := tt
     ; two_cocycle_triangle_proper _ _ _ _ _ _ _ _ _ := b
     ; two_cocycle_unit_l _ _ _ := b
     ; two_cocycle_unit_r _ _ _ := b
     ; two_cocycle_tetrahedron _ _ _ _ _ _ _ := b
     |}.

Definition StoredWitnesses
  := MakeCocycleChoices TokenCat TokenM (TokenCocycle false) (TokenCocycle true).

Example selected_Type_law_tokens_compute
  : (@two_cocycle_unit_l TokenCat TokenM
        (CocycleChoices_firstCocycle _ _ StoredWitnesses) tt tt tt,
      @two_cocycle_unit_l TokenCat TokenM
        (CocycleChoices_secondCocycle _ _ StoredWitnesses) tt tt tt)
      = (false, true).
Proof. reflexivity. Qed.

Fail Definition no_automatic_cocycle : TwoCocycle TokenCat TokenM
  := ltac:(typeclasses eauto).
