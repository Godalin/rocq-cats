From Cats Require Import
  STLC.TermFunctionIso
  STLC.TermFunctionMap
  STLC.TermCartesianPresheaf
  STLC.TermPresheaf
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Functor.FiniteProducts
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.

(** * Explicit Inverse-Selection Consumers *)

Local Open Scope stlc_tm_scope.
Local Open Scope stlc_ren_scope.
Local Open Scope stlc_sub_scope.

(** ** renaming_below *)

Section renaming_below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (X Y S T : Ty B).
Let C := CtxCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance renaming_below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let loop (K L : Ty B) : P (ty_prod K L) ⇒ P (ty_prod K L) :=
  TermProductPairN K L ∘Nv TermProductSplitN K L.

Definition renaming_below_canonical (K : Ty B) : P K ≅N P K.
Proof.
  exists IdN. intros Γ. exists (@id SetCat@{b e _ l} (P K Γ)).
  split; intros t; reflexivity.
Defined.

(** The same identity forward map has a stored eta-expanded inverse. *)
Definition renaming_below_expanded (K L : Ty B) : P (ty_prod K L) ≅N P (ty_prod K L).
Proof.
  exists IdN. intros Γ. exists (loop K L Γ).
  split; intros t; exact (term_product_split_pair K L Γ t).
Defined.

Let A := ty_prod X Y.
Let U := ty_prod S T.
Let d := renaming_below_expanded X Y.
Let g := renaming_below_expanded S T.
Let d0 := renaming_below_canonical A.
Let g0 := renaming_below_canonical U.
Let image : P (ty_arr A U) ≅N P (ty_arr A U) := TermFunctionNatIso A A U U d g.
Let image0 : P (ty_arr A U) ≅N P (ty_arr A U) := TermFunctionNatIso A A U U d0 g0.
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)).
Example renaming_below_expanded_inverse_native (a : Tm Γ A)
  : InvN d.1 d.2 Γ a = tm_pair (tm_fst a) (tm_snd a) := eq_refl.
Example renaming_below_canonical_inverse_native (a : Tm Γ A)
  : InvN d0.1 d0.2 Γ a = a := eq_refl.
Example renaming_below_same_forward_native : image.1 Γ f = image0.1 Γ f := eq_refl.
Example renaming_below_saved_expanded_native
  : InvN image.1 image.2 Γ f = TermFunctionMapN A A U U (loop X Y) (loop S T) Γ f := eq_refl.
Example renaming_below_saved_canonical_native
  : InvN image0.1 image0.2 Γ f = TermFunctionMapN A A U U IdN IdN Γ f := eq_refl.
Example renaming_below_choice_specified
  : TermFunctionInverseN A A U U d g ≈N TermFunctionInverseN A A U U d0 g0.
Proof. apply term_function_map_proper; intros Ξ t; apply tm_eq_product_η. Qed.
Example renaming_below_both_inverse_paths
  : (TermFunctionInverseN A A U U d g ∘Nv image.1) ≈N IdN.
Proof. exact (term_function_inverse_l A A U U d g). Qed.
Example renaming_below_other_inverse_path
  : (image.1 ∘Nv TermFunctionInverseN A A U U d g) ≈N IdN.
Proof. exact (term_function_inverse_r A A U U d g). Qed.
Example renaming_below_inverse_composition
  : (TermFunctionInverseN A A U U d g ∘Nv TermFunctionInverseN A A U U d0 g0) ≈N
      TermFunctionMapN A A U U
        (InvN d0.1 d0.2 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv InvN g0.1 g0.2).
Proof. exact (term_function_inverse_comp A A A U U U d d0 g g0). Qed.
Example renaming_below_original_forward_identity : image.1 ≈N IdN.
Proof. exact (term_function_map_id A U). Qed.
Example renaming_below_inverse_actual_rewrite (H : image.1 ≈N IdN)
  : (TermFunctionInverseN A A U U d g ∘Nv image.1) ≈N
      (TermFunctionInverseN A A U U d g ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_below_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((InvN image.1 image.2 Γ f)⟨ρ⟩)
      (InvN image.1 image.2 Δ (f⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (InvN image.1 image.2) (fmap inclusion ρ) f) as H.
  change (TmEq@{b e _} (InvN image.1 image.2 Δ (f[RenSub ρ]))
    ((InvN image.1 image.2 Γ f)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_below_no_native_inverse_erasure
  : InvN image.1 image.2 Γ f = InvN image0.1 image0.2 Γ f := eq_refl.
Fail Definition renaming_below_no_native_inverse_composition
  : (TermFunctionInverseN A A U U d g ∘Nv TermFunctionInverseN A A U U d0 g0) Γ f =
      TermFunctionMapN A A U U
        (InvN d0.1 d0.2 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv InvN g0.1 g0.2) Γ f := eq_refl.

(** A nonidentity isomorphism between different product type presentations. *)
Let swap (K L : Ty B) : P (ty_prod K L) ⇒ P (ty_prod L K) :=
  TermProductPairN L K ∘Nv
    (PointwisePairN (C^op) SetCat@{b e _ l}
      (PointwiseSndN (C^op) SetCat@{b e _ l} (P K) (P L))
      (PointwiseFstN (C^op) SetCat@{b e _ l} (P K) (P L)) ∘Nv TermProductSplitN K L).
Definition renaming_below_swap_iso (K L : Ty B) : P (ty_prod K L) ≅N P (ty_prod L K).
Proof.
  exists (swap K L). intros Ξ. exists (swap L K Ξ).
  split; intros t; transitivity (tm_pair (tm_fst t) (tm_snd t));
    [apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η |
      apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η].
Defined.
Let swapped_image : P (ty_arr A U) ≅N P (ty_arr (ty_prod Y X) (ty_prod T S)) :=
  TermFunctionNatIso A (ty_prod Y X) U (ty_prod T S) (renaming_below_swap_iso Y X) (renaming_below_swap_iso S T).
Example renaming_below_swapped_forward_native
  : swapped_image.1 Γ f = TermFunctionMapN A (ty_prod Y X) U (ty_prod T S)
      (swap Y X) (swap S T) Γ f := eq_refl.
Example renaming_below_swapped_inverse_native (q : Tm Γ (ty_arr (ty_prod Y X) (ty_prod T S)))
  : InvN swapped_image.1 swapped_image.2 Γ q =
      TermFunctionMapN (ty_prod Y X) A (ty_prod T S) U (swap X Y) (swap T S) Γ q := eq_refl.
End renaming_below.

(** ** renaming_above *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (X Y S T : Ty B).
Let C := CtxCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance renaming_above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Let loop (K L : Ty B) : P (ty_prod K L) ⇒ P (ty_prod K L) :=
  TermProductPairN K L ∘Nv TermProductSplitN K L.

Definition renaming_above_canonical (K : Ty B) : P K ≅N P K.
Proof.
  exists IdN. intros Γ. exists (@id SetCat@{b e _ l} (P K Γ)).
  split; intros t; reflexivity.
Defined.

(** The same identity forward map has a stored eta-expanded inverse. *)
Definition renaming_above_expanded (K L : Ty B) : P (ty_prod K L) ≅N P (ty_prod K L).
Proof.
  exists IdN. intros Γ. exists (loop K L Γ).
  split; intros t; exact (term_product_split_pair K L Γ t).
Defined.

Let A := ty_prod X Y.
Let U := ty_prod S T.
Let d := renaming_above_expanded X Y.
Let g := renaming_above_expanded S T.
Let d0 := renaming_above_canonical A.
Let g0 := renaming_above_canonical U.
Let image : P (ty_arr A U) ≅N P (ty_arr A U) := TermFunctionNatIso A A U U d g.
Let image0 : P (ty_arr A U) ≅N P (ty_arr A U) := TermFunctionNatIso A A U U d0 g0.
Context (Γ Δ : Ctx B) (f : Tm Γ (ty_arr A U)).
Example renaming_above_expanded_inverse_native (a : Tm Γ A)
  : InvN d.1 d.2 Γ a = tm_pair (tm_fst a) (tm_snd a) := eq_refl.
Example renaming_above_canonical_inverse_native (a : Tm Γ A)
  : InvN d0.1 d0.2 Γ a = a := eq_refl.
Example renaming_above_same_forward_native : image.1 Γ f = image0.1 Γ f := eq_refl.
Example renaming_above_saved_expanded_native
  : InvN image.1 image.2 Γ f = TermFunctionMapN A A U U (loop X Y) (loop S T) Γ f := eq_refl.
Example renaming_above_saved_canonical_native
  : InvN image0.1 image0.2 Γ f = TermFunctionMapN A A U U IdN IdN Γ f := eq_refl.
Example renaming_above_choice_specified
  : TermFunctionInverseN A A U U d g ≈N TermFunctionInverseN A A U U d0 g0.
Proof. apply term_function_map_proper; intros Ξ t; apply tm_eq_product_η. Qed.
Example renaming_above_both_inverse_paths
  : (TermFunctionInverseN A A U U d g ∘Nv image.1) ≈N IdN.
Proof. exact (term_function_inverse_l A A U U d g). Qed.
Example renaming_above_other_inverse_path
  : (image.1 ∘Nv TermFunctionInverseN A A U U d g) ≈N IdN.
Proof. exact (term_function_inverse_r A A U U d g). Qed.
Example renaming_above_inverse_composition
  : (TermFunctionInverseN A A U U d g ∘Nv TermFunctionInverseN A A U U d0 g0) ≈N
      TermFunctionMapN A A U U
        (InvN d0.1 d0.2 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv InvN g0.1 g0.2).
Proof. exact (term_function_inverse_comp A A A U U U d d0 g g0). Qed.
Example renaming_above_original_forward_identity : image.1 ≈N IdN.
Proof. exact (term_function_map_id A U). Qed.
Example renaming_above_inverse_actual_rewrite (H : image.1 ≈N IdN)
  : (TermFunctionInverseN A A U U d g ∘Nv image.1) ≈N
      (TermFunctionInverseN A A U U d g ∘Nv IdN).
Proof. rewrite H. reflexivity. Qed.
Example renaming_above_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((InvN image.1 image.2 Γ f)⟨ρ⟩)
      (InvN image.1 image.2 Δ (f⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (InvN image.1 image.2) (fmap inclusion ρ) f) as H.
  change (TmEq@{b e _} (InvN image.1 image.2 Δ (f[RenSub ρ]))
    ((InvN image.1 image.2 Γ f)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_above_no_native_inverse_erasure
  : InvN image.1 image.2 Γ f = InvN image0.1 image0.2 Γ f := eq_refl.
Fail Definition renaming_above_no_native_inverse_composition
  : (TermFunctionInverseN A A U U d g ∘Nv TermFunctionInverseN A A U U d0 g0) Γ f =
      TermFunctionMapN A A U U
        (InvN d0.1 d0.2 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv InvN g0.1 g0.2) Γ f := eq_refl.

(** A nonidentity isomorphism between different product type presentations. *)
Let swap (K L : Ty B) : P (ty_prod K L) ⇒ P (ty_prod L K) :=
  TermProductPairN L K ∘Nv
    (PointwisePairN (C^op) SetCat@{b e _ l}
      (PointwiseSndN (C^op) SetCat@{b e _ l} (P K) (P L))
      (PointwiseFstN (C^op) SetCat@{b e _ l} (P K) (P L)) ∘Nv TermProductSplitN K L).
Definition renaming_above_swap_iso (K L : Ty B) : P (ty_prod K L) ≅N P (ty_prod L K).
Proof.
  exists (swap K L). intros Ξ. exists (swap L K Ξ).
  split; intros t; transitivity (tm_pair (tm_fst t) (tm_snd t));
    [apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η |
      apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η].
Defined.
Let swapped_image : P (ty_arr A U) ≅N P (ty_arr (ty_prod Y X) (ty_prod T S)) :=
  TermFunctionNatIso A (ty_prod Y X) U (ty_prod T S) (renaming_above_swap_iso Y X) (renaming_above_swap_iso S T).
Example renaming_above_swapped_forward_native
  : swapped_image.1 Γ f = TermFunctionMapN A (ty_prod Y X) U (ty_prod T S)
      (swap Y X) (swap S T) Γ f := eq_refl.
Example renaming_above_swapped_inverse_native (q : Tm Γ (ty_arr (ty_prod Y X) (ty_prod T S)))
  : InvN swapped_image.1 swapped_image.2 Γ q =
      TermFunctionMapN (ty_prod Y X) A (ty_prod T S) U (swap X Y) (swap T S) Γ q := eq_refl.
End renaming_above.
