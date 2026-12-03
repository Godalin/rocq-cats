From Cats Require Import
  STLC.TermIsoReflection
  STLC.TermEmbedding
  STLC.TermCartesianPresheaf
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  STLC.RenamingCategory
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Product.Core
  Instance.Set.Core
  Instance.Set.Product.

(** * Actual Syntax Isomorphism Reflection Consumers *)

Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** renaming_below *)

Section renaming_below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (A U X Y : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance renaming_below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α : P A ≅N P U) (q : A ≅[T] U) (Γ Δ : Ctx B) (a : Tm Γ A) (u : Tm Γ U).
Let lifted := TermSyntaxIsoOfNat A U α.
Let imaged : P A ≅N P U := TermSyntaxIsoImage A U q.
Let round_nat : P A ≅N P U := TermSyntaxIsoImage A U lifted.
Let round_src := TermSyntaxIsoOfNat A U imaged.
Example renaming_below_lift_forward_native
  : lifted.1 U 𝟘 = α.1 (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_below_lift_inverse_native
  : lifted.2.1 A 𝟘 = InvN α.1 α.2 (∅ ▻ U) (# 𝟘) := eq_refl.
Example renaming_below_image_forward_native
  : imaged.1 Γ a = (q.1 U 𝟘)[sub_empty ▻Sub a] := eq_refl.
Example renaming_below_image_inverse_native
  : InvN imaged.1 imaged.2 Γ u = (q.2.1 A 𝟘)[sub_empty ▻Sub u] := eq_refl.
Example renaming_below_nat_round_inverse_native
  : InvN round_nat.1 round_nat.2 Γ u =
      (InvN α.1 α.2 (∅ ▻ U) (# 𝟘))[sub_empty ▻Sub u] := eq_refl.
Example renaming_below_src_round_inverse_native
  : round_src.2.1 A 𝟘 = (q.2.1 A 𝟘)[sub_empty ▻Sub (# 𝟘)] := eq_refl.
Example renaming_below_target_forward : round_nat.1 ≈N α.1.
Proof. exact (term_iso_image_forward A U α). Qed.
Example renaming_below_target_inverse : InvN round_nat.1 round_nat.2 ≈N InvN α.1 α.2.
Proof. exact (term_iso_image_inverse A U α). Qed.
Definition renaming_below_source_forward :=
  @term_iso_reflect_forward@{b e l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} B A U q.
Definition renaming_below_source_inverse :=
  @term_iso_reflect_inverse@{b e l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} B A U q.
Example renaming_below_forward_actual_rewrite
  : (round_nat.1 ∘Nv IdN) ≈N (α.1 ∘Nv IdN).
Proof. unfold round_nat, lifted. rewrite (term_iso_image_forward A U α). reflexivity. Qed.
Example renaming_below_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((InvN round_nat.1 round_nat.2 Γ u)⟨ρ⟩)
      (InvN round_nat.1 round_nat.2 Δ (u⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (InvN round_nat.1 round_nat.2) (fmap inclusion ρ) u) as H.
  change (TmEq@{b e _} (InvN round_nat.1 round_nat.2 Δ (u[RenSub ρ]))
    ((InvN round_nat.1 round_nat.2 Γ u)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_below_no_native_target_inverse
  : InvN round_nat.1 round_nat.2 Γ u = InvN α.1 α.2 Γ u := eq_refl.
Fail Definition renaming_below_no_native_source_inverse : round_src.2.1 A 𝟘 = q.2.1 A 𝟘 := eq_refl.

(** A supplied actual syntax product swap, with its given inverse. *)
Let swap (K L : Ty B) : @Hom T (ty_prod K L) (ty_prod L K) :=
  sub_empty ▻Sub tm_pair (tm_snd (# 𝟘)) (tm_fst (# 𝟘)).
Definition renaming_below_source_swap (K L : Ty B) : ty_prod K L ≅[T] ty_prod L K.
Proof.
  exists (swap K L), (swap L K).
  split; intros V [x | x]; [destruct x | destruct x | destruct x | destruct x]; cbn;
    match goal with |- TmEq _ ?t => transitivity (tm_pair (tm_fst t) (tm_snd t)) end;
    [apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η |
      apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η].
Defined.
Let swapped := TermSyntaxIsoOfNat (ty_prod X Y) (ty_prod Y X)
  (TermSyntaxIsoImage (ty_prod X Y) (ty_prod Y X) (renaming_below_source_swap X Y)).
Example renaming_below_swap_roundtrip_native
  : swapped.1 (ty_prod Y X) 𝟘 = tm_pair (tm_snd (# 𝟘)) (tm_fst (# 𝟘)) := eq_refl.

(** Identity forward with the original product eta loop as chosen inverse. *)
Let loop : P (ty_prod X Y) ⇒ P (ty_prod X Y) :=
  TermProductPairN X Y ∘Nv TermProductSplitN X Y.
Definition renaming_below_expanded : P (ty_prod X Y) ≅N P (ty_prod X Y).
Proof. exists IdN. intros Ξ. exists (loop Ξ).
  split; intros t; exact (term_product_split_pair X Y Ξ t).
Defined.
Let chosen := TermSyntaxIsoOfNat (ty_prod X Y) (ty_prod X Y) renaming_below_expanded.
Let chosen_image := TermSyntaxIsoImage (ty_prod X Y) (ty_prod X Y) chosen.
Example renaming_below_chosen_source_inverse_native
  : chosen.2.1 (ty_prod X Y) 𝟘 = tm_pair (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Example renaming_below_chosen_target_inverse_native (p : Tm Γ (ty_prod X Y))
  : InvN chosen_image.1 chosen_image.2 Γ p = tm_pair (tm_fst p) (tm_snd p) := eq_refl.
End renaming_below.

(** ** renaming_above *)

Section renaming_above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (A U X Y : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let R := RenamingCat B : Cat@{b b r l l}.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Let F : Fct T N := TermSyntaxF.
Local Instance renaming_above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α : P A ≅N P U) (q : A ≅[T] U) (Γ Δ : Ctx B) (a : Tm Γ A) (u : Tm Γ U).
Let lifted := TermSyntaxIsoOfNat A U α.
Let imaged : P A ≅N P U := TermSyntaxIsoImage A U q.
Let round_nat : P A ≅N P U := TermSyntaxIsoImage A U lifted.
Let round_src := TermSyntaxIsoOfNat A U imaged.
Example renaming_above_lift_forward_native
  : lifted.1 U 𝟘 = α.1 (∅ ▻ A) (# 𝟘) := eq_refl.
Example renaming_above_lift_inverse_native
  : lifted.2.1 A 𝟘 = InvN α.1 α.2 (∅ ▻ U) (# 𝟘) := eq_refl.
Example renaming_above_image_forward_native
  : imaged.1 Γ a = (q.1 U 𝟘)[sub_empty ▻Sub a] := eq_refl.
Example renaming_above_image_inverse_native
  : InvN imaged.1 imaged.2 Γ u = (q.2.1 A 𝟘)[sub_empty ▻Sub u] := eq_refl.
Example renaming_above_nat_round_inverse_native
  : InvN round_nat.1 round_nat.2 Γ u =
      (InvN α.1 α.2 (∅ ▻ U) (# 𝟘))[sub_empty ▻Sub u] := eq_refl.
Example renaming_above_src_round_inverse_native
  : round_src.2.1 A 𝟘 = (q.2.1 A 𝟘)[sub_empty ▻Sub (# 𝟘)] := eq_refl.
Example renaming_above_target_forward : round_nat.1 ≈N α.1.
Proof. exact (term_iso_image_forward A U α). Qed.
Example renaming_above_target_inverse : InvN round_nat.1 round_nat.2 ≈N InvN α.1 α.2.
Proof. exact (term_iso_image_inverse A U α). Qed.
Definition renaming_above_source_forward :=
  @term_iso_reflect_forward@{b e l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} B A U q.
Definition renaming_above_source_inverse :=
  @term_iso_reflect_inverse@{b e l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} B A U q.
Example renaming_above_forward_actual_rewrite
  : (round_nat.1 ∘Nv IdN) ≈N (α.1 ∘Nv IdN).
Proof. unfold round_nat, lifted. rewrite (term_iso_image_forward A U α). reflexivity. Qed.
Example renaming_above_rename (ρ : Ren Δ Γ)
  : TmEq@{b e _} ((InvN round_nat.1 round_nat.2 Γ u)⟨ρ⟩)
      (InvN round_nat.1 round_nat.2 Δ (u⟨ρ⟩)).
Proof.
  let inclusion := constr:(RenamingToContextF B : Fct R C) in
  pose proof (nat_naturality (InvN round_nat.1 round_nat.2) (fmap inclusion ρ) u) as H.
  change (TmEq@{b e _} (InvN round_nat.1 round_nat.2 Δ (u[RenSub ρ]))
    ((InvN round_nat.1 round_nat.2 Γ u)[RenSub ρ])) in H.
  rewrite !subst_ren in H. symmetry. exact H.
Qed.
Fail Definition renaming_above_no_native_target_inverse
  : InvN round_nat.1 round_nat.2 Γ u = InvN α.1 α.2 Γ u := eq_refl.
Fail Definition renaming_above_no_native_source_inverse : round_src.2.1 A 𝟘 = q.2.1 A 𝟘 := eq_refl.

(** A supplied actual syntax product swap, with its given inverse. *)
Let swap (K L : Ty B) : @Hom T (ty_prod K L) (ty_prod L K) :=
  sub_empty ▻Sub tm_pair (tm_snd (# 𝟘)) (tm_fst (# 𝟘)).
Definition renaming_above_source_swap (K L : Ty B) : ty_prod K L ≅[T] ty_prod L K.
Proof.
  exists (swap K L), (swap L K).
  split; intros V [x | x]; [destruct x | destruct x | destruct x | destruct x]; cbn;
    match goal with |- TmEq _ ?t => transitivity (tm_pair (tm_fst t) (tm_snd t)) end;
    [apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η |
      apply tm_eq_pair; [apply tm_eq_product_β2 | apply tm_eq_product_β1] |
      apply tm_eq_product_η].
Defined.
Let swapped := TermSyntaxIsoOfNat (ty_prod X Y) (ty_prod Y X)
  (TermSyntaxIsoImage (ty_prod X Y) (ty_prod Y X) (renaming_above_source_swap X Y)).
Example renaming_above_swap_roundtrip_native
  : swapped.1 (ty_prod Y X) 𝟘 = tm_pair (tm_snd (# 𝟘)) (tm_fst (# 𝟘)) := eq_refl.

(** Identity forward with the original product eta loop as chosen inverse. *)
Let loop : P (ty_prod X Y) ⇒ P (ty_prod X Y) :=
  TermProductPairN X Y ∘Nv TermProductSplitN X Y.
Definition renaming_above_expanded : P (ty_prod X Y) ≅N P (ty_prod X Y).
Proof. exists IdN. intros Ξ. exists (loop Ξ).
  split; intros t; exact (term_product_split_pair X Y Ξ t).
Defined.
Let chosen := TermSyntaxIsoOfNat (ty_prod X Y) (ty_prod X Y) renaming_above_expanded.
Let chosen_image := TermSyntaxIsoImage (ty_prod X Y) (ty_prod X Y) chosen.
Example renaming_above_chosen_source_inverse_native
  : chosen.2.1 (ty_prod X Y) 𝟘 = tm_pair (tm_fst (# 𝟘)) (tm_snd (# 𝟘)) := eq_refl.
Example renaming_above_chosen_target_inverse_native (p : Tm Γ (ty_prod X Y))
  : InvN chosen_image.1 chosen_image.2 Γ p = tm_pair (tm_fst p) (tm_snd p) := eq_refl.
End renaming_above.
