From Cats Require Import
  STLC.TermBinarySubstitution
  STLC.TermBinaryRecovery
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
  Cat.Functor.FiniteProducts
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Actual binary substitution with strict below renaming bound. *)
Section below.
Universes b r e l.
Constraint b < r, r < e, e < l.
Context {B : Type@{b}} (Z A U Y D V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance below_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α : PointwiseProductF (P Z) (P A) ⇒ P U)
 (p : P Y ⇒ P Z) (q : P D ⇒ P A) (s : P U ⇒ P V).
Context (Γ Δ : Ctx B) (y : Tm Γ Y) (d : Tm Γ D) (ρ : Ren Δ Γ).
Let changed : PointwiseProductF (P Y) (P D) ⇒ P V :=
 TermBinaryChangeN Z A U Y D V α p q s.
Example below_native : changed Γ (y,d) = s Γ (α Γ (p Γ y,q Γ d)) := eq_refl.
Example below_recovery_native
 : TermBinarySub Y D V changed V 𝟘 =
 s (∅ ▻ ty_prod Y D) (α (∅ ▻ ty_prod Y D)
  (p (∅ ▻ ty_prod Y D) (tm_fst (# 𝟘)),q (∅ ▻ ty_prod Y D) (tm_snd (# 𝟘)))) := eq_refl.
Definition below_recovery := term_binary_sub_change Z A U Y D V α p q s.
Context (pi : P Y ≅N P Z) (qi : P D ≅N P A) (si : P U ≅N P V).
Definition below_inverse_l := term_binary_change_inverse_l Z A U Y D V α pi qi si.
Context (β : PointwiseProductF (P Y) (P D) ⇒ P V).
Definition below_inverse_r := term_binary_change_inverse_r Z A U Y D V β pi qi si.
Example below_inverse_native (z : Tm Γ Z) (a : Tm Γ A)
 : TermBinaryChangeN Y D V Z A U β (InvN pi.1 pi.2) (InvN qi.1 qi.2) (InvN si.1 si.2) Γ (z,a)
 = InvN si.1 si.2 Γ (β Γ (InvN pi.1 pi.2 Γ z,InvN qi.1 qi.2 Γ a)) := eq_refl.
Example below_rewrite (α' : PointwiseProductF (P Z) (P A) ⇒ P U) (H : α ≈N α')
 : changed ≈N TermBinaryChangeN Z A U Y D V α' p q s.
Proof. unfold changed. rewrite H. reflexivity. Qed.
Example below_rename
 : TmEq@{b e _} ((changed Γ (y,d))⟨ρ⟩) (changed Δ (y⟨ρ⟩,d⟨ρ⟩)).
Proof.
 pose proof (nat_naturality changed
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (y,d)) as K.
 change (TmEq@{b e _} (changed Δ (y[RenSub ρ],d[RenSub ρ]))
  ((changed Γ (y,d))[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
Let projection : P (ty_prod Z Y) ⇒ P Z :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P Z) (P Y) ∘Nv TermProductSplitN Z Y.
Let duplicate : P (ty_prod Z A) ⇒ P (ty_prod (ty_prod Z A) (ty_prod Z A)) :=
 TermProductPairN (ty_prod Z A) (ty_prod Z A) ∘Nv
 PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Example below_projection_duplication (t : Tm Γ (ty_prod Z Y)) (a : Tm Γ A)
 : TermBinaryChangeN Z A (ty_prod Z A) (ty_prod Z Y) A
   (ty_prod (ty_prod Z A) (ty_prod Z A)) (TermProductPairN Z A) projection IdN duplicate Γ (t,a)
 = tm_pair (tm_pair (tm_fst t) a) (tm_pair (tm_fst t) a) := eq_refl.
Definition below_actual_recovery := term_binary_sub_change Z A (ty_prod Z A)
 (ty_prod Z Y) A (ty_prod (ty_prod Z A) (ty_prod Z A))
 (TermProductPairN Z A) projection IdN duplicate.
Fail Definition below_no_native_inverse (z : Tm Γ Z) (a : Tm Γ A)
 : TermBinaryChangeN Y D V Z A U
   (TermBinaryChangeN Z A U Y D V α pi.1 qi.1 si.1)
   (InvN pi.1 pi.2) (InvN qi.1 qi.2) (InvN si.1 si.2) Γ (z,a) = α Γ (z,a) := eq_refl.
End below.

(** Actual binary substitution with strict above renaming bound. *)
Section above.
Universes b r e l.
Constraint b < e, e < r, r < l.
Context {B : Type@{b}} (Z A U Y D V : Ty B).
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let P (K : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh K.
Local Instance above_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Context (α : PointwiseProductF (P Z) (P A) ⇒ P U)
 (p : P Y ⇒ P Z) (q : P D ⇒ P A) (s : P U ⇒ P V).
Context (Γ Δ : Ctx B) (y : Tm Γ Y) (d : Tm Γ D) (ρ : Ren Δ Γ).
Let changed : PointwiseProductF (P Y) (P D) ⇒ P V :=
 TermBinaryChangeN Z A U Y D V α p q s.
Example above_native : changed Γ (y,d) = s Γ (α Γ (p Γ y,q Γ d)) := eq_refl.
Example above_recovery_native
 : TermBinarySub Y D V changed V 𝟘 =
 s (∅ ▻ ty_prod Y D) (α (∅ ▻ ty_prod Y D)
  (p (∅ ▻ ty_prod Y D) (tm_fst (# 𝟘)),q (∅ ▻ ty_prod Y D) (tm_snd (# 𝟘)))) := eq_refl.
Definition above_recovery := term_binary_sub_change Z A U Y D V α p q s.
Context (pi : P Y ≅N P Z) (qi : P D ≅N P A) (si : P U ≅N P V).
Definition above_inverse_l := term_binary_change_inverse_l Z A U Y D V α pi qi si.
Context (β : PointwiseProductF (P Y) (P D) ⇒ P V).
Definition above_inverse_r := term_binary_change_inverse_r Z A U Y D V β pi qi si.
Example above_inverse_native (z : Tm Γ Z) (a : Tm Γ A)
 : TermBinaryChangeN Y D V Z A U β (InvN pi.1 pi.2) (InvN qi.1 qi.2) (InvN si.1 si.2) Γ (z,a)
 = InvN si.1 si.2 Γ (β Γ (InvN pi.1 pi.2 Γ z,InvN qi.1 qi.2 Γ a)) := eq_refl.
Example above_rewrite (α' : PointwiseProductF (P Z) (P A) ⇒ P U) (H : α ≈N α')
 : changed ≈N TermBinaryChangeN Z A U Y D V α' p q s.
Proof. unfold changed. rewrite H. reflexivity. Qed.
Example above_rename
 : TmEq@{b e _} ((changed Γ (y,d))⟨ρ⟩) (changed Δ (y⟨ρ⟩,d⟨ρ⟩)).
Proof.
 pose proof (nat_naturality changed
  (fmap (RenamingToContextF B : Fct (RenamingCat B : Cat@{b b r l l}) C) ρ) (y,d)) as K.
 change (TmEq@{b e _} (changed Δ (y[RenSub ρ],d[RenSub ρ]))
  ((changed Γ (y,d))[RenSub ρ])) in K.
 rewrite !subst_ren in K. symmetry. exact K.
Qed.
Let projection : P (ty_prod Z Y) ⇒ P Z :=
 PointwiseFstN (C^op) SetCat@{b e _ l} (P Z) (P Y) ∘Nv TermProductSplitN Z Y.
Let duplicate : P (ty_prod Z A) ⇒ P (ty_prod (ty_prod Z A) (ty_prod Z A)) :=
 TermProductPairN (ty_prod Z A) (ty_prod Z A) ∘Nv
 PointwisePairN (C^op) SetCat@{b e _ l} IdN IdN.
Example above_projection_duplication (t : Tm Γ (ty_prod Z Y)) (a : Tm Γ A)
 : TermBinaryChangeN Z A (ty_prod Z A) (ty_prod Z Y) A
   (ty_prod (ty_prod Z A) (ty_prod Z A)) (TermProductPairN Z A) projection IdN duplicate Γ (t,a)
 = tm_pair (tm_pair (tm_fst t) a) (tm_pair (tm_fst t) a) := eq_refl.
Definition above_actual_recovery := term_binary_sub_change Z A (ty_prod Z A)
 (ty_prod Z Y) A (ty_prod (ty_prod Z A) (ty_prod Z A))
 (TermProductPairN Z A) projection IdN duplicate.
Fail Definition above_no_native_inverse (z : Tm Γ Z) (a : Tm Γ A)
 : TermBinaryChangeN Y D V Z A U
   (TermBinaryChangeN Z A U Y D V α pi.1 qi.1 si.1)
   (InvN pi.1 pi.2) (InvN qi.1 qi.2) (InvN si.1 si.2) Γ (z,a) = α Γ (z,a) := eq_refl.
End above.
