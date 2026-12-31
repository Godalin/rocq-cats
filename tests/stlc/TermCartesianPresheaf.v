From Cats Require Import
  STLC.TermPresheaf.Cartesian
  STLC.TermPresheaf.Core
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Diagram.Core
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product
  Terminal.

(** * Finite-Product Syntax Consumers *)

Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** ** packaging_below *)

Section packaging_below.
Universes b e l k.
Constraint b < e, e < k, k < l.
Context {B : Type@{b}} (A U : Ty B).
Let C := CtxCat@{b e l} B.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ k} := TmSubstitutionPsh T.
Local Instance products : HasProduct SetCat@{b e _ k} := SetCat_HasProduct.
Let Q := PointwiseProductF (P A) (P U).
Let splitN : P (ty_prod A U) ⇒ Q := TermProductSplitN A U.
Let pairN : Q ⇒ P (ty_prod A U) := TermProductPairN A U.
Definition packaging_below_product_iso : P (ty_prod A U) ≅N Q := term_product_nat_iso A U.
Definition packaging_below_unit_iso : P ty_unit ≅N ConstF (C^op) UnitS@{b e} := term_unit_nat_iso.

Context (Γ Δ : Ctx B) (a a' : Tm Γ A) (u u' : Tm Γ U).
Context (t v : Tm Γ (ty_prod A U)) (σ : Sub Δ Γ).
Example packaging_below_split_native : splitN Γ t = (tm_fst t, tm_snd t) := eq_refl.
Example packaging_below_pair_native : pairN Γ (a,u) = tm_pair a u := eq_refl.
Example packaging_below_saved_pair_native
  : InvN packaging_below_product_iso.1 packaging_below_product_iso.2 Γ (a,u) = tm_pair a u := eq_refl.
Example packaging_below_saved_unit_native
  : InvN packaging_below_unit_iso.1 packaging_below_unit_iso.2 Γ tt = tm_unit := eq_refl.
Example packaging_below_unit_forget_native
  : packaging_below_unit_iso.1 Γ tm_unit = tt := eq_refl.
Example packaging_below_unit_eta (w : Tm Γ ty_unit)
  : InvN packaging_below_unit_iso.1 packaging_below_unit_iso.2 Γ (packaging_below_unit_iso.1 Γ w) ≈S w.
Proof. symmetry. apply tm_eq_unit_η. Qed.
Example packaging_below_singleton_split_native
    (ξ : Sub Γ (ctx_snoc ctx_empty (ty_prod A U)))
  : splitN Γ (SingletonTermN (ty_prod A U) Γ ξ) =
      (tm_fst (ξ (ty_prod A U) var_zero), tm_snd (ξ (ty_prod A U) var_zero)) := eq_refl.
Example packaging_below_substituted_pair_native
  : pairN Δ (fmap (P A) σ a, fmap (P U) σ u) = tm_pair (a[σ]) (u[σ]) := eq_refl.
Example packaging_below_pair_substitution
  : fmap (P (ty_prod A U)) σ (pairN Γ (a,u)) ≈S
      pairN Δ (fmap (P A) σ a, fmap (P U) σ u).
Proof. reflexivity. Qed.
Example packaging_below_split_substitution
  : splitN Δ (fmap (P (ty_prod A U)) σ t) ≈S fmap Q σ (splitN Γ t).
Proof. exact (nat_naturality splitN σ t). Qed.
Example packaging_below_split_rewrite (H : @carrier_equiv (P (ty_prod A U) Γ) t v)
  : splitN Γ t ≈S splitN Γ v.
Proof. rewrite H. reflexivity. Qed.
Example packaging_below_pair_rewrite
    (H : @carrier_equiv (P A Γ) a a') (K : @carrier_equiv (P U Γ) u u')
  : pairN Γ (a,u) ≈S pairN Γ (a',u').
Proof.
  assert (L : @carrier_equiv (Q Γ) (a,u) (a',u')) by (split; assumption).
  rewrite L. reflexivity.
Qed.
Example packaging_below_beta
  : splitN Γ (pairN Γ (a,u)) ≈S (a,u).
Proof. exact (term_product_pair_split A U Γ (a,u)). Qed.
Example packaging_below_eta
  : pairN Γ (splitN Γ t) ≈S t.
Proof. exact (term_product_split_pair A U Γ t). Qed.
Fail Definition packaging_below_no_native_beta : splitN Γ (pairN Γ (a,u)) = (a,u) := eq_refl.
Fail Definition packaging_below_no_native_eta : pairN Γ (splitN Γ t) = t := eq_refl.
End packaging_below.

(** ** packaging_above *)

Section packaging_above.
Universes b e l k.
Constraint b < e, e < l, l < k.
Context {B : Type@{b}} (A U : Ty B).
Let C := CtxCat@{b e l} B.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ k} := TmSubstitutionPsh T.
Local Instance products_above : HasProduct SetCat@{b e _ k} := SetCat_HasProduct.
Let Q := PointwiseProductF (P A) (P U).
Let splitN : P (ty_prod A U) ⇒ Q := TermProductSplitN A U.
Let pairN : Q ⇒ P (ty_prod A U) := TermProductPairN A U.
Definition packaging_above_product_iso : P (ty_prod A U) ≅N Q := term_product_nat_iso A U.
Definition packaging_above_unit_iso : P ty_unit ≅N ConstF (C^op) UnitS@{b e} := term_unit_nat_iso.

Context (Γ Δ : Ctx B) (a a' : Tm Γ A) (u u' : Tm Γ U).
Context (t v : Tm Γ (ty_prod A U)) (σ : Sub Δ Γ).
Example packaging_above_split_native : splitN Γ t = (tm_fst t, tm_snd t) := eq_refl.
Example packaging_above_pair_native : pairN Γ (a,u) = tm_pair a u := eq_refl.
Example packaging_above_saved_pair_native
  : InvN packaging_above_product_iso.1 packaging_above_product_iso.2 Γ (a,u) = tm_pair a u := eq_refl.
Example packaging_above_saved_unit_native
  : InvN packaging_above_unit_iso.1 packaging_above_unit_iso.2 Γ tt = tm_unit := eq_refl.
Example packaging_above_unit_forget_native
  : packaging_above_unit_iso.1 Γ tm_unit = tt := eq_refl.
Example packaging_above_unit_eta (w : Tm Γ ty_unit)
  : InvN packaging_above_unit_iso.1 packaging_above_unit_iso.2 Γ (packaging_above_unit_iso.1 Γ w) ≈S w.
Proof. symmetry. apply tm_eq_unit_η. Qed.
Example packaging_above_singleton_split_native
    (ξ : Sub Γ (ctx_snoc ctx_empty (ty_prod A U)))
  : splitN Γ (SingletonTermN (ty_prod A U) Γ ξ) =
      (tm_fst (ξ (ty_prod A U) var_zero), tm_snd (ξ (ty_prod A U) var_zero)) := eq_refl.
Example packaging_above_substituted_pair_native
  : pairN Δ (fmap (P A) σ a, fmap (P U) σ u) = tm_pair (a[σ]) (u[σ]) := eq_refl.
Example packaging_above_pair_substitution
  : fmap (P (ty_prod A U)) σ (pairN Γ (a,u)) ≈S
      pairN Δ (fmap (P A) σ a, fmap (P U) σ u).
Proof. reflexivity. Qed.
Example packaging_above_split_substitution
  : splitN Δ (fmap (P (ty_prod A U)) σ t) ≈S fmap Q σ (splitN Γ t).
Proof. exact (nat_naturality splitN σ t). Qed.
Example packaging_above_split_rewrite (H : @carrier_equiv (P (ty_prod A U) Γ) t v)
  : splitN Γ t ≈S splitN Γ v.
Proof. rewrite H. reflexivity. Qed.
Example packaging_above_pair_rewrite
    (H : @carrier_equiv (P A Γ) a a') (K : @carrier_equiv (P U Γ) u u')
  : pairN Γ (a,u) ≈S pairN Γ (a',u').
Proof.
  assert (L : @carrier_equiv (Q Γ) (a,u) (a',u')) by (split; assumption).
  rewrite L. reflexivity.
Qed.
Example packaging_above_beta
  : splitN Γ (pairN Γ (a,u)) ≈S (a,u).
Proof. exact (term_product_pair_split A U Γ (a,u)). Qed.
Example packaging_above_eta
  : pairN Γ (splitN Γ t) ≈S t.
Proof. exact (term_product_split_pair A U Γ t). Qed.
Fail Definition packaging_above_no_native_beta : splitN Γ (pairN Γ (a,u)) = (a,u) := eq_refl.
Fail Definition packaging_above_no_native_eta : pairN Γ (splitN Γ t) = t := eq_refl.
End packaging_above.
