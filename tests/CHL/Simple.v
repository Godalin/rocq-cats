From Cats Require Import
  CHL.Simple.Raw
  CHL.Simple.Lambek
  CHL.Simple.Semantics
  CHL.Simple.Initial
  CHL.Simple.Coherence
  Logic.IPC.Deduction
  STLC.Category
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Normalization
  STLC.CCC
  Cat.Core
  Cat.Functor.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.CCC.Model
  Cat.Isomorphism
  Cat.Natural
  Cat.Presheaf.Core.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_sub_scope.

Section Position.
Universe a.
Constraint Set < a.
Context {V : Type@{a}} (Γ : Ctx V) (A : Ty V).

Example newest_occurrence
  : hyp_of_var (Γ := Γ ▻ A ▻ A) (A := A) 𝟘 = inl here
  := eq_refl.

Example older_occurrence
  : hyp_of_var (Γ := Γ ▻ A ▻ A) (A := A) (↑v 𝟘)
    = inr (inl here)
  := eq_refl.

Example first_projection
  : deriv_of_tm (Γ := Γ) (A := ty_arr (ty_prod A A) A)
      (ƛ (π₁ (# 𝟘)))
    = imp_i (and_l (B := formula_of_ty A) newest)
  := eq_refl.

Example nested_disjunction
  : read_ty (formula_of_ty A ⇒ᵢ ⊤ᵢ ∨ᵢ ⊤ᵢ) = None.
Proof. cbn. rewrite read_ty_formula_of_ty. reflexivity. Qed.

End Position.

Section ProofTrees.
Universe a.
Constraint Set < a.
Context {V : Type@{a}} (Γ : Ctx V).

(* Both endpoints fit the fragment, but the case split does not. *)
Definition detour
  : Tree Γ ty_unit
  := or_e (or_l (B := ⊤ᵢ) truth_i) truth_i truth_i.

(* All rules here are allowed, but the argument type is not. *)
Definition hidden_false
  : Tree Γ ty_unit
  := imp_e (A := ⊥ᵢ ⇒ᵢ ⊤ᵢ) (imp_i truth_i) (imp_i truth_i).

Local Definition last_rule_check {Δ B} (p : @Tree V Δ B)
  : Type
  := match p with
     | or_e _ _ _ => Empty_set
     | @imp_e _ _ _ P _ _ _ =>
         match read_ty P with
         | Some _ => unit
         | None => Empty_set
         end
     | _ => unit
     end.

Local Lemma fragment_last_rule {Δ B} {p : @Tree V Δ B}
  : InFragment p → last_rule_check p.
Proof.
  intro h. destruct h; try exact tt.
  cbn. fold (formula_of_ty A).
  rewrite read_ty_formula_of_ty. exact tt.
Qed.

Example reject_detour
  : InFragment detour → Empty_set
  := fragment_last_rule (p := detour).

Example reject_hidden_false
  : InFragment hidden_false → Empty_set
  := fragment_last_rule (p := hidden_false).

Example read_older (A : Ty V)
  : tm_of_deriv (frag_lam (frag_lam
      (frag_var (Γ := Γ ▻ A ▻ A) (A := A) (↑v 𝟘))))
    = ƛ (ƛ (# (↑v 𝟘)))
  := eq_refl.

Definition redex
  : Tree Γ ty_unit
  := imp_e (A := ⊤ᵢ) (imp_i truth_i) truth_i.

Example read_redex
  : tm_of_deriv (p := redex)
      (frag_app (frag_lam frag_unit) frag_unit)
    = (ƛ ⋆) · ⋆
  := eq_refl.

Example redex_raw
  : redex = truth_i → Empty_set.
Proof. discriminate. Qed.

End ProofTrees.

Section Levels.
Universes b e.
Constraint Set < e, e < b.
Context {V : Type@{b}} (Γ : Ctx V) (A : Ty V).

Example raw_iso_levels
  : RawProofS Γ A ≅[SetCat@{b e _ _}] RawTmS Γ A
  := raw_curry_howard_iso Γ A.

Example raw_iso_reads_term (t : Tm Γ A)
  : raw_iso_levels.1 (deriv_of_tm t; deriv_of_tm_fragment t)
    = tm_of_deriv (deriv_of_tm_fragment t)
  := eq_refl.

End Levels.

Section Representation.
Universes b e l.
Constraint b < e, e < l.
Context {B : Type@{b}} (Γ : Ctx B) (A : Ty B).
Let C := CtxCat@{b e l} B.

Example term_representation
  : TmSubstitutionPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
  := term_representation_iso A.

Example write_singleton (t : Tm Γ A)
  : term_representation.1 Γ t A 𝟘 = t
  := eq_refl.

Example read_singleton (σ : Hom[C] Γ (∅ ▻ A))
  : term_representation.2.1 Γ σ = σ A 𝟘
  := eq_refl.

Example proof_representation
  : ProofPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
  := proof_representation_iso A.

Example proof_at_newest (p : SimpleProof Γ A)
  : proof_representation.1 Γ p A 𝟘 = decode p
  := eq_refl.

Example separated_completeness (p q : SimpleProof Γ A)
  : ProofEq@{b e} p q ↔ ProofModelEq@{b e l _ _ _ _ _} p q
  := proof_soundness_iff_completeness p q.

Example open_proof_representation
  : ProofPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
  := (OpenArrowN A; OpenArrowN_is_iso A).

Example packed_agreement
  : open_proof_representation.1 ≈N proof_representation.1
  := OpenArrowN_coherence A.

End Representation.

Section Correspondence.
Universes b e l.
Constraint b < e, e < l.
Context (V : Type@{b}) (A U : Ty V).

(* Replacing the free variable by the older of two assumptions
   must skip the new variable introduced by implication. *)
Example under_binder
  : (proof_action (Δ := ∅ ▻ A ▻ A) (Γ := ∅ ▻ A)
      (sub_empty ▻Sub (# (↑v 𝟘)))
      (proof_lam (A := A) (B := A) (proof_var (↑v 𝟘)))).1
    = imp_i (hyp (Γ := premises_of_ctx (∅ ▻ A ▻ A ▻ A))
        (A := formula_of_ty A) (inr (inr (inl here))))
  := eq_refl.

Definition result
  : ProofCat_CCC V ≅[CCCCat] (CtxCat_CCC V : CCC@{b b e l l})
  := CurryHowardLambekIso V.

Example object_action
  : result.1 A = ∅ ▻ A
  := eq_refl.

Example arrow_action (p : SimpleProof (∅ ▻ A) U)
  : fmap result.1 (X := A) (Y := U) p U 𝟘 = decode p
  := eq_refl.

Let P := ProofCat_CCC V : CCC@{b b e l l}.
Let T := TyCat_CCC V : CCC@{b b e l l}.
Let C := CtxCat_CCC V : CCC@{b b e l l}.

(* Both factors also work with independently fixed endpoints. *)
Let ch : P ≅[CCCCat] T := CurryHowardIso V.
Let hl : T ≅[CCCCat] C := HowardLambekIso V.

Example staged_comparison
  : P ≅[CCCCat] C
  := iso_trans ch hl.

Example proof_unit
  : @Term P _ = ty_unit
  := eq_refl.

Example proof_and
  : @Prod P _ A U = ty_prod A U
  := eq_refl.

Example proof_imp
  : @exp P _ _ U A = ty_arr A U
  := eq_refl.

End Correspondence.

(* The same sequent has distinct arrows even after quotienting. *)
Section Projections.
Universes b e l.
Constraint b < e, e < l.
Context {B : Type@{b}} (x : B).
Let A := ty_base x.
Let P := ProofCat_CCC B : CCC@{b b e l l}.

Let f : Hom[P] (@Prod P _ A A) A
  := proof_fst (proof_id (ty_prod A A)).
Let g : Hom[P] (@Prod P _ A A) A
  := proof_snd (proof_id (ty_prod A A)).

Example different_derivations
  : f ≈ g → Empty_set.
Proof.
  intro h. pose proof (nf_tm_eq (decode_eq h)) as k.
  discriminate k.
Qed.

Example different_projections
  : @HomEq P (@Prod P _ A A) A π1 π2 → Empty_set.
Proof.
  intro h. apply different_derivations.
  transitivity (π1 ∘ ⟨f, g⟩).
  - symmetry. apply product_β1.
  - rewrite h. apply product_β2.
Qed.

End Projections.

Section Models.
Universes b e l.
Constraint b < e, e < l.
Context (B : Type@{b}).

Let P := ProofModel B : CCCModel@{b l b b e} B.
Let T := TyModel B : CCCModel@{b l b b e} B.
Let C := CtxModel B : CCCModel@{b l b b e} B.

Example proof_initial
  : @is_initial (CCCModelCat B) P
  := ProofModel_initial B.

Example type_initial
  : @is_initial (CCCModelCat B) T
  := TyModel_initial B.

Example context_initial
  : @is_initial (CCCModelCat B) C
  := CtxModel_initial B.

Example free_comparison
  : P ≅[CCCModelCat B] C
  := initial_unique proof_initial context_initial.

Example gen_action (x : B)
  : gen C x = ∅ ▻ ty_base x
  := eq_refl.

Example interpretation (M : CCCModel@{b l b b e} B) (x : B)
  : ((type_initial M).1 : CCCModelMap T M) (ty_base x)
    = gen M x
  := eq_refl.

Example from_initiality
  : (ProofModel B : CCCModel@{b l b b e} B)
    ≅[CCCModelCat B] CtxModel B
  := CHLInitialIso B.

End Models.
