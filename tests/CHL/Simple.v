From Cats Require Import
  CHL.Simple.Core
  Logic.IPC.Deduction
  Logic.IPC.CCC.Inclusion
  CHL.Simple.Presheaf
  CHL.Simple.CurryHoward
  CHL.Simple.Semantics
  CHL.Simple.Coherence
  STLC.Category
  STLC.TermPresheaf.Core
  STLC.Types.Category
  STLC.NbE.Normalization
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
    = IPC.Core.imp_i (IPC.Core.and_l (B := formula_of_ty A)
        IPC.Deduction.newest)
  := eq_refl.

Example nested_disjunction
  : read_ty (formula_of_ty A ⇒ᵢ ⊤ᵢ ∨ᵢ ⊤ᵢ) = None.
Proof. cbn. rewrite read_ty_formula_of_ty. reflexivity. Qed.

End Position.

Section ProofTrees.
Universe a.
Constraint Set < a.
Context {V : Type@{a}} (Γ : list (Formula V)).

Definition detour
  : IPC.Core.Deriv (embed_context Γ) ⊤ᵢ
  := or_e (or_l (B := ⊤ᵢ) IPC.Core.truth_i)
       IPC.Core.truth_i IPC.Core.truth_i.

Definition hidden_false
  : IPC.Core.Deriv (embed_context Γ) ⊤ᵢ
  := IPC.Core.imp_e (A := ⊥ᵢ ⇒ᵢ ⊤ᵢ)
       (IPC.Core.imp_i IPC.Core.truth_i)
       (IPC.Core.imp_i IPC.Core.truth_i).

Local Definition last_rule_check {G} {T : IPC.Core.Formula V}
    (p : IPC.Core.Deriv G T)
  : Type
  := match p with
     | or_e _ _ _ => Empty_set
     | @IPC.Core.imp_e _ _ _ P _ _ _ =>
         match P with
         | IPC.Core.implF IPC.Core.falsity _ => Empty_set
         | _ => unit
         end
     | _ => unit
     end.

Local Lemma fragment_last_rule {Δ B} (p : @Deriv V Δ B)
  : last_rule_check (embed_deriv p).
Proof.
  destruct p; try exact tt.
  destruct A; try exact tt. destruct A1; exact tt.
Qed.

Example reject_detour
  : InFragment (Γ := Γ) (A := truth) detour → Empty_set.
Proof.
  intros [p h]. pose proof (fragment_last_rule p) as k.
  rewrite h in k. exact k.
Qed.

Example reject_hidden_false
  : InFragment (Γ := Γ) (A := truth) hidden_false → Empty_set.
Proof.
  intros [p h]. pose proof (fragment_last_rule p) as k.
  rewrite h in k. exact k.
Qed.

Example read_older (A : Formula V)
  : to_term (imp_i (imp_i (weaken A (newest (Γ := Γ) (A := A)))))
    = ƛ (ƛ (# (↑v 𝟘)))
  := eq_refl.

Definition redex : Deriv Γ truth
  := imp_e (A := truth) (imp_i truth_i) truth_i.

Example read_redex
  : to_term redex = (ƛ ⋆) · ⋆
  := eq_refl.

Example redex_raw
  : embed_deriv redex = IPC.Core.truth_i → Empty_set.
Proof. discriminate. Qed.

End ProofTrees.

Section Levels.
Universes b e.
Constraint Set < e, e < b.
Context {V : Type@{b}} (Γ : list (Formula V)) (A : Formula V).

Example raw_iso_reads_term (p : Deriv Γ A)
  : (IPCRawIso@{b e _ _ _ _} Γ A).1 p = to_term p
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

Example proof_at_newest (p : Deriv (to_premises Γ) (to_formula A))
  : proof_representation.1 Γ p A 𝟘 = read_term p
  := eq_refl.

Example separated_completeness
    (p q : Deriv (to_premises Γ) (to_formula A))
  : ProofEq@{b e} p q ↔ OpenProofModelEq@{b e l _ _ _ _ _ _} p q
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
  : (proof_action (A := ty_arr A A) (Δ := ∅ ▻ A ▻ A) (Γ := ∅ ▻ A)
      (sub_empty ▻Sub (# (↑v 𝟘)))
      (imp_i (weaken (to_formula A) newest)))
    = imp_i (hyp (Γ := to_premises (∅ ▻ A ▻ A ▻ A))
        (A := to_formula A) (inr (inr (inl here))))
  := eq_refl.

Context (X Y : Formula V).

Definition result
  : (ProofCCC V : CCC@{b b e l l})
    ≅[CCCCat] (CtxCat_CCC V : CCC@{b b e l l})
  := CurryHowardLambekIso V.

Example object_action
  : result.1 X = ∅ ▻ to_type X
  := eq_refl.

Example arrow_action (p : ProofArrow X Y)
  : fmap result.1 (X := X) (Y := Y) p (to_type Y) 𝟘 = to_term p
  := eq_refl.

Let P := ProofCCC V : CCC@{b b e l l}.
Let T := TyCat_CCC V : CCC@{b b e l l}.
Let C := CtxCat_CCC V : CCC@{b b e l l}.

(* Both factors also work with independently fixed endpoints. *)
Let ch : P ≅[CCCCat] T := CurryHowardIso V.
Let hl : T ≅[CCCCat] C := HowardLambekIso V.

Example staged_comparison
  : P ≅[CCCCat] C
  := iso_trans ch hl.

Example proof_unit
  : @Term P _ = truth
  := eq_refl.

Example proof_and
  : @Prod P _ X Y = conjF X Y
  := eq_refl.

Example proof_imp
  : @exp P _ _ Y X = implF X Y
  := eq_refl.

End Correspondence.

(* The same sequent has distinct arrows even after quotienting. *)
Section Projections.
Universes b e l.
Constraint b < e, e < l.
Context {B : Type@{b}} (x : B).
Let A := atom x.
Let P := ProofCCC B : CCC@{b b e l l}.

Let f : Hom[P] (@Prod P _ A A) A
  := and_l newest.
Let g : Hom[P] (@Prod P _ A A) A
  := and_r newest.

Example different_derivations
  : f ≈ g → Empty_set.
Proof.
  intro h.
  pose proof (nf_tm_eq (to_term_eq (p := f) (q := g) h)) as k.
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

End Models.
