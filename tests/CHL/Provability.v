From Cats Require Import
  CHL.Simple.Provability
  CHL.Simple.Lindenbaum
  CHL.Simple.CurryHoward
  Logic.IPC.Countermodel
  Logic.IPC.CCC.Core
  STLC.TypeCategory
  STLC.NbE.Normalization
  Cat.Core
  Cat.Functor.Core
  Cat.Terminal
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model
  Cat.Isomorphism.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope order_scope.

Section Reflection.
Universes b e l.
Constraint Set < b, b < e, e < l.
Context (B : Type@{b}) (x : B).
Let T := TyModel B : CCCModel@{b l b b e} B.
Let P := ProofModel B : CCCModel@{b l b b e} B.
Let A := IPC.CCC.Core.atom x.

Example reflected_initial
  : @is_initial (ImpMeetModelCat B) (ReachModelF B T)
  := ReachModel_initial (TyModel_initial B).

Example free_semilattice
  : ReachModel (TyModel B : CCCModel@{b l b b e} B)
    ≅[ImpMeetModelCat B] FragmentFormulaModel B
  := FreeImpMeetIso B.

(* These maps were unequal in the proof category. Reflection
   remembers both trees yet identifies parallel comparisons. *)
Let f : Hom[P] (conjF A A) A
  := and_l newest.
Let g : Hom[P] (conjF A A) A
  := and_r newest.

Example thin_projections
  : fmap (ReachUnit P) f ≈ fmap (ReachUnit P) g
  := tt.

Example stored_derivation
  : fmap (ReachUnit P) f = f
  := eq_refl.

Example direct_comparison (X Y : IPC.CCC.Core.Formula B)
    (p : ProofArrow X Y)
  : fmap (ProofFormulaIso B).1 (X := X) (Y := Y) p = embed_deriv p
  := eq_refl.

End Reflection.

Section Coherence.
Context (B : Type).

Definition proof_to_type
  := FreeImpMeetIso_coherence B (IPCTypeModelIso B).1.

Definition type_to_context
  := CtxLindenbaumIso_coherence B (HowardLambekModelIso B).1.

End Coherence.

Section Search.
Let A := ty_base true.
Let U := ty_base false.

Let atom_eq (x y : bool)
  : Decision (x = y).
Proof. apply decision_of_sumbool. decide equality. Defined.

Definition found_term (Γ : Ctx bool) (X : Ty bool)
  := match term_or_countermodel atom_eq Γ X with
     | inl _ => true
     | inr _ => false
     end.

Example identity_term
  : match tm_inhabitation_decision atom_eq ∅ (ty_arr A A) with
    | inl t => nf t = nf (ƛ (# 𝟘) : Tm ∅ (ty_arr A A))
    | inr _ => False
    end.
Proof. reflexivity. Qed.

Example refuted_atom
  : found_term (∅ ▻ A) U = false.
Proof. vm_compute. reflexivity. Qed.

(* Elimination of a disjunction is forbidden in the fragment.
   The recovered term has the original sequent. *)
Definition detour
  : IPC.Core.Deriv (premises_of_ctx (∅ ▻ A)) (formula_of_ty A)
  := or_e (or_l (B := falsity) IPC.Deduction.newest)
       IPC.Deduction.newest
       (false_e IPC.Deduction.newest).

Example read_detour
  : nf (term_of_tree (∅ ▻ A) A detour) = nf (# 𝟘 : Tm (∅ ▻ A) A).
Proof. reflexivity. Qed.

Example closed_detour
  : nf (term_of_tree ∅ (ty_arr A A) (IPC.Core.imp_i detour))
    = nf (ƛ (# 𝟘) : Tm ∅ (ty_arr A A)).
Proof. reflexivity. Qed.

End Search.
