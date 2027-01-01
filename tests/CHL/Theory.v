From Cats Require Import
  CHL.Simple.Theory.Free
  STLC.Relative.Initial
  CHL.Simple.CurryHoward
  Logic.IPC.CCC.Universal
  STLC.Model
  Cat.Core
  Cat.Natural
  Cat.CatCat
  Cat.Functor.Core
  Cat.CCC.Free
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category.
From Cats.Set Require Import
  Decision.

Section Bounds.
Universes b h e l.
Constraint Set < b, b < h, h < e, e < l.
Context (C : CCC@{b h e l l}).

Example recover_language
  : ExprCCC (InternalLanguage C) ≅[CCCCat] C
  := InternalLanguage_iso C.

Example translate_theory (T : LambdaTheory@{h b e})
  : Hom[CCCCat] (DeductionCCC (DeductionOf T)) (ExprCCC T)
  := (LambdaDeductionCCCIso T).1.

Example recover_category
  : (TheoryCHLIso.1 (TheoryCHLIso.2.1 C)) ≅[CCCCat] C
  := ((snd TheoryCHLIso.2.2).1 C; (snd TheoryCHLIso.2.2).2 C).

End Bounds.

(* A single endomorphism with an idempotence equation. *)

Section Action.
Let A := ty_base tt.
Inductive Operation : Ty unit → Ty unit → Type :=
  | tick : Operation A A.

Definition Actions
  : Signature
  := MakeSignature unit {|primitive := Operation|}.

Let t : @Expr Actions A A := @e_prim Actions A A tick.

Inductive Laws : ∀ {X Y : Ty Actions}, Expr X Y → Expr X Y → Type :=
  | twice : Laws (e_sub t t) t.

Definition IdempotentTheory
  : LambdaTheory
  := MakeLambdaTheory Actions {|equation := @Laws|}.

Example rewritten
  : InducedDeductionEq (DeductionOf IdempotentTheory)
    (expr_proof (e_sub t t)) (expr_proof t).
Proof.
  apply (snd (term_axioms_roundtrip IdempotentTheory _ _)).
  exact (ee_given IdempotentTheory twice).
Qed.

End Action.

Section FreeBounds.
Universes b e l.
Constraint Set < b, b < e, e < l.
Context (B : Type@{b}).
Let T := ExprModel B : CCCModel@{b l b b e} B.
Let D := DeductionModel B : CCCModel@{b l b b e} B.
Example comparison_triangle
  : (HowardLambekModelIso B).1 ∘
      ((ExprTyModelIso B).1 ∘
        ((DeductionExprModelIso B).1 : Hom[CCCModelCat B] D T))
    ≈ (CHLModelIso B).1 ∘ (DeductionProofModelIso B).1
  := chl_triangle B.
End FreeBounds.

Section FreeTests.
Universes b e l.
Constraint Set < b, b < e, e < l.
Context (B : Type@{b}) (d : ∀ x y : B, Decision (x = y)).
Let M := DeductionModel B : CCCModel@{b l b b e} B.

Example free_proofs {X Y : M} (p q : Hom X Y)
  : Decision (p ≈ q)
  := initial_map_decision (DeductionModel_initial B) d p q.

Example universal_deductions
  : is_universal_arrow CCCForgetF (A := M) (GenDiagram M)
  := initial_universal_diagram M (DeductionModel_initial B).

Example explicit_and_universal
  : fmap (GenDiagramF B) (CHLModelIso B).1
    ≈ (initial_unique (GenDiagramF_initial (ProofModel_initial B))
        (GenDiagramF_initial (CtxModel_initial B))).1.
Proof.
  apply initial_arrow_eq.
  apply GenDiagramF_initial, ProofModel_initial.
Qed.

End FreeTests.

Section Compute.
Let d (x y : bool) : Decision (x = y).
Proof. apply decision_of_sumbool. decide equality. Defined.

Let A := ty_base true.
Let M := ExprModel bool.
Let X := ty_prod A A.
Let p : Hom[M] X A := e_fst.
Let q : Hom[M] X A := e_snd.

Example distinct_projections
  : match initial_map_decision (ExprModel_initial bool) d p q with
    | inl _ => false
    | inr _ => true
    end = true
  := eq_refl.

Example product_beta
  : match initial_map_decision (ExprModel_initial bool) d
      (e_sub e_fst (e_pair p q)) p with
    | inl _ => true
    | inr _ => false
    end = true
  := eq_refl.

End Compute.
