From Cats.CHL.Theory Require Import Free.
From Cats.CHL.Simple Require Import Initial.
From Cats.Cat Require Import
  Core
  Natural
  CatCat
  CCC.Model
  CCC.Core
  CCC.Functor
  CCC.Category
  Functor.Core.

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
  : DeductionEq (DeductionOf IdempotentTheory)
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
