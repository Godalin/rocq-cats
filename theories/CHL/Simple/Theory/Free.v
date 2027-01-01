From Cats Require Export
  Cat.CCC.Presentation.Free
  CHL.Simple.Theory.Core.
From Cats Require Import
  CHL.Simple.CurryHoward
  Cat.Core
  Cat.CCC.Core
  Cat.CCC.Model
  Cat.Terminal.

(** * Comparing Bare Presentations

    The empty signature and the empty equational extension
    leave only the generators. Compare their initial models. *)

(** * 比较无附加规则的呈现

    空运算签名与空方程扩张只留下生成元。这里比较它们的始模型。 *)

Section Generators.
Universes b e l.
Context (B : Type@{b}).

(** Identify the two bare presentations with the derivations
    and terms of the fixed-generator correspondence. *)

(** 将两种无附加规则的呈现分别与固定生成元对应中的推导和项联系起来。 *)

Definition ExprTyModelIso
  : (ExprModel B : CCCModel@{b l b b e} B)
    ≅[CCCModelCat B] TyModel B
  := initial_unique (ExprModel_initial B) (TyModel_initial B).

Definition DeductionProofModelIso
  : (DeductionModel B : CCCModel@{b l b b e} B)
    ≅[CCCModelCat B] ProofModel B
  := initial_unique (DeductionModel_initial B) (ProofModel_initial B).

Lemma curry_howard_square
  : ExprTyModelIso.1 ∘ (DeductionExprModelIso B).1
    ≈ (CurryHowardModelIso B).1 ∘ DeductionProofModelIso.1.
Proof. apply initial_arrow_eq. exact (DeductionModel_initial B). Qed.

Lemma chl_triangle
  : (HowardLambekModelIso B).1 ∘
      (ExprTyModelIso.1 ∘ (DeductionExprModelIso B).1)
    ≈ (CHLModelIso B).1 ∘ DeductionProofModelIso.1.
Proof. apply initial_arrow_eq. exact (DeductionModel_initial B). Qed.

End Generators.
