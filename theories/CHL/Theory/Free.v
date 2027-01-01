From Cats Require Export
  Cat.CCC.Presentation.Free
  CHL.Theory.Correspondence.
From Cats Require Import
  CHL.Simple.CurryHoward
  Logic.IPC.CCC.Universal
  STLC.Model
  Cat.Core
  Cat.CCC.Core
  Cat.CCC.Model
  Cat.CCC.Category
  Cat.CCC.Functor
  Cat.Functor.Core
  Cat.Natural
  Cat.Terminal.

(** * Comparing Bare Presentations

    The empty signature and the empty equational extension
    leave only the generators. Compare their initial models. *)

(** * 比较无附加规则的呈现

    空运算签名与空方程扩张只留下生成元。这里比较它们的始模型。 *)

Section Generators.
Universes b e l.
Context (B : Type@{b}).

(** The back translation uses the proof trees of the presented
    deductive system. Its comparison fixes the atomic codes. *)

(** 反向翻译使用演绎系统呈现的证明树。比较固定原子编码。 *)

Definition DeductionModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel (DeductionCCC (DeductionOf (BareTheory B)))
    (Build_HasGenInterp B (DeductionCCC (DeductionOf (BareTheory B)))
      ty_base).

Definition DeductionExprModelIso
  : DeductionModel ≅[CCCModelCat B] (ExprModel B).
Proof.
  pose (i := LambdaDeductionCCCIso (BareTheory B)
    : DeductionModel ≅[CCCCat] (ExprModel B)).
  exists (CCCModelMapOfIso (X := DeductionModel) (Y := ExprModel B)
    i.1 (λ _, iso_refl)).
  exists (CCCModelMapOfIso (X := ExprModel B) (Y := DeductionModel)
    i.2.1 (λ _, iso_refl)).
  split.
  - exists (fst i.2.2). intro x.
    change (id ∘ (fmap i.2.1 (id[ty_base x]) ∘ id) ≈ id).
    rewrite comp_id_l, comp_id_r. apply fmap_id.
  - exists (snd i.2.2). intro x.
    change (id ∘ (fmap i.1 (id[ty_base x]) ∘ id) ≈ id).
    rewrite comp_id_l, comp_id_r. apply fmap_id.
Defined.

Definition DeductionModel_initial
  : @is_initial (CCCModelCat B) DeductionModel
  := initial_iso (ExprModel_initial B) (iso_symm DeductionExprModelIso).

(** Identify the two new presentations with the derivations
    and terms of the fixed-generator correspondence. *)

(** 将两种新呈现分别与固定生成元对应中的推导和项联系起来。 *)

Definition ExprTyModelIso
  : (ExprModel B : CCCModel@{b l b b e} B)
    ≅[CCCModelCat B] TyModel B
  := initial_unique (ExprModel_initial B) (TyModel_initial B).

Definition DeductionProofModelIso
  : DeductionModel ≅[CCCModelCat B] ProofModel B
  := initial_unique DeductionModel_initial (ProofModel_initial B).

Lemma curry_howard_square
  : ExprTyModelIso.1 ∘ DeductionExprModelIso.1
    ≈ (CurryHowardModelIso B).1 ∘ DeductionProofModelIso.1.
Proof. apply initial_arrow_eq. exact DeductionModel_initial. Qed.

Lemma chl_triangle
  : (HowardLambekModelIso B).1 ∘
      (ExprTyModelIso.1 ∘ DeductionExprModelIso.1)
    ≈ (CHLModelIso B).1 ∘ DeductionProofModelIso.1.
Proof. apply initial_arrow_eq. exact DeductionModel_initial. Qed.

End Generators.
