From Cats Require Export
  CHL.Theory.Comparison
  CHL.Theory.Correspondence.
From Cats Require Import
  CHL.Simple.Initial
  Cat.Core
  Cat.CCC.Core
  Cat.CCC.Model
  Cat.CCC.Category
  Cat.CCC.Functor
  Cat.Functor.Core
  Cat.Natural
  Cat.Terminal.

(** * The Presentation with Only Type Generators

    Remove both primitive operations and primitive equations.
    The model comparison then has no rule obligations. *)

(** * 只有类型生成元的呈现

    同时去掉原始运算和原始方程。
    此时模型比较无需验证任何原始规则。 *)

Section Generators.
Universes b e l.
Context (B : Type@{b}).

Definition BareTheory
  : LambdaTheory@{b b e}
  := MakeLambdaTheory
    (MakeSignature B {|primitive _ _ := Empty_set|})
    {|equation _ _ _ _ := Empty_set|}.

Let T := ExprCCC BareTheory : CCC@{b b e l l}.

Definition ExprModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel T (Build_HasGenInterp B T ty_base).

Definition ExprModelMap (M : CCCModel@{b l b b e} B)
  : Hom[CCCModelCat B] ExprModel M.
Proof.
  pose (F := ExprInterpretCCCF (T := BareTheory) (C := M)
    (gen M) (λ _ _ c, match c with end)
    (λ _ _ _ _ h, match h with end)).
  exact (CCCModelMapOfIso (X := ExprModel) (Y := M)
    F (λ _, iso_refl)).
Defined.

Definition ExprModel_initial
  : @is_initial (CCCModelCat B) ExprModel.
Proof.
  intro M. exists (ExprModelMap M). split; [exact I |].
  intros F _. change (CCCModelMapEq F (ExprModelMap M)).
  symmetry.
  unshelve eexists.
  - refine (ExprComparisonIso (T := BareTheory) (C := M)
      F (gen M) (gen_iso F) (λ _ _ c, match c with end)
      _ (λ _ _ _ _ h, match h with end)).
    intros X Y c. destruct c.
  - intro x. apply comp_id_r.
Defined.

(** The back translation uses the proof trees of the presented
    deductive system. Its comparison fixes the atomic codes. *)

(** 反向翻译使用演绎系统呈现的证明树。比较固定原子编码。 *)

Definition DeductionModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel (DeductionCCC (DeductionOf BareTheory))
    (Build_HasGenInterp B (DeductionCCC (DeductionOf BareTheory))
      ty_base).

Definition DeductionExprModelIso
  : DeductionModel ≅[CCCModelCat B] ExprModel.
Proof.
  pose (i := LambdaDeductionCCCIso BareTheory
    : DeductionModel ≅[CCCCat] ExprModel).
  exists (CCCModelMapOfIso (X := DeductionModel) (Y := ExprModel)
    i.1 (λ _, iso_refl)).
  exists (CCCModelMapOfIso (X := ExprModel) (Y := DeductionModel)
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
  := initial_iso ExprModel_initial (iso_symm DeductionExprModelIso).

(** Identify the two new presentations with the derivations
    and terms of the fixed-generator correspondence. *)

(** 将两种新呈现分别与固定生成元对应中的推导和项联系起来。 *)

Definition ExprTyModelIso
  : ExprModel ≅[CCCModelCat B] TyModel B
  := initial_unique ExprModel_initial (TyModel_initial B).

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
