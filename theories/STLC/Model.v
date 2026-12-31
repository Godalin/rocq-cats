From Cats Require Export
  STLC.Free.
From Cats Require Import
  STLC.Types.Category
  STLC.CCC
  Cat.Equivalence.CCC
  Cat.Core
  Cat.Functor.Core
  Cat.Terminal
  Cat.Natural
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.CCC.Model.

#[local]
Open Scope stlc_ctx_scope.

(** * Types and Contexts as Cartesian Closed Categories

    Singleton inclusion and packing are quasi-inverses.
    Lift them with the chosen syntax operations on both sides. *)

(** * 作为笛卡尔闭范畴的类型与上下文

    单变量嵌入与上下文打包互为拟逆。
    沿用两边选定的语法运算将这对函子提升为同构。 *)

Definition HowardLambekIso@{b e l +} (B : Type@{b})
  : (TyCat_CCC B : CCC@{b b e l l})
    ≅[CCCCat] (CtxCat_CCC B : CCC@{b b e l l})
  := EquivalenceCCCIso (ContextCategoryEquivalence B).

(** * The Type and Context Models

    At one common size bound, fix the generators [B]. First
    interpret types recursively. The free CCC comparison
    extends exactly the isomorphisms supplied by a model map. *)

(** * 类型与上下文模型

    在共同的大小界内固定生成元 [B]。先递归解释类型。
    自由笛卡尔闭范畴的比较恰好扩张模型映射给出的生成元同构。 *)

Section Syntax.
Universes b e l.
Context (B : Type@{b}).
Let T := TyCat_CCC B : CCC@{b b e l l}.

Definition TyModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel T (Build_HasGenInterp B T ty_base).

(** The canonical interpretation acts by the target assignment
    itself on every generator. *)

(** 规范解释在每个生成元上直接按目标赋值作用。 *)

Definition TyModelMap (M : CCCModel@{b l b b e} B)
  : Hom[CCCModelCat B] TyModel M.
Proof.
  pose (I := gen M).
  pose (F := CCCFctOfIsCCCF (C := T) (D := M)
    (TypeInterpretF I) (TypeInterpretF_IsCCCF I)).
  exact (CCCModelMapOfIso (X := TyModel) (Y := M) F
    (λ _, iso_refl)).
Defined.

(** Uniqueness compares the entire interpretation functor,
    with the prescribed components on generators. *)

(** 唯一性比较整个解释函子，并保持在生成元处规定的分量。 *)

Definition TyModel_initial
  : @is_initial (CCCModelCat B) TyModel.
Proof.
  intro M. exists (TyModelMap M). split; [exact I |].
  intros F _. change (CCCModelMapEq F (TyModelMap M)).
  symmetry.
  destruct (@type_interpretation_universal B M F _
    (gen M) (gen_iso F)) as [α h].
  exists α. intro x.
  transitivity (α.1 (ty_base x)).
  - apply comp_id_r.
  - exact (this h x).
Defined.

Let C := CtxCat_CCC B : CCC@{b b e l l}.

Definition CtxModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel C
    (Build_HasGenInterp B C (λ x, ∅ ▻ ty_base x)).

Let hl : T ≅[CCCCat] C := HowardLambekIso B.

(** Packing a singleton introduces a terminal factor.
    Its comparison on a generator is the packing isomorphism,
    and both triangles reduce to unpacking after packing. *)

(** 打包单变量上下文会引入一个终对象因子。
    生成元比较取打包同构，两个三角形均归结为先打包再拆包。 *)

Definition HowardLambekModelIso
  : TyModel ≅[CCCModelCat B] CtxModel.
Proof.
  exists (CCCModelMapOfIso (X := TyModel) (Y := CtxModel)
    hl.1 (λ _, iso_refl)).
  exists (CCCModelMapOfIso (X := CtxModel) (Y := TyModel)
    hl.2.1 (λ x, ctx_pack_iso (∅ ▻ ty_base x))).
  split.
  - exists (fst hl.2.2). intro x.
    pose (i := ctx_pack_iso (∅ ▻ ty_base x)
      : ty_base x ≅[T] hl.2.1 (∅ ▻ ty_base x)).
    change (i.2.1 ∘ (fmap hl.2.1 (id[∅ ▻ ty_base x]) ∘ i.1)
      ≈ id).
    refine (transitivity _ (fst i.2.2)).
    apply comp_proper; [reflexivity |].
    etransitivity; [|apply comp_id_l].
    apply comp_proper; [apply fmap_id | reflexivity].
  - exists (snd hl.2.2). intro x.
    pose (i := ctx_pack_iso (∅ ▻ ty_base x)).
    change (i.2.1 ∘ (i.1 ∘ id) ≈ id).
    rewrite comp_id_r. exact (fst i.2.2).
Defined.

Definition CtxModel_initial
  : @is_initial (CCCModelCat B) CtxModel
  := initial_iso TyModel_initial HowardLambekModelIso.

End Syntax.
