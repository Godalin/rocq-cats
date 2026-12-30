From Cats Require Export
  CHL.Simple.Universal.
From Cats Require Import
  CHL.Simple.Lambek
  CHL.Simple.Semantics
  STLC.Free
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

(** * Three Initial Models

    At one common size bound, fix the generators [B]. First
    interpret types recursively. The free CCC comparison
    extends exactly the isomorphisms supplied by a model map. *)

(** * 三个始模型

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

(** ** The Explicit Translations

    Proofs and types have the same atomic codes. A context
    interprets an atom by a singleton. *)

(** ** 显式翻译

    证明与类型使用相同的原子编码，上下文用单变量解释原子。 *)

Let P := ProofCat_CCC B : CCC@{b b e l l}.
Let C := CtxCat_CCC B : CCC@{b b e l l}.

Definition CtxModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel C
    (Build_HasGenInterp B C (λ x, ∅ ▻ ty_base x)).

Let ch : P ≅[CCCCat] T := CurryHowardIso B.
Let hl : T ≅[CCCCat] C := HowardLambekIso B.

Definition CurryHowardModelIso
  : ProofModel B ≅[CCCModelCat B] TyModel.
Proof.
  exists (CCCModelMapOfIso (X := ProofModel B) (Y := TyModel)
    ch.1 (λ _, iso_refl)).
  exists (CCCModelMapOfIso (X := TyModel) (Y := ProofModel B)
    ch.2.1 (λ _, iso_refl)).
  split.
  - exists (fst ch.2.2). intro x.
    change (id ∘ (fmap ch.2.1 (id[ty_base x]) ∘ id) ≈ id).
    rewrite comp_id_l, comp_id_r. apply fmap_id.
  - exists (snd ch.2.2). intro x.
    change (id ∘ (fmap ch.1 (id[ty_base x]) ∘ id) ≈ id).
    rewrite comp_id_l, comp_id_r. apply fmap_id.
Defined.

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

Definition CHLModelIso
  : ProofModel B ≅[CCCModelCat B] CtxModel
  := iso_trans CurryHowardModelIso HowardLambekModelIso.

(** ** Comparing the Two Constructions

    The proof and type models have separate initiality
    arguments. Only the context model uses transport. *)

(** ** 两种构造的比较

    证明模型与类型模型各自证明始性，仅上下文模型使用运输。 *)

Definition CurryHowardInitialIso
  : ProofModel B ≅[CCCModelCat B] TyModel
  := initial_unique (ProofModel_initial B) TyModel_initial.

Lemma CurryHowardInitialIso_forward
  : CurryHowardInitialIso.1 ≈ CurryHowardModelIso.1.
Proof. apply initial_arrow_eq. apply ProofModel_initial. Qed.

Lemma CurryHowardInitialIso_inverse
  : CurryHowardInitialIso.2.1 ≈ CurryHowardModelIso.2.1.
Proof. apply initial_arrow_eq. exact TyModel_initial. Qed.

Definition CtxModel_initial
  : @is_initial (CCCModelCat B) CtxModel
  := initial_iso TyModel_initial HowardLambekModelIso.

Definition CHLInitialIso
  : ProofModel B ≅[CCCModelCat B] CtxModel
  := initial_unique (ProofModel_initial B) CtxModel_initial.

Lemma CHLInitialIso_forward
  : CHLInitialIso.1 ≈ CHLModelIso.1.
Proof. apply initial_arrow_eq. apply ProofModel_initial. Qed.

Lemma CHLInitialIso_inverse
  : CHLInitialIso.2.1 ≈ CHLModelIso.2.1.
Proof. apply initial_arrow_eq. exact CtxModel_initial. Qed.

(** Forgetting the generators recovers both directions of
    [CurryHowardLambekIso], written with its two factors. *)

(** 忘掉生成元后恢复 [CurryHowardLambekIso] 的两个方向。
    这里将复合写作它的两个因子。 *)

Lemma CHLModelIso_forward
  : fmap (CCCModelForgetF B) CHLModelIso.1
    ≈ (iso_trans ch hl).1.
Proof. reflexivity. Qed.

Lemma CHLModelIso_inverse
  : fmap (CCCModelForgetF B) CHLModelIso.2.1
    ≈ (iso_trans ch hl).2.1.
Proof. reflexivity. Qed.

End Syntax.

(** ** Interpreting a Proof by Initiality

    Fix a target model. The universal arrow out of the proof
    model evaluates a single-premise derivation just as the
    rule-by-rule interpretation does in the identity environment. *)

(** ** 通过始性解释证明

    固定目标模型。从证明模型出发的泛映射对单前提证明的求值
    与在恒等环境中逐规则进行的解释一致。 *)

Section Interpret.
Universes b e l.
Context {B : Type@{b}} (M : CCCModel@{b l b b e} B).
Let P := ProofModel B : CCCModel@{b l b b e} B.

Lemma ProofModelMap_eval {A U : Ty B}
    (p : SimpleProof (∅ ▻ A) U)
  : proof_eval (gen M) p.2 _ (single_env (gen M) A)
    ≈ fmap (ProofModelMap M : CCCModelMap P M) (X := A) (Y := U) p.
Proof.
  reflexivity.
Qed.

End Interpret.
