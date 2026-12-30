From Cats Require Import
  CHL.Simple.Initial
  CHL.Simple.Lambek
  STLC.Category
  STLC.Set
  STLC.TermPresheaf
  Cat.Core
  Cat.Terminal
  Cat.Functor.Core
  Cat.Natural
  Cat.CatCat
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.CCC.Model
  Cat.Equivalence.Core
  Cat.Presheaf.Core.
From Cats.Set.Category Require Import
  Core
  Hom.
From Cats Require
  Logic.IPC.CCC.Universal.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope cat_scope.
#[local]
Open Scope hom_scope.

(** * Comparing Independently Generated Models

    The objects of the logic model are formulas. The type
    model uses types, and the context model uses finite
    contexts. The comparison fixes every atom up to the
    specified generator isomorphism. *)

(** * 比较独立生成的模型

    逻辑模型以公式为对象，类型模型以类型为对象，上下文模型
    以有限上下文为对象。比较在指定的生成元同构意义下保持
    每个原子。 *)

Section Comparison.
Universes b e l.
Context (B : Type@{b}).
Let L := IPC.CCC.Universal.ProofModel B : CCCModel@{b l b b e} B.
Let T := TyModel B : CCCModel@{b l b b e} B.
Let C := CtxModel B : CCCModel@{b l b b e} B.

Definition IPCTypeModelIso
  : L ≅[CCCModelCat B] T
  := initial_unique (IPC.CCC.Universal.ProofModel_initial B)
       (TyModel_initial B).

Definition IPCContextModelIso
  : L ≅[CCCModelCat B] C
  := iso_trans IPCTypeModelIso (HowardLambekModelIso B).

(** Taking the route through certified full IPC trees gives
    the same model map, including the comparison on atoms. *)

(** 经过带片段见证的完整 IPC 推导树得到同一个模型映射，
    包括原子上的比较。 *)

Definition IPCProofModelIso
  : L ≅[CCCModelCat B] ProofModel B
  := initial_unique (IPC.CCC.Universal.ProofModel_initial B)
       (ProofModel_initial B).

Lemma IPCContextModelIso_forward
  : IPCContextModelIso.1
    ≈ (CHLModelIso B).1 ∘ IPCProofModelIso.1.
Proof.
  apply initial_arrow_eq. apply IPC.CCC.Universal.ProofModel_initial.
Qed.

Lemma IPCContextModelIso_inverse
  : IPCContextModelIso.2.1
    ≈ IPCProofModelIso.2.1 ∘ (CHLModelIso B).2.1.
Proof. apply initial_arrow_eq. apply CtxModel_initial. Qed.

Definition IPCContextCCCIso
  : L ≅[CCCCat] C
  := (fmap (CCCModelForgetF B) IPCContextModelIso.1;
      fct_is_iso (CCCModelForgetF B)
        IPCContextModelIso.1 IPCContextModelIso.2).

Definition IPCContextCatIso
  : L ≅[CatCat] C
  := (fmap CCCForgetF IPCContextCCCIso.1;
      fct_is_iso CCCForgetF IPCContextCCCIso.1 IPCContextCCCIso.2).

End Comparison.

(** ** Open Proofs under Substitution

    Pull the representable proof presheaf back to term
    contexts. Full faithfulness compares the homs, and the
    singleton representation turns substitutions into terms. *)

(** ** 代换作用下的开放证明

    沿上下文到公式的函子拉回可表的证明预层。
    全忠实性比较态射集，单变量可表性将代换转为项。 *)

Section OpenProofs.
Universes b e l.
Context {B : Type@{b}}.
Let L := IPC.CCC.Category.ProofCCC B : CCC@{b b e l l}.
Let C := CtxCat@{b e l} B.
Let E : L ≅[CatCat] C := IPCContextCatIso B.
Let F : Fct C L := E.2.1.

Definition IPCProofPsh (A : Ty B)
  : Fct (C^op) SetCat@{b e _ l}
  := ℎ2F (F (∅ ▻ A)) ∘F F^opF.

#[program]
Definition IPCProofN (A : Ty B)
  : @ℎ2F C (∅ ▻ A) ⇒ IPCProofPsh A
  := MakeNat {|nt Γ := fmap_resp F (X := Γ) (Y := ∅ ▻ A)|}
       {|nat_naturality := _|}.
Next Obligation.
  intro p. exact (fmap_comp (IsFct := isFct F) (X := Y) (Y := X)
    (Z := ∅ ▻ A) p f).
Qed.

Definition IPCProofPshIso (A : Ty B)
  : TmSubstitutionPsh A ≅[Psh C] IPCProofPsh A.
Proof.
  refine (iso_trans (term_representation_iso A)
    (IPCProofN A; nat_iso_is_iso (IPCProofN A) _)).
  intro Γ.
  exact (fst (fct_fully_faithful_iff_hom_iso F)
    (equivalence_inv_fully_faithful E) Γ (∅ ▻ A)).
Defined.

Definition IPCProofIso (Γ : Ctx B) (A : Ty B)
  : TmS Γ A ≅[SetCat] IPCProofPsh A Γ
  := ((IPCProofPshIso A).1 Γ;
      is_iso_nat_iso (IPCProofPshIso A).1 (IPCProofPshIso A).2 Γ).

End OpenProofs.
