From Cats Require Export
  CHL.Simple.CurryHoward.
From Cats Require Import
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

(** * Certified Proofs as a Presentation of the Type Model

    The comparison fixes the generators. It transports
    initiality to the certified presentation. The intrinsic
    logic has its own initiality proof in [Logic.IPC.CCC]. *)

(** * 带证书证明作为类型模型的一种呈现

    比较固定生成元，并把始性运输到带证书的呈现。
    内在逻辑的独立始性证明见 [Logic.IPC.CCC]。 *)

Section Certified.
Universes b e l.
Context (B : Type@{b}).
Let P := CertifiedCCC B : CCC@{b b e l l}.
Let T := TyCat_CCC B : CCC@{b b e l l}.
Let C := CtxCat_CCC B : CCC@{b b e l l}.

Definition CertifiedModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel P (Build_HasGenInterp B P ty_base).

Let ch : P ≅[CCCCat] T := CurryHowardIso B.
Let hl : T ≅[CCCCat] C := HowardLambekIso B.

Definition CurryHowardModelIso
  : CertifiedModel ≅[CCCModelCat B] (TyModel B).
Proof.
  exists (CCCModelMapOfIso (X := CertifiedModel) (Y := TyModel B)
    ch.1 (λ _, iso_refl)).
  exists (CCCModelMapOfIso (X := TyModel B) (Y := CertifiedModel)
    ch.2.1 (λ _, iso_refl)).
  split.
  - exists (fst ch.2.2). intro x.
    change (id ∘ (fmap ch.2.1 (id[ty_base x]) ∘ id) ≈ id).
    rewrite comp_id_l, comp_id_r. apply fmap_id.
  - exists (snd ch.2.2). intro x.
    change (id ∘ (fmap ch.1 (id[ty_base x]) ∘ id) ≈ id).
    rewrite comp_id_l, comp_id_r. apply fmap_id.
Defined.

Definition CHLModelIso
  : CertifiedModel ≅[CCCModelCat B] (CtxModel B)
  := iso_trans CurryHowardModelIso (HowardLambekModelIso B).

Definition CertifiedModel_initial
  : @is_initial (CCCModelCat B) CertifiedModel
  := initial_iso (TyModel_initial B) (iso_symm CurryHowardModelIso).

End Certified.
