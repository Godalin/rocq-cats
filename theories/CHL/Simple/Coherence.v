From Cats Require Import
  CHL.Simple.Presheaf
  CHL.Simple.CurryHoward
  STLC.CCC
  STLC.Types.Category
  Cat.Core
  Cat.Isomorphism
  Cat.Functor.Core
  Cat.Natural
  Cat.CatCat
  Cat.Presheaf.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope stlc_ctx_scope.

(** * From One Premise to an Arbitrary Context

    For a proof of [A] in [Γ], replace its assumptions by the
    projections from the packed variable. Apply the CCC functor
    to the resulting single-premise proof and precompose with
    packing. Naturality along unpacking gives the same map as
    the presheaf representation. *)

(** * 从单前提到任意上下文

    给定 [Γ] 中 [A] 的证明，以打包变量的各投影代替其假设。
    对所得单前提证明应用笛卡尔闭函子，再预合成打包代换。
    沿拆包代换的自然性说明此映射与预层表示一致。 *)

Section OpenProofs.
Universes b e l.
Context {B : Type@{b}} (A : Ty B).
Let C := CtxCat@{b e l} B.
Let R : ProofPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
  := proof_representation_iso A.

(** The index equations identify the singleton endpoints.
    The arrow itself comes from the syntactic CCC functor. *)

(** 指标等式给出单变量上下文两端的识别。
    态射本身由语法上的笛卡尔闭函子给出。 *)

Definition singleton_arrow {X : Ty B}
    (p : ProofArrow (to_formula X) (to_formula A))
  : Hom[C] (∅ ▻ X) (∅ ▻ A)
  := reindex (λ U V, Sub (∅ ▻ U) (∅ ▻ V))
       (eq_sym (type_roundtrip X)) (eq_sym (type_roundtrip A))
       (fmap (CurryHowardLambekIso B).1
         (X := to_formula X) (Y := to_formula A) p).

Lemma singleton_arrow_coherence {X : Ty B}
    (p : ProofArrow (to_formula X) (to_formula A))
  : singleton_arrow p = R.1 (∅ ▻ X) p.
Proof.
  change (reindex (λ U V, Sub (∅ ▻ U) (∅ ▻ V))
    (eq_sym (type_roundtrip X)) (eq_sym (type_roundtrip A))
    (sub_extend sub_empty (to_term p))
    = sub_extend sub_empty (read_term (Γ := ∅ ▻ X) (A := A) p)).
  unfold read_term. cbn [to_context to_premises context_roundtrip].
  generalize (to_term p). cbn [to_context].
  destruct (type_roundtrip X), (type_roundtrip A). reflexivity.
Qed.

Definition open_arrow {Γ : Ctx B}
    (p : Deriv (to_premises Γ) (to_formula A))
  : Hom[C] Γ (∅ ▻ A)
  := singleton_arrow (X := CtxTy Γ)
       (proof_action (ctx_unpack_sub Γ) p)
       ∘ (ctx_pack_iso Γ).1.

Lemma open_arrow_coherence {Γ : Ctx B}
    (p : Deriv (to_premises Γ) (to_formula A))
  : open_arrow p ≈ R.1 Γ p.
Proof.
  pose (i := ctx_pack_iso Γ : Γ ≅[C] (∅ ▻ CtxTy Γ)).
  unfold open_arrow. rewrite singleton_arrow_coherence.
  transitivity ((R.1 Γ p ∘ i.2.1) ∘ i.1).
  - apply comp_proper; [|reflexivity].
    exact (nat_naturality R.1 (X := Γ) (Y := ∅ ▻ CtxTy Γ)
      i.2.1 p).
  - rewrite comp_assoc. etransitivity; [|apply comp_id_r].
    apply comp_proper; [reflexivity|exact (fst i.2.2)].
Qed.

(** Assemble the open translation into a natural isomorphism
    using the same inverse as the presheaf representation. *)

(** 沿用预层表示的逆，把开放证明的翻译组装为自然同构。 *)

#[program]
Definition OpenArrowN
  : (ProofPsh A : Fct (C^op) SetCat@{b e _ l})
    ⇒ @ℎ2F C (∅ ▻ A)
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func := open_arrow|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros p q h.
  transitivity (R.1 Γ p); [apply open_arrow_coherence |].
  transitivity (R.1 Γ q); [|symmetry; apply open_arrow_coherence].
  exact (func_proper (R.1 Γ) p q h).
Qed.
Next Obligation.
  intro p.
  transitivity (R.1 Y (proof_action f p)).
  - apply open_arrow_coherence.
  - transitivity (R.1 X p ∘ f).
    + exact (nat_naturality R.1 f p).
    + exact (@comp_proper C Y X (∅ ▻ A) _ _
        (symmetry (open_arrow_coherence p)) f f (reflexivity f)).
Qed.

Lemma OpenArrowN_coherence
  : OpenArrowN ≈N R.1.
Proof. intros Γ p. exact (open_arrow_coherence p). Qed.

Definition OpenArrowN_is_iso
  : @is_iso (Psh C) (ProofPsh A) (@ℎ2F C (∅ ▻ A)) OpenArrowN.
Proof.
  refine (is_iso_equiv _ R.2). symmetry.
  exact OpenArrowN_coherence.
Defined.

End OpenProofs.
