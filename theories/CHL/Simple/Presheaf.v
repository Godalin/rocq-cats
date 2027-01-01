From Cats Require Export
  CHL.Simple.CurryHoward.
From Cats Require Import
  STLC.Category
  STLC.CCC
  STLC.TermPresheaf.Core
  STLC.TypeCategory
  Cat.Core
  Cat.CatCat
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Category
  Cat.Equivalence.Core
  Cat.Isomorphism
  Cat.Functor.Core
  Cat.Natural
  Cat.Presheaf.Core.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope imp_meet_scope.

(** * IPC Proofs over Term Contexts

    Reindex only the endpoints of the sequent. The proofs,
    simultaneous substitution and equations are those of IPC. *)

(** * 项上下文上的 IPC 证明

    仅转换相继式两端的指标。证明、同时代换和等式均沿用 IPC。 *)

Section Contexts.
Universes b e.
Context {B : Type@{b}}.

(** Turn a substitution into an assignment by looking up each
    hypothesis in order, including repeated assumptions. *)

(** 依次查询每个假设，把项代换变成证明赋值，保留重复假设的位置。 *)

Definition to_assignment {Γ Δ : Ctx B} (σ : Sub Δ Γ)
  : Assignment (to_premises Γ) (to_premises Δ).
Proof.
  induction Γ as [|Γ ih A]; intros T x.
  - destruct x.
  - destruct x as [u|x].
    + destruct u. exact (to_proof (σ A var_zero)).
    + exact (ih (λ U y, σ U (inl y)) T x).
Defined.

Lemma to_assignment_hyp {Γ Δ : Ctx B} (σ : Sub Δ Γ)
  : ∀ T x, to_proof (σ T x) = to_assignment σ _ (to_hyp x).
Proof.
  induction Γ as [|Γ ih A]; intros T x.
  - destruct x.
  - destruct x as [x|u].
    + exact (ih (λ U y, σ U (inl y)) T x).
    + destruct u. reflexivity.
Qed.

Definition proof_action {Γ Δ : Ctx B} {A : Ty B}
    (σ : Sub Δ Γ) (p : to_premises Γ ⊢ᵢ to_formula A)
  : to_premises Δ ⊢ᵢ to_formula A
  := substitute (to_assignment σ) p.

Lemma read_term_action {Γ Δ : Ctx B} {A : Ty B}
    (σ : Sub Δ Γ) (p : to_premises Γ ⊢ᵢ to_formula A)
  : read_term (proof_action σ p) = subst (read_term p) σ.
Proof.
  rewrite <- (read_term_to_proof (subst _ _)).
  rewrite (to_proof_subst _ Δ σ _ (to_assignment_hyp σ)).
  rewrite to_proof_read_term. reflexivity.
Qed.

End Contexts.

(** ** The Presheaf Isomorphism

    The componentwise inverse translates terms back to proofs.
    Naturality is the raw substitution equation above. *)

(** ** 预层同构

    逐分量的逆把项译回证明。自然性来自上述原始代换等式。 *)

Section Representation.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.

#[program]
Definition ProofPsh (A : Ty B)
  : Fct (C^op) SetCat@{b e _ l}
  := MakeFct
    {|fobj Γ := ProofS@{b e _} B (to_premises Γ) (to_formula A)
    ; fmap _ _ σ := MakeFunS_resp
      {|resp_func := proof_action σ|}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros p q h. apply pe_sub; [exact h|].
  intros T x. apply pe_refl.
Qed.
Next Obligation.
  intros σ τ h p. apply read_term_reflect.
  change (TmEq (read_term (proof_action σ p))
    (read_term (proof_action τ p))).
  rewrite !read_term_action.
  exact (subst_tm_ext _ _ σ τ h).
Qed.
Next Obligation.
  intro p. apply read_term_reflect. rewrite read_term_action.
  exact (tm_eq_of_eq (subst_id _)).
Qed.
Next Obligation.
  intro p. apply read_term_reflect.
  change (TmEq (read_term (proof_action (sub_comp g f) p))
    (read_term (proof_action f (proof_action g p)))).
  rewrite !read_term_action.
  apply tm_eq_of_eq. symmetry. apply subst_comp.
Qed.

(** Decoding is natural in the whole context, with the
    componentwise inverse given by proof translation. *)

(** 解码关于整个上下文自然，逐分量的逆由证明翻译给出。 *)

#[program]
Definition DecodeN (A : Ty B)
  : (ProofPsh A : Fct (C^op) SetCat@{b e _ l})
    ⇒ TmSubstitutionPsh A
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func := read_term|}|}
    {|nat_naturality := _|}.
Next Obligation. intros p q h. exact (read_term_eq h). Qed.
Next Obligation.
  intro p. exact (tm_eq_of_eq (read_term_action f p)).
Qed.

Definition proof_term_psh_iso (A : Ty B)
  : ProofPsh A ≅[Psh C] TmSubstitutionPsh A.
Proof.
  exists (DecodeN A). apply nat_iso_is_iso.
  intro Γ. unshelve refine (MakeFunS_resp
    {|resp_func := @to_proof B Γ A; resp_proper := _|}; _).
  - intros t u h. exact (to_proof_eq h).
  - split.
    + intro p. exact (pe_tree (to_proof_read_term p)).
    + intro t. exact (tm_eq_of_eq (read_term_to_proof t)).
Defined.

(** A proof with arbitrary premises represents an arrow from
    their context to the singleton conclusion. *)

(** 任意前提下的证明对应从前提上下文到单个结论的态射。 *)

Definition proof_representation_iso (A : Ty B)
  : ProofPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
  := iso_trans (proof_term_psh_iso A) (term_representation_iso A).

(** ** Pulling Back the Proof Hom Presheaf

    Pull the representable proof presheaf back to term
    contexts. Full faithfulness compares the homs, and the
    singleton representation turns substitutions into terms. *)

(** ** 拉回证明范畴的可表预层

    沿上下文到公式的函子拉回可表的证明预层。
    全忠实性比较态射集，单变量可表性将代换转为项。 *)

Let L := ProofCCC B : CCC@{b b e l l}.
Let E : L ≅[CatCat] C := IPCContextCatIso B.
Let F : Fct C L := E.2.1.

Definition IPCRepresentablePsh (A : Ty B)
  : Fct (C^op) SetCat@{b e _ l}
  := ℎ2F (F (∅ ▻ A)) ∘F F^opF.

#[program]
Definition IPCRepresentableN (A : Ty B)
  : @ℎ2F C (∅ ▻ A) ⇒ IPCRepresentablePsh A
  := MakeNat {|nt Γ := fmap_resp F (X := Γ) (Y := ∅ ▻ A)|}
       {|nat_naturality := _|}.
Next Obligation.
  intro p. exact (fmap_comp (IsFct := isFct F) (X := Y) (Y := X)
    (Z := ∅ ▻ A) p f).
Qed.

Definition IPCRepresentablePshIso (A : Ty B)
  : TmSubstitutionPsh A ≅[Psh C] IPCRepresentablePsh A.
Proof.
  refine (iso_trans (term_representation_iso A)
    (IPCRepresentableN A; nat_iso_is_iso (IPCRepresentableN A) _)).
  intro Γ.
  exact (fst (fct_fully_faithful_iff_hom_iso F)
    (equivalence_inv_fully_faithful E) Γ (∅ ▻ A)).
Defined.

Definition IPCRepresentableIso (Γ : Ctx B) (A : Ty B)
  : TmS Γ A ≅[SetCat] IPCRepresentablePsh A Γ
  := ((IPCRepresentablePshIso A).1 Γ;
      is_iso_nat_iso (IPCRepresentablePshIso A).1
        (IPCRepresentablePshIso A).2 Γ).

End Representation.

(** ** From One Premise to an Arbitrary Context

    For a proof of [A] in [Γ], replace its assumptions by the
    projections from the packed variable. Apply the CCC functor
    to the resulting single-premise proof and precompose with
    packing. Naturality along unpacking gives the same map as
    the presheaf representation. *)

(** ** 从单前提到任意上下文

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
