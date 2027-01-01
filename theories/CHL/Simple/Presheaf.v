From Cats Require Export
  CHL.Simple.Translation.
From Cats Require Import
  STLC.Category
  STLC.TermPresheaf.Core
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

End Representation.
