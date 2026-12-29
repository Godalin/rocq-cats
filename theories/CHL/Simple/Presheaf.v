From Cats.CHL.Simple Require Import Equivalence.
From Cats.STLC Require Import
  Category
  TermPresheaf.
From Cats.Cat Require Import
  Functor.Core
  Natural
  Presheaf.Core.
From Cats.Set.Category Require Import
  Core
  Hom.

#[local]
Open Scope stlc_ctx_scope.

(** * Terms as Representable Presheaves

    Fix the base types. A term in context determines a
    substitution into a singleton context. The isomorphism in
    the presheaf category accounts for all contexts and all
    substitutions at once. *)

(** * 作为可表预层的项

    固定基本类型。上下文中的项确定一个到单变量上下文的代换。
    预层范畴中的同构同时涵盖所有上下文和所有代换。 *)

Section Representation.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.

(** Reverse the singleton representation. Its two arrows
    assign a term to the sole variable and read it back. *)

(** 反转单变量表示同构。两个方向分别给唯一变量赋项和读回该项。 *)

Definition term_representation_iso (A : Ty B)
  : TmSubstitutionPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A).
Proof.
  pose (i := singleton_term_nat_iso A).
  apply iso_symm. exact (i.1; nat_iso_is_iso i.1 i.2).
Defined.

(** Substitution in a proof uses the IPC derivations of the
    assigned terms. Decoding commutes with it on raw syntax. *)

(** 以赋值项对应的 IPC 推导代入证明。
    在原始语法上，解码就与该代换交换。 *)

Definition proof_action {Γ Δ : Ctx B} {A}
    (σ : Sub Δ Γ) (p : SimpleProof Γ A)
  : SimpleProof Δ A
  := proof_subst p (λ X x, encode (σ X x)).

Lemma decode_action {Γ Δ : Ctx B} {A}
    (σ : Sub Δ Γ) (p : SimpleProof Γ A)
  : decode (proof_action σ p) = subst (decode p) σ.
Proof.
  unfold proof_action. rewrite decode_subst.
  apply subst_ext. intros X x. apply decode_encode.
Qed.

(** The presheaf laws follow by reflection along decoding. *)

(** 通过解码反映等式，得到预层律。 *)

#[program]
Definition ProofPsh (A : Ty B)
  : Fct (C^op) SetCat@{b e _ l}
  := MakeFct
    {|fobj Γ := ProofS@{b e} Γ A
    ; fmap _ _ σ := MakeFunS_resp
      {|resp_func := proof_action σ|}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros p q h. apply reflect_eq. rewrite !decode_action.
  exact (tm_eq_subst (decode_eq h) _ σ).
Qed.
Next Obligation.
  intros σ τ h p. apply reflect_eq.
  change (TmEq (decode (proof_action σ p))
    (decode (proof_action τ p))).
  rewrite !decode_action.
  exact (subst_tm_ext _ _ σ τ h).
Qed.
Next Obligation.
  intro p. apply reflect_eq. rewrite decode_action.
  exact (tm_eq_of_eq (subst_id _)).
Qed.
Next Obligation.
  intro p. apply reflect_eq. rewrite !decode_action.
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
    {|nt Γ := decode_resp Γ A|}
    {|nat_naturality := _|}.
Next Obligation.
  intro p. exact (tm_eq_of_eq (decode_action f p)).
Qed.

Definition proof_term_psh_iso (A : Ty B)
  : ProofPsh A ≅[Psh C] TmSubstitutionPsh A.
Proof.
  exists (DecodeN A). apply nat_iso_is_iso.
  intro Γ. exact (proof_term_iso Γ A).2.
Defined.

(** A proof with arbitrary premises represents an arrow from
    their context to the singleton conclusion. *)

(** 任意前提下的证明对应从前提上下文到单个结论的态射。 *)

Definition proof_representation_iso (A : Ty B)
  : ProofPsh A ≅[Psh C] @ℎ2F C (∅ ▻ A)
  := iso_trans (proof_term_psh_iso A) (term_representation_iso A).

End Representation.
