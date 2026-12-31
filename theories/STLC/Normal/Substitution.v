From Cats Require Export
  STLC.NbE.Normalization.
From Cats Require Import
  STLC.Category
  STLC.TermPresheaf.Core
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Presheaf.Core
  Cat.Isomorphism.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_ren_scope.

(** * Long Normal Forms under Substitution

    Substituting a lambda for the head of a neutral
    application can create a redex. Embed the normal form,
    substitute, then normalize again. *)

(** * 代换下的长正规形

    在中性应用的头部代入抽象会产生新的红式。
    先嵌入正规形，代换后再正规化。 *)

Section NormalAction.
Context {B : Type} {A : Ty B} {Γ Δ : Ctx B}.

Definition nf_action (σ : Sub Δ Γ) (n : Nf Γ A)
  : Nf Δ A
  := nf (subst (embed_nf n) σ).

Lemma nf_action_normalize (σ : Sub Δ Γ) (t : Tm Γ A)
  : nf_action σ (nf t) = nf (subst t σ).
Proof.
  symmetry. exact (nf_tm_eq (tm_eq_subst (nf_sound t) _ σ)).
Qed.

Lemma nf_action_rename (ρ : Ren Δ Γ) (n : Nf Γ A)
  : nf_action (RenSub ρ) n = n⟨ρ⟩nf.
Proof.
  unfold nf_action. rewrite subst_ren, nf_rename, nf_embed_nf.
  reflexivity.
Qed.

End NormalAction.

(** ** Normal Forms on All Context Maps

    Structural equality of chosen representatives gives
    the presheaf laws. Its restriction acts by renaming. *)

(** ** 全部上下文映射上的正规形

    所选代表的结构相等给出预层定律。限制到重命名后，
    作用即为通常的正规形重命名。 *)

Section NormalForms.
Universes b e l.
Context {B : Type@{b}} (A : Ty B).
Let C := CtxCat@{b e l} B.

#[program]
Definition NfSubstitutionPsh
  : Fct (C^op) SetCat@{b e _ l}
  := MakeFct
    {|fobj Γ := NfS@{b e} Γ A
    ; fmap _ _ σ := MakeFunS_resp {|resp_func := nf_action σ|}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros n m h. destruct h. reflexivity. Qed.
Next Obligation.
  intros σ τ h n. exact (nf_tm_eq (subst_tm_ext _ _ σ τ h)).
Qed.
Next Obligation.
  intro n. unfold nf_action. rewrite subst_id. apply nf_embed_nf.
Qed.
Next Obligation.
  intro n. symmetry.
  transitivity (nf (subst (subst (embed_nf n) g) f)).
  - apply nf_action_normalize.
  - rewrite subst_comp. reflexivity.
Qed.

(** Normalization commutes with this action. Its inverse
    embeds long trees into the term setoid, keeping the
    bound for map laws separate from term equality. *)

(** 正规化与此作用交换。逆向将长正规树嵌入项广集，
    保持映射定律与项相等的宇宙界相互独立。 *)

#[program]
Definition NormalizeSubN
  : (TmSubstitutionPsh A : Fct (C^op) SetCat@{b e _ l})
    ⇒ NfSubstitutionPsh
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func := nf|}|}
    {|nat_naturality := _|}.
Next Obligation. intros t u h. exact (nf_tm_eq h). Qed.
Next Obligation. intro t. symmetry. apply nf_action_normalize. Qed.

Definition term_normal_iso
  : TmSubstitutionPsh A ≅[Psh C] NfSubstitutionPsh.
Proof.
  exists NormalizeSubN. apply nat_iso_is_iso. intro Γ.
  unshelve eexists (MakeFunS_resp {|resp_func := embed_nf|}).
  { intros n m h. destruct h. reflexivity. }
  split.
  - intro t. apply tm_eq_sym, nf_sound.
  - intro n. apply nf_embed_nf.
Defined.

Definition arrow_normal_iso
  : @ℎ2F C (∅ ▻ A) ≅[Psh C] NfSubstitutionPsh
  := iso_trans (iso_symm (term_representation_iso A))
    term_normal_iso.

(** The restricted action agrees with the original presheaf.
    The comparison and its inverse leave every normal tree intact. *)

(** 限制后的作用与原预层一致。比较及其逆都保持每棵正规树。 *)

#[program]
Definition NfRestrictionN@{r +}
  : (NfSubstitutionPsh ∘F
      (RenamingToContextF@{b r e l _ _ _ _ _ _} B)^opF)
    ⇒ (NfPsh A : Fct ((RenamingCat B : Cat@{b b r l l})^op)
      SetCat@{b e _ l})
  := MakeNat {|nt Γ := id_resp|} {|nat_naturality := _|}.
Next Obligation. intro n. apply nf_action_rename. Qed.

Definition nf_restriction_iso@{r +}
  : (NfSubstitutionPsh ∘F
      (RenamingToContextF@{b r e l _ _ _ _ _ _} B)^opF)
    ≅N (NfPsh A : Fct ((RenamingCat B : Cat@{b b r l l})^op)
      SetCat@{b e _ l}).
Proof.
  exists NfRestrictionN. intro Γ. exists id_resp.
  split; intro n; reflexivity.
Defined.

(** Normalization itself agrees with the old algorithm
    after restriction, down to the chosen representatives. *)

(** 限制后，正规化与原算法一致，连选出的代表也相同。 *)

Lemma NormalizeSubN_restrict {Γ : Ctx B} (t : Tm Γ A)
  : NfRestrictionN Γ (NormalizeSubN Γ t)
    = NormalizeN A Γ (TermRenamingRestrictionN A Γ t).
Proof. reflexivity. Qed.

End NormalForms.

(** * Equality of Simultaneous Substitutions

    Compare the long forms at every variable position. *)

(** * 同时代换的相等

    在每个变量位置比较长正规形。 *)

Section Decisions.
Universes b e.
Context {B : Type@{b}} {Γ : Ctx B}.

Definition sub_tm_eq_nf {Δ : Ctx B} (σ τ : Sub Γ Δ)
  : SubTmEq@{b e _} σ τ ↔ ∀ X x, nf (σ X x) = nf (τ X x)
  := (λ h X x, nf_tm_eq (h X x),
      λ h X x, nf_eq_tm_eq _ _ (h X x)).

Context (d : ∀ x y : B, Decision (x = y)).

Definition sub_tm_eq_decision {Δ : Ctx B}
  : ∀ σ τ : Sub Γ Δ, Decision (SubTmEq@{b e _} σ τ).
Proof.
  induction Δ as [|Δ i X]; intros σ τ.
  - left. intros U x. destruct x.
  - destruct (tm_eq_decision d (σ X 𝟘) (τ X 𝟘))
      as [u|n].
    + destruct (i (λ U x, σ U (↑v x)) (λ U x, τ U (↑v x)))
        as [v|n].
      * left. intros U x. destruct x as [x|x].
        -- exact (v U x).
        -- destruct x. exact u.
      * right. exact (λ h, n (λ U x, h U (↑v x))).
    + right. exact (λ h, n (h X 𝟘)).
Defined.

End Decisions.
