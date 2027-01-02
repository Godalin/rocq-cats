From Cats Require Export
  CHL.Simple.Core
  STLC.Set
  Logic.IPC.CCC.Category.
From Cats Require Import
  Cat.Isomorphism.
From Cats.Set.Category Require Import
  Core.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_tm_scope.

(** * Raw Isomorphism at a Fixed Sequent

    Reindex the inverse once, at the outer judgment.
    Its injectivity follows from the round trip on terms. *)

(** * 固定相继式上的原始同构

    逆映射仅在最外层判断处搬移一次。
    项的往返等式保证逆映射为单射。 *)

Section Raw.
Universes b e.
Context {V : Type@{b}} (Γ : list (Formula V)) (A : Formula V).

Local Lemma reindex_inj {X Y : Type} (F : X → Y → Type)
    {G D U T} (g : G = D) (a : U = T) (x y : F G U)
  : reindex F g a x = reindex F g a y → x = y.
Proof. destruct g, a. exact (λ h, h). Qed.

Definition read_proof (t : Tm (to_context Γ) (to_type A))
  : Γ ⊢ᵢ A
  := reindex Deriv (eq_sym (premises_roundtrip Γ))
       (eq_sym (formula_roundtrip A)) (to_proof t).

Lemma read_proof_to_term (p : Γ ⊢ᵢ A)
  : read_proof (to_term p) = p.
Proof.
  unfold read_proof. rewrite proof_roundtrip.
  destruct (premises_roundtrip Γ), (formula_roundtrip A).
  reflexivity.
Qed.

Lemma to_term_read_proof (t : Tm (to_context Γ) (to_type A))
  : to_term (read_proof t) = t.
Proof.
  pose proof (read_proof_to_term (read_proof t)) as h.
  unfold read_proof in h.
  apply reindex_inj in h. apply (f_equal to_term) in h.
  rewrite !term_roundtrip in h. exact (reindex_inj _ _ _ _ _ h).
Qed.

Local Definition RawS (X : Type@{b})
  : SetC@{b e}
  := MakeSetC X
    {|set_equiv := eq
    ; set_equivalence := ltac:(split; red; intros; congruence)
    |}.

#[program]
Definition IPCRawIso
  : RawS (Γ ⊢ᵢ A) ≅[SetCat] RawS (Tm (to_context Γ) (to_type A))
  := (MakeFunS_resp {|resp_func := to_term|};
      (MakeFunS_resp {|resp_func := read_proof|}; _)).
Next Obligation. intros x y h. exact (f_equal to_term h). Qed.
Next Obligation. intros x y h. exact (f_equal read_proof h). Qed.
Next Obligation.
  split; [exact read_proof_to_term|exact to_term_read_proof].
Qed.

End Raw.

(** ** Structural Rules across the Translation

    Renamings and substitutions correspond pointwise at
    matching positions. This formulation includes weakening
    and one-variable substitution without any casts. *)

(** ** 翻译两侧的结构规则

    重命名和代换在相应位置逐点对应。这样既可处理弱化，
    也可处理单变量代换，无须搬移。 *)

Section Structural.
Context {V : Type}.

Lemma to_term_rename {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (r : ∀ T, Hyp Γ T → Hyp Δ T)
      (ρ : Ren (to_context Δ) (to_context Γ)),
    (∀ T x, to_var (r T x) = ρ _ (to_var x)) →
    to_term (rename r p) = Renaming.rename (to_term p) ρ.
Proof.
  induction p; intros Δ r ρ k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2]; try exact k.
  intros T [u|x].
  - destruct u. reflexivity.
  - exact (f_equal (@inl _ _) (k T x)).
Qed.

Lemma to_term_substitute {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (s : Assignment Γ Δ)
      (σ : Sub (to_context Δ) (to_context Γ)),
    (∀ T x, to_term (s T x) = σ _ (to_var x)) →
    to_term (substitute s p) = subst (to_term p) σ.
Proof.
  induction p; intros Δ s σ k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2]; try exact k.
  intros T [u|x].
  - destruct u. reflexivity.
  - change (to_term (weaken (B := A) (s T x))
      = Renaming.rename (σ _ (to_var x)) ren_weaken).
    rewrite <- k.
    exact (to_term_rename (s T x) (A :: Δ)
      (λ _ y, inr y) ren_weaken (λ _ _, eq_refl)).
Qed.

Lemma to_proof_rename {Γ A} (t : @Tm V Γ A)
  : ∀ Δ (ρ : Ren Δ Γ)
      (r : ∀ T, Hyp (to_premises Γ) T → Hyp (to_premises Δ) T),
    (∀ T x, to_hyp (ρ T x) = r _ (to_hyp x)) →
    to_proof (Renaming.rename t ρ) = rename r (to_proof t).
Proof.
  induction t; intros Δ ρ r k; cbn; f_equal;
    first [apply k|apply IHt|apply IHt1|apply IHt2]; try exact k.
  intros T [x|u].
  - exact (f_equal (@inr _ _) (k T x)).
  - destruct u. reflexivity.
Qed.

Lemma to_proof_subst {Γ A} (t : @Tm V Γ A)
  : ∀ Δ (σ : Sub Δ Γ)
      (s : Assignment (to_premises Γ) (to_premises Δ)),
    (∀ T x, to_proof (σ T x) = s _ (to_hyp x)) →
    to_proof (subst t σ) = substitute s (to_proof t).
Proof.
  induction t; intros Δ σ s k; cbn; f_equal;
    first [apply k|apply IHt|apply IHt1|apply IHt2]; try exact k.
  intros T [x|u].
  - change (to_proof (Renaming.rename (σ T x) ren_weaken)
      = weaken (B := to_formula A) (s _ (to_hyp x))).
    rewrite <- k.
    exact (to_proof_rename (σ T x) (Δ ▻ A)
      ren_weaken (λ _ y, inr y) (λ _ _, eq_refl)).
  - destruct u. reflexivity.
Qed.

End Structural.

(** ** The Equational Isomorphism

    Every position of a translated context comes from a
    hypothesis. Hence pointwise proof equations suffice for
    the simultaneous substitution rule. *)

(** ** 等式理论的同构

    翻译后上下文的每个位置都来自某个假设。因此逐个位置的证明
    等式足以处理同时代换规则。 *)

Section Equations.
Universes b e.
Context {V : Type@{b}}.

Definition to_sub {Γ Δ} (s : @Assignment V Γ Δ)
  : Sub (to_context Δ) (to_context Γ).
Proof.
  induction Γ as [|A Γ ih].
  - exact sub_empty.
  - exact (sub_extend (ih (λ T x, s T (inr x)))
      (to_term (s A (inl here)))).
Defined.

Lemma to_sub_var {Γ Δ} (s : @Assignment V Γ Δ)
  : ∀ T x, to_term (s T x) = to_sub s _ (to_var x).
Proof.
  induction Γ as [|A Γ ih]; intros T x.
  - destruct x.
  - destruct x as [u|x].
    + destruct u. reflexivity.
    + exact (ih (λ U y, s U (inr y)) T x).
Qed.

Lemma to_sub_eq {Γ Δ} (s t : @Assignment V Γ Δ)
    (h : ∀ T x, TmEq@{b e _} (to_term (s T x)) (to_term (t T x)))
  : SubTmEq@{b e _} (to_sub s) (to_sub t).
Proof.
  induction Γ as [|A Γ ih]; intros T x.
  - destruct x.
  - destruct x as [x|u].
    + exact (ih (λ U y, s U (inr y)) (λ U y, t U (inr y))
        (λ U y, h U (inr y)) T x).
    + destruct u. exact (h A (inl here)).
Qed.

Lemma to_term_eq {Γ A} {p q : @Deriv V Γ A}
    (h : ProofEq@{b e} p q)
  : TmEq@{b e _} (to_term p) (to_term q).
Proof.
  induction h.
  - apply tm_eq_refl.
  - exact (tm_eq_sym IHh).
  - exact (tm_eq_trans IHh1 IHh2).
  - rewrite (to_term_substitute p _ _ _ (to_sub_var s)),
      (to_term_substitute q _ _ _ (to_sub_var t)).
    refine (tm_eq_trans (tm_eq_subst IHh _ _) _).
    apply subst_tm_ext, to_sub_eq. assumption.
  - exact (tm_eq_unit_η (to_term p)).
  - exact (tm_eq_pair IHh1 IHh2).
  - exact (tm_eq_fst IHh).
  - exact (tm_eq_snd IHh).
  - exact (tm_eq_lam IHh).
  - exact (tm_eq_app IHh1 IHh2).
  - exact (tm_eq_product_β1 (to_term p) (to_term q)).
  - exact (tm_eq_product_β2 (to_term p) (to_term q)).
  - exact (tm_eq_product_η (to_term p)).
  - refine (tm_eq_trans (tm_eq_function_β (to_term p)
      (to_term q)) _).
    apply tm_eq_of_eq. symmetry.
    apply (to_term_substitute p Γ (plug q)).
    intros T [u|x]; [destruct u|]; reflexivity.
  - refine (tm_eq_trans _ (tm_eq_function_η (to_term p))).
    apply tm_eq_lam, tm_eq_app; [|apply tm_eq_refl].
    apply tm_eq_of_eq.
    exact (to_term_rename p (A :: Γ)
      (λ _ x, inr x) ren_weaken (λ _ _, eq_refl)).
Qed.

Lemma to_proof_eq {Γ A} {t u : @Tm V Γ A}
    (h : TmEq@{b e _} t u)
  : ProofEq@{b e} (to_proof t) (to_proof u).
Proof.
  induction h.
  - apply pe_refl.
  - exact (pe_sym IHh).
  - exact (pe_trans IHh1 IHh2).
  - exact (pe_and IHh1 IHh2).
  - exact (pe_left IHh).
  - exact (pe_right IHh).
  - exact (pe_intro IHh).
  - exact (pe_elim IHh1 IHh2).
  - exact (pe_truth (to_proof t)).
  - exact (pe_and_β1 (to_proof t) (to_proof u)).
  - exact (pe_and_β2 (to_proof t) (to_proof u)).
  - exact (pe_and_η (to_proof t)).
  - refine (pe_trans (pe_imp_β (to_proof t) (to_proof u)) _).
    apply pe_tree. symmetry. apply (to_proof_subst t Γ (sub_single u)).
    intros T [x|e]; [|destruct e]; reflexivity.
  - refine (pe_trans _ (pe_imp_η (to_proof t))).
    apply pe_intro, pe_elim; [|apply pe_refl].
    apply pe_tree.
    exact (to_proof_rename t (Γ ▻ A)
      ren_weaken (λ _ x, inr x) (λ _ _, eq_refl)).
Qed.

Lemma read_proof_eq (Γ : list (Formula V)) (A : Formula V)
    {t u : Tm (to_context Γ) (to_type A)}
    (h : TmEq@{b e _} t u)
  : ProofEq@{b e} (read_proof Γ A t) (read_proof Γ A u).
Proof.
  unfold read_proof.
  generalize (to_proof_eq h).
  generalize (to_proof t), (to_proof u).
  destruct (premises_roundtrip Γ), (formula_roundtrip A).
  exact (λ _ _ h, h).
Qed.

Lemma to_term_reflect {Γ A} {p q : @Deriv V Γ A}
    (h : TmEq@{b e _} (to_term p) (to_term q))
  : ProofEq@{b e} p q.
Proof.
  pose proof (read_proof_eq Γ A h) as k.
  rewrite !read_proof_to_term in k. exact k.
Qed.

(** The same raw maps now compare the specified equations. *)

(** 沿用原始语法之间的映射，比较两边指定的等式。 *)

#[program]
Definition IPCProofTermIso (Γ : list (Formula V)) (A : Formula V)
  : ProofS@{b e _} V Γ A ≅[SetCat@{b e _ _}]
    TmS@{b e} (to_context Γ) (to_type A)
  := (MakeFunS_resp {|resp_func := to_term|};
      (MakeFunS_resp {|resp_func := read_proof Γ A|}; _)).
Next Obligation. intros x y h. exact (to_term_eq h). Qed.
Next Obligation. intros x y h. exact (read_proof_eq Γ A h). Qed.
Next Obligation.
  split.
  - intro p. exact (pe_tree (read_proof_to_term Γ A p)).
  - intro t. exact (tm_eq_of_eq (to_term_read_proof Γ A t)).
Qed.

End Equations.

(** ** Reading Proofs at Fixed Term Indices

    Transport the translated term back to the original
    context and type. The inverse is [to_proof]. *)

(** ** 在给定项指标下读出证明

    把翻译后的项沿指标等式移回原上下文和类型。
    逆映射是 [to_proof]。 *)

Section TermIndices.
Universes b e.
Context {B : Type@{b}}.

Definition read_term {Γ : Ctx B} {A : Ty B}
    (p : to_premises Γ ⊢ᵢ to_formula A)
  : Tm Γ A
  := reindex Tm (eq_sym (context_roundtrip Γ))
       (eq_sym (type_roundtrip A)) (to_term p).

Lemma read_term_to_proof {Γ A} (t : @Tm B Γ A)
  : read_term (to_proof t) = t.
Proof.
  unfold read_term. rewrite term_roundtrip.
  destruct (context_roundtrip Γ), (type_roundtrip A).
  reflexivity.
Qed.

Lemma to_proof_read_term {Γ : Ctx B} {A : Ty B}
    (p : to_premises Γ ⊢ᵢ to_formula A)
  : to_proof (read_term p) = p.
Proof.
  pose proof (read_term_to_proof (read_term p)) as h.
  unfold read_term in h.
  apply reindex_inj in h. apply (f_equal to_proof) in h.
  rewrite !proof_roundtrip in h. exact (reindex_inj _ _ _ _ _ h).
Qed.

Lemma read_term_eq {Γ : Ctx B} {A : Ty B}
    {p q : to_premises Γ ⊢ᵢ to_formula A}
    (h : ProofEq@{b e} p q)
  : TmEq@{b e _} (read_term p) (read_term q).
Proof.
  unfold read_term. generalize (to_term_eq h).
  generalize (to_term p), (to_term q).
  destruct (context_roundtrip Γ), (type_roundtrip A).
  exact (λ _ _ h, h).
Qed.

Lemma read_term_reflect {Γ : Ctx B} {A : Ty B}
    {p q : to_premises Γ ⊢ᵢ to_formula A}
    (h : TmEq@{b e _} (read_term p) (read_term q))
  : ProofEq@{b e} p q.
Proof.
  pose proof (to_proof_eq h) as k.
  rewrite !to_proof_read_term in k. exact k.
Qed.

End TermIndices.
