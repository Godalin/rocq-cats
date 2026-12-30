From Stdlib Require Import
  List.
From Cats Require Import
  Logic.Context
  Logic.IPC.Semantics.
From Cats Require Export
  Logic.IPC.CCC.Substitution.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope logic_scope.

(** * Inclusion into Full IPC

    Translate the grammar and each deduction rule. The position
    of an assumption distinguishes repeated formulas. *)

(** * 嵌入完整 IPC

    逐个翻译联结词和自然演绎规则。按假设的位置区分重复的公式。 *)

Section Inclusion.
Context {V : Type}.

Fixpoint embed_formula (A : Formula V)
  : IPC.Core.Formula V
  := match A with
     | atom x => IPC.Core.atom x
     | truth => IPC.Core.truth
     | conjF B C => IPC.Core.conjF (embed_formula B) (embed_formula C)
     | implF B C => IPC.Core.implF (embed_formula B) (embed_formula C)
     end.

Definition embed_context (Γ : list (Formula V))
  := List.map embed_formula Γ.

Definition embed_hyp (Γ : list (Formula V))
  : ∀ A, Hyp Γ A → Hyp (embed_context Γ) (embed_formula A).
Proof.
  induction Γ as [|B Γ ih]; intros A x.
  - destruct x.
  - destruct x as [e|x].
    + destruct e. exact (inl here).
    + exact (inr (ih A x)).
Defined.

Definition embed_deriv {Γ A} (p : @Deriv V Γ A)
  : IPC.Core.Deriv (embed_context Γ) (embed_formula A).
Proof.
  induction p.
  - exact (IPC.Core.hyp (embed_hyp Γ A h)).
  - exact IPC.Core.truth_i.
  - exact (IPC.Core.and_i IHp1 IHp2).
  - exact (IPC.Core.and_l IHp).
  - exact (IPC.Core.and_r IHp).
  - exact (IPC.Core.imp_i IHp).
  - exact (IPC.Core.imp_e IHp1 IHp2).
Defined.

(** Inclusion commutes with simultaneous substitution when
    the two assignments agree on each original position.
    At an implication the new position maps to itself. *)

(** 当两份代换在每个原假设位置上一致时，嵌入与同时代换交换。
    在蕴涵引入处，新位置映到自身。 *)

Lemma embed_rename {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (r : ∀ T, Hyp Γ T → Hyp Δ T)
      (s : ∀ T, Hyp (embed_context Γ) T → Hyp (embed_context Δ) T),
    (∀ T x, embed_hyp Δ T (r T x) = s _ (embed_hyp Γ T x)) →
    embed_deriv (rename r p) = Deduction.rename s (embed_deriv p).
Proof.
  induction p; intros Δ r s k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2]; try exact k.
  intros T [u|x].
  - destruct u. reflexivity.
  - cbn. rewrite k. reflexivity.
Qed.

Lemma embed_substitute {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (r : Assignment Γ Δ)
      (s : ∀ T, Hyp (embed_context Γ) T →
        IPC.Core.Deriv (embed_context Δ) T),
    (∀ T x, embed_deriv (r T x) = s _ (embed_hyp Γ T x)) →
    embed_deriv (substitute r p)
      = Deduction.substitute s (embed_deriv p).
Proof.
  induction p; intros Δ r s k; cbn; f_equal;
    first [apply k|apply IHp|apply IHp1|apply IHp2]; try exact k.
  intros T [u|x].
  - destruct u. reflexivity.
  - cbn. rewrite <- k.
    exact (embed_rename (r T x) (A :: Δ) (λ _ y, inr y)
      (λ _ y, inr y) (λ _ _, eq_refl)).
Qed.

Lemma embed_cut {Γ A B} (p : @ProofArrow V A B)
    (q : Γ ⊢ᵢ A)
  : embed_deriv (proof_cut p q)
    = Deduction.cut (embed_deriv q) (embed_deriv p).
Proof.
  unfold proof_cut, cut. apply (embed_substitute p Γ (singleton q)).
  intros T [u|[]]. destruct u. reflexivity.
Qed.

End Inclusion.

(** ** The Context Model

    Worlds are finite contexts ordered by inclusion of
    assumptions. An atom holds precisely when it has a proof
    in the fragment. Implication is tested by adjoining its
    antecedent as the newest assumption. *)

(** ** 上下文模型

    世界是按假设包含关系排序的有限上下文。原子成立当且仅当
    它在片段内有证明。把前件作为最新假设加入即可检验蕴涵。 *)

Section ContextModel.
Context {V : Type}.

Definition ContextPoset
  : Poset.
Proof.
  refine (@PosetOfRelation (list (Formula V)) context_incl _).
  split.
  - exact (λ _ _ x, x).
  - exact (λ _ _ _ f g A x, g A (f A x)).
Defined.

Definition context_valuation (x : V)
  : UpperSet ContextPoset.
Proof.
  refine (MakeUpperSet ContextPoset (λ Γ, Γ ⊢ᵢ atom x) _).
  constructor. intros Γ Δ r p. exact (rename r p).
Defined.

Definition context_truth (A : Formula V)
  : ∀ Γ, (Γ ⊢ᵢ A) ↔ kripke context_valuation (embed_formula A) Γ.
Proof.
  induction A as [x| |A i B j|A i B j]; intro Γ.
  - split; exact (λ p, p).
  - split; [exact (λ _, tt)|exact (λ _, truth_i)].
  - split.
    + intro p. exact (fst (i Γ) (and_l p), fst (j Γ) (and_r p)).
    + intros [p q]. exact (and_i (snd (i Γ) p) (snd (j Γ) q)).
  - split.
    + intros p Δ r h.
      exact (fst (j Δ) (imp_e (rename r p) (snd (i Δ) h))).
    + intro h. apply imp_i, (snd (j (A :: Γ))).
      exact (h (A :: Γ) (λ _ x, inr x) (fst (i _) newest)).
Defined.

Definition context_premises (Γ : list (Formula V))
  : ∀ A, Hyp (embed_context Γ) A → kripke context_valuation A Γ.
Proof.
  induction Γ as [|B Γ ih]; intros A x.
  - destruct x.
  - destruct x as [e|x].
    + destruct e. exact (fst (context_truth B _) newest).
    + exact (kripke_persistent context_valuation A Γ (B :: Γ)
        (λ _ y, inr y) (ih A x)).
Defined.

(** Soundness in this particular model recovers a proof of
    the sequent. The resulting tree may differ from the input. *)

(** 这个模型中的可靠性给出原相继式在片段内的证明。
    所得推导树可以与输入不同。 *)

Definition reflect_consequence {Γ : list (Formula V)} {A}
    (h : embed_context Γ ⊨[KripkeSemantics V] embed_formula A)
  : Γ ⊢ᵢ A
  := snd (context_truth A Γ)
       (h ((ContextPoset : Preorder); (context_valuation, Γ))
          (context_premises Γ)).

Definition ipc_conservative (Γ : list (Formula V)) (A : Formula V)
  : (Γ ⊢ᵢ A) ↔ IPC.Core.Deriv (embed_context Γ) (embed_formula A)
  := (embed_deriv, λ p, reflect_consequence
       (kripke_semantics_sound _ _ p)).

End ContextModel.
