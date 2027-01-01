From Stdlib Require Import
  List.
From Cats Require Import
  Logic.Context
  Logic.IPC.Semantics.
From Cats Require Export
  Logic.IPC.CCC.Inclusion.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope logic_scope.

(** * The Context Model

    Worlds are finite contexts ordered by inclusion of
    assumptions. An atom holds precisely when it has a proof
    in the fragment. Implication is tested by adjoining its
    antecedent as the newest assumption. *)

(** * 上下文模型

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
