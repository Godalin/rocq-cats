From Cats Require Export
  CHL.Simple.FullIPC
  CHL.Simple.Translation
  STLC.Inhabitation.
From Cats Require Import
  CHL.Simple.Semantics
  STLC.TermPresheaf.Core
  Logic.IPC.CCC.Lindenbaum
  Logic.IPC.Countermodel
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Isomorphism.

#[local]
Open Scope order_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope logic_scope.

(** * From Kripke Consequence to Inhabitation

    The principal valuation tests a formula at a lower bound.
    Translate its value along the type round trip to use
    that test for each declaration of a term context. *)

(** * 从克里普克后承到可居留性

    主上集赋值在下界处检验公式。沿类型的往返等式搬移
    公式的值，即可逐个检验项上下文中的声明。 *)

Section Principal.
Context {B : Type} {P : ImpMeetSemilattice} (v : B → P).

Definition principal_type (A : Ty B)
  : ∀ x : P, kripke (principal_valuation v) (formula_of_ty A) x
      ↔ x ≤ ty_value v A.
Proof.
  intro x.
  pose proof (principal_forcing v (to_formula A) x) as h.
  rewrite formula_obj_type, <- type_roundtrip in h. exact h.
Defined.

Definition principal_premises (Γ : Ctx B)
  : ∀ (x : P), x ≤ ctx_value v Γ →
      ∀ A, Hyp (premises_of_ctx Γ) A →
        kripke (principal_valuation v) A x.
Proof.
  induction Γ as [|Γ i U]; intros x h A a.
  - destruct a.
  - destruct a as [a|a].
    + destruct a. apply (snd (principal_type U x)).
      exact (transitivity h (meet_leq_r _ _)).
    + exact (i x (transitivity h (meet_leq_l _ _)) A a).
Defined.

End Principal.

(** ** Consequence in Finite Contexts

    The principal model at the value of the whole context
    recovers the desired bound from Kripke consequence.
    This does not require decidable equality of atoms. *)

(** ** 有限上下文的后承

    在主上集模型中取整个上下文的值为世界，即可从克里普克
    后承读出所需的不等式。无需原子相等可判定。 *)

Section Consequence.
Context {B : Type} (Γ : Ctx B) (A : Ty B).

Definition bound_of_kripke
    (h : premises_of_ctx Γ ⊨[KripkeSemantics B] formula_of_ty A)
  : imp_meet_valid Γ A.
Proof.
  intros P v.
  pose (x := ctx_value v Γ).
  apply (fst (principal_type v A x)).
  exact (h (P^od; (principal_valuation v, x))
    (principal_premises v Γ x (reflexivity x))).
Defined.

(** An unrestricted IPC proof may detour through other
    connectives. Recover a term for its sequent without
    claiming that its proof tree belongs to the fragment. *)

(** 任意 IPC 证明可绕经其他联结词。为其相继式恢复一个项，
    不声称原证明树就在片段内。 *)

Definition term_of_tree
    (p : IPC.Core.Deriv (premises_of_ctx Γ) (formula_of_ty A))
  : Tm Γ A
  := read_term (Γ := Γ) (A := A)
       (snd (Conservativity.ipc_conservative
         (to_premises Γ) (to_formula A)) p).

Definition proof_valid_iff
  : IPC.CCC.Core.Deriv (to_premises Γ) (to_formula A)
    ↔ imp_meet_valid Γ A
  := (λ p, fst (term_valid_iff Γ A) (read_term p),
      λ h, to_proof (snd (term_valid_iff Γ A) h)).

Definition arrow_valid_iff
  : Hom[CtxCat B] Γ (∅ ▻ A) ↔ imp_meet_valid Γ A.
Proof.
  pose (i := term_representation_iso A).
  split.
  - intro f. exact (fst (term_valid_iff Γ A) (i.2.1 Γ f)).
  - intro h. exact (i.1 Γ (snd (term_valid_iff Γ A) h)).
Defined.

Definition term_kripke_iff
  : Tm Γ A ↔ (premises_of_ctx Γ ⊨[KripkeSemantics B] formula_of_ty A)
  := (λ t, kripke_semantics_sound _ _ (deriv_of_tm t),
      λ h, snd (term_valid_iff Γ A) (bound_of_kripke h)).

Definition term_topological_iff
  : Tm Γ A ↔ (premises_of_ctx Γ ⊨[TopSemantics B] formula_of_ty A)
  := (λ t, topological_sound _ _ (deriv_of_tm t),
      λ h, snd term_kripke_iff
        (translation_incl (KripkeToTop B) _ _ h)).

Definition term_heyting_iff
  : Tm Γ A ↔ valid (premises_of_ctx Γ) (formula_of_ty A)
  := (λ t, fst (deriv_iff_valid _ _) (deriv_of_tm t),
      λ h, term_of_tree (completeness h)).

End Consequence.

(** ** Finite Countermodels

    Only the search step needs decidable equality of labels.
    Reuse the IPC finite model property, reading a term only
    on the successful branch. *)

(** ** 有限反模型

    只有搜索步骤需要标签相等可判定。复用 IPC 的有限模型性质，
    只在成功分支上读出项。 *)

Section Search.
Context {B : Type} (d : ∀ p q : B, Decision (p = q))
  (Γ : Ctx B) (A : Ty B).

Definition term_or_countermodel
  : Tm Γ A ∨ (∃ m, is_countermodel (FiniteKripkeSemantics B)
      m (premises_of_ctx Γ) (formula_of_ty A)).
Proof.
  destruct (finite_model_property d (premises_of_ctx Γ)
    (formula_of_ty A)) as [p|c].
  - left. exact (term_of_tree Γ A p).
  - right. exact c.
Defined.

(** Discard the model only when a refutation suffices. *)

(** 只需反驳时才忘掉模型。 *)

Definition tm_inhabitation_decision
  : Decision (Tm Γ A).
Proof.
  destruct term_or_countermodel as [t|[m c]].
  - left. exact t.
  - right. intro t.
    exact (countermodel_refutes finite_kripke_sound c
      (deriv_of_tm t)).
Defined.

Definition term_finite_kripke_iff
  : Tm Γ A ↔ (premises_of_ctx Γ ⊨[FiniteKripkeSemantics B]
      formula_of_ty A).
Proof.
  split.
  - intro t. exact (finite_kripke_sound _ _ (deriv_of_tm t)).
  - intro h. exact (term_of_tree Γ A
      (finite_kripke_complete d _ _ h)).
Defined.

End Search.
