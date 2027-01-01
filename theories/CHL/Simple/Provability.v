From Cats Require Export
  CHL.Simple.Core
  CHL.Simple.Presheaf
  Order.Reachability.CCC.
From Cats Require
  Logic.IPC.CCC.Conservativity.
From Cats Require Import
  STLC.Comparison
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Isomorphism
  Logic.IPC.Countermodel.

#[local]
Open Scope order_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope logic_scope.

(** * Provability in the Simple Fragment

    Use the existing recursive interpretation in the thin
    CCC of an implicative meet-semilattice. The empty
    context denotes top and extension takes a meet. *)

(** * 简单片段的可证性

    在带蕴含交半格的薄笛卡尔闭范畴中复用已有的递归解释。
    空上下文解释为顶元，扩张上下文取交。 *)

Section Validity.
Context {B : Type} {P : ImpMeetSemilattice} (v : B → P).

Definition ty_value (A : Ty B)
  : P
  := TyI (C := ImpMeetCCC P) v A.

Definition ctx_value (Γ : Ctx B)
  : P
  := CtxI (C := ImpMeetCCC P) v Γ.

Definition term_sound {Γ A} (t : @Tm B Γ A)
  : ctx_value Γ ≤ ty_value A
  := tm_interp (C := ImpMeetCCC P) v t.

End Validity.

(** ** Reading an Inhabitant

    Evaluate in the reachability order of the free CCC.
    The comparison along the reflection unit turns the
    inequality into an actual substitution. *)

(** ** 读回可居留见证

    在自由笛卡尔闭范畴的可达偏序中求值。沿反射单位的比较
    将不等式变成具体代换。 *)

Section Readback.
Universes b e l.
Context {B : Type@{b}}.
Let T := TyCat_CCC B : CCC@{b b e l l}.
Let P := ReachImpMeet T.
Let D := ImpMeetCCC P.
Let β (x : B) : ty_base x ≅[D] ty_base x := iso_refl.

Definition term_of_bound {Γ : Ctx B} {A : Ty B}
    (h : ctx_value (P := P) ty_base Γ ≤ ty_value (P := P) ty_base A)
  : Tm Γ A.
Proof.
  pose (z := @context_compare B D (ReachUnit T) _ ty_base β Γ).
  pose (a := @type_compare B D (ReachUnit T) _ ty_base β A).
  pose (σ := a.1 ∘ h ∘ z.2.1).
  exact (subst (σ A var_zero) (ctx_pack_sub Γ)).
Defined.

End Readback.

Definition imp_meet_valid {B : Type} (Γ : Ctx B) (A : Ty B)
  := ∀ (P : ImpMeetSemilattice) (v : B → P),
       ctx_value v Γ ≤ ty_value v A.

Definition term_valid_iff {B : Type} (Γ : Ctx B) (A : Ty B)
  : Tm Γ A ↔ imp_meet_valid Γ A.
Proof.
  split.
  - exact (λ t P v, term_sound v t).
  - intro h. exact (term_of_bound (h (ReachImpMeet (TyCat_CCC B))
      ty_base)).
Defined.

(** ** Principal Kripke Valuations

    A world is a lower bound. Its successors are smaller
    bounds, so atomic forcing is persistent. Implication
    is tested at the meet with the antecedent. *)

(** ** 主上集克里普克赋值

    世界是下界，后继为更小的下界，故原子强迫具有持久性。
    在当前世界与前件的交处检验蕴含。 *)

Section Principal.
Context {B : Type} {P : ImpMeetSemilattice} (v : B → P).

Definition principal_valuation (b : B)
  : UpperSet P^od
  := PrincipalUpper (P := P^od) (v b).

Definition principal_forcing (A : Ty B)
  : ∀ x : P, kripke principal_valuation (formula_of_ty A) x
      ↔ x ≤ ty_value v A.
Proof.
  induction A as [b| |A i U j|A i U j]; intro x.
  - split; exact (λ h, h).
  - split; [intros _; apply leq_top | intros _; exact tt].
  - split.
    + intros [h k]. exact (leq_meet (fst (i x) h) (fst (j x) k)).
    + intro h. split.
      * apply (snd (i x)). exact (transitivity h (meet_leq_l _ _)).
      * apply (snd (j x)). exact (transitivity h (meet_leq_r _ _)).
  - split.
    + intro h. apply leq_imply.
      apply (fst (j _)). apply h.
      * exact (meet_leq_l _ _).
      * apply (snd (i _)). apply meet_leq_r.
    + intros h y e p. apply (snd (j y)).
      transitivity (x ⊓ ty_value v A).
      * apply leq_meet; [exact e | exact (fst (i y) p)].
      * exact (imply_leq h).
Defined.

Definition principal_premises (Γ : Ctx B)
  : ∀ (x : P), x ≤ ctx_value v Γ →
      ∀ A, Hyp (premises_of_ctx Γ) A →
        kripke principal_valuation A x.
Proof.
  induction Γ as [|Γ i U]; intros x h A a.
  - destruct a.
  - destruct a as [a|a].
    + destruct a. apply (snd (principal_forcing U x)).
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
  apply (fst (principal_forcing v A x)).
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
  pose (i := proof_representation_iso A).
  split.
  - intro f. exact (fst proof_valid_iff (i.2.1 Γ f)).
  - intro h. exact (i.1 Γ (snd proof_valid_iff h)).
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
