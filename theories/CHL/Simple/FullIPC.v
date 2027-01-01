From Cats Require Export
  Logic.IPC.Core
  STLC.Syntax.
From Cats Require
  Logic.IPC.CCC.Inclusion
  CHL.Simple.Core.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope stlc_ctx_scope.

(** * Embedding Simple Types and Terms in Full IPC

    Simple types select the fragment of IPC with truth,
    conjunction and implication. The translation preserves
    variable positions even when two premises coincide. *)

(** * 将简单类型和项嵌入完整 IPC

    简单类型选出 IPC 中由真、合取和蕴含组成的片段。
    即便两个前提相同，翻译也保留变量的位置。 *)

Section Fragment.
Context {V : Type}.

(** Read a simple type as a formula over the same labels. *)

(** 将简单类型读作同一组标签上的公式。 *)

Definition formula_of_ty (A : Ty V)
  := Inclusion.embed_formula (Simple.Core.to_formula A).

(** Reading back fails exactly at falsity or disjunction,
    including occurrences under other connectives. *)

(** 反向读取恰在遇到假或析取时失败，
    包括它们出现在其他联结词内部的情形。 *)

Fixpoint read_ty (A : Formula V)
  : option (Ty V)
  := match A with
     | atom p => Some (ty_base p)
     | ⊤ᵢ => Some ty_unit
     | ⊥ᵢ | _ ∨ᵢ _ => None
     | B ∧ᵢ C =>
         match read_ty B, read_ty C with
         | Some X, Some Y => Some (ty_prod X Y)
         | _, _ => None
         end
     | B ⇒ᵢ C =>
         match read_ty B, read_ty C with
         | Some X, Some Y => Some (ty_arr X Y)
         | _, _ => None
         end
     end.

Lemma read_ty_formula_of_ty (A : Ty V)
  : read_ty (formula_of_ty A) = Some A.
Proof.
  unfold formula_of_ty. induction A as [p| |A i B j|A i B j]; cbn;
    try rewrite i, j; reflexivity.
Qed.

Lemma formula_of_ty_read_ty (A : Formula V)
  : ∀ X, read_ty A = Some X → formula_of_ty X = A.
Proof.
  unfold formula_of_ty.
  induction A as [p| | |A i B j|A i B j|A i B j];
    cbn; intros X h; try discriminate.
  1,2: inversion h; reflexivity.
  all: destruct (read_ty A) as [Y|], (read_ty B) as [Z|];
    try discriminate.
  all: inversion h; cbn; rewrite (i Y eq_refl), (j Z eq_refl);
    reflexivity.
Qed.

(** Context extension puts the newest assumption at the head.
    The left summand of [Hyp] corresponds to the right summand
    of [Var]. *)

(** 上下文扩张把最新前提放到表头。
    [Hyp] 的左支对应 [Var] 的右支。 *)

Definition premises_of_ctx (Γ : Ctx V)
  := Inclusion.embed_context (Simple.Core.to_premises Γ).

Definition hyp_of_var {Γ : Ctx V} {A : Ty V} (x : Var Γ A)
  : Hyp (premises_of_ctx Γ) (formula_of_ty A)
  := Inclusion.embed_hyp _ _ (Simple.Core.to_hyp x).

(** Enter full IPC through the inclusion of the fragment. *)

(** 沿片段的嵌入进入完整 IPC。 *)

Definition deriv_of_tm {Γ : Ctx V} {A : Ty V} (t : Tm Γ A)
  : premises_of_ctx Γ ⊢ᵢ formula_of_ty A
  := Inclusion.embed_deriv (Simple.Core.to_proof t).

End Fragment.
