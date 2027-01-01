From Cats Require Export
  Logic.IPC.Recursion
  Cat.CCC.Presentation.Recursion.
From Cats Require Import
  CHL.Simple.FullIPC.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_var_scope.

(** * Reading Programs as IPC Derivations

    Interpret a primitive by an admissible rule in every
    context. The translation acts on raw expressions. It
    makes no claim about equality of IPC derivation trees. *)

(** * 把程序读作 IPC 推导

    在每个上下文中以一条可容许规则解释原始运算。
    翻译作用于原始表达式，不要求等式两端给出相同的推导树。 *)

Section Derivations.
Context {S : Signature} {L : Formula S → Type}
  (rule : ∀ X Y : Ty S, primitive X Y → ∀ Γ,
    (Γ ⊢ₚ[L] formula_of_ty X) → (Γ ⊢ₚ[L] formula_of_ty Y)).

Fixpoint expr_deriv {X Y : Ty S} (e : Expr X Y)
    {Γ} (p : Γ ⊢ₚ[L] formula_of_ty X)
  : Γ ⊢ₚ[L] formula_of_ty Y.
Proof.
  destruct e as [X Y c|X|X Y Z e1 e2|X|X Y Z e1 e2|
    X Y|X Y|X Y Z e|X Y].
  - exact (rule _ _ c _ p).
  - exact p.
  - exact (expr_deriv _ _ e1 _ (expr_deriv _ _ e2 _ p)).
  - exact truth_i.
  - exact (and_i (expr_deriv _ _ e1 _ p) (expr_deriv _ _ e2 _ p)).
  - exact (and_l p).
  - exact (and_r p).
  - exact (imp_i (expr_deriv _ _ e _ (and_i (weaken p) newest))).
  - exact (imp_e (and_l p) (and_r p)).
Defined.

End Derivations.

Definition fix_primitive {B} (X Y : Ty B) (c : FixOp B X Y)
    (Γ : list (Formula B))
  : (Γ ⊢ₚ[FixAxiom] formula_of_ty X) →
    (Γ ⊢ₚ[FixAxiom] formula_of_ty Y).
Proof.
  destruct c. exact (imp_e (extra (fix_rule _))).
Defined.

(** The projection in the identity function leaves a
    conjunction detour in the resulting proof tree. *)

(** 恒等函数中的投影在所得的原始证明树里留下了合取绕路。 *)

Lemma fix_omega_deriv {B} (A : Ty B)
  : expr_deriv (S := FixSignature B) (L := FixAxiom)
      fix_primitive (fix_omega B A) (Γ := nil) truth_i
    = imp_e (extra (fix_rule (formula_of_ty A)))
        (imp_i (and_r (and_i truth_i newest))).
Proof. reflexivity. Qed.

(** A single world with no true atoms already rules out a
    closed term at an arbitrary atom in the pure calculus. *)

(** 在纯演算中，只需一个不满足任何原子命题的世界，
    就能排除任一原子类型的闭项。 *)

Definition no_atomic_term {B} (b : B)
  : ¬ Tm ∅ (ty_base b).
Proof.
  pose (u := MakeUpperSet UnitPoset (λ _, Empty_set)
    {|upper_closed := upper_const _ Empty_set|}).
  intro t. exact (kripke_sound (λ _ : B, u) (deriv_of_tm t) tt).
Defined.

Definition fix_not_stlc {B} (b : B)
  : ¬ Tm ∅ (ty_arr (ty_arr (ty_base b) (ty_base b)) (ty_base b))
  := λ t, no_atomic_term b (t · (ƛ (# 𝟘))).
