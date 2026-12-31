From Cats Require Export
  Logic.IPC.Semantics.

#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.

(** * General Recursion and Provability

    Add the type of a fixed point operator at every formula.
    The collapse uses only its type, before any unfolding law. *)

(** * 一般递归与可证性

    为每个公式加入不动点算子的类型。
    可证性的退化只用到这个类型，无须展开律。 *)

Definition fix_formula {V} (A : Formula V)
  := (A ⇒ᵢ A) ⇒ᵢ A.

Inductive FixAxiom {V} : Formula V → Type :=
  | fix_rule (A : Formula V) : FixAxiom (fix_formula A).

Definition fix_deriv {V} (A : Formula V)
  : nil ⊢ₚ[FixAxiom] A
  := imp_e (extra (fix_rule A)) (imp_i newest).

Definition fix_false {V}
  : nil ⊢ₚ[@FixAxiom V] ⊥ᵢ
  := fix_deriv ⊥ᵢ.

(** ** Three Readings of the Same Obstruction

    The value of the schema at A is exactly the value of A.
    At falsity this forces the bounds to coincide. *)

(** ** 同一障碍的三种解释

    公理模式在 A 处的真值恰为 A 的真值。
    取假命题即迫使上下界相等。 *)

Lemma fix_value {H : HeytingAlgebra} (a : H)
  : ((a ⇒ₕ a) ⇒ₕ a) ≈S a.
Proof.
  apply leq_antisym.
  - refine (leq_trans _ _ _ _ (imply_eval (a ⇒ₕ a) a)).
    apply leq_meet; [reflexivity|].
    apply leq_imply. apply meet_leq_r.
  - apply leq_imply. apply meet_leq_l.
Qed.

Lemma fix_bounds {V} {H : HeytingAlgebra} (v : V → H)
    (h : ∀ A, ⊤ ≤ interpret v (fix_formula A))
  : (⊤ : H) ≈S ⊥.
Proof.
  apply leq_antisym; [|apply bottom_leq].
  exact (leq_trans _ _ _ (h ⊥ᵢ) (leq_of_equiv _ _ (fix_value ⊥))).
Qed.

Definition fix_no_point {V} {X : TopSpace} `{!HasBasis X}
    (v : V → OpenSet X) (x : X)
  : ¬ forces v x (fix_formula ⊥ᵢ)
  := λ h, forces_false v x
       (forces_apply v x _ _ h (forces_sound v (imp_i newest) x)).

Definition fix_no_world {V} {P : Preorder}
    (v : V → UpperSet P) (x : P)
  : ¬ kripke v (fix_formula ⊥ᵢ) x.
Proof.
  intro h. exact (h x (reflexivity x) (λ _ _ p, p)).
Defined.

Definition fix_not_ipc {V}
  : ¬ (⊢ᵢ fix_formula (@falsity V)).
Proof.
  pose (v := λ _ : V, PrincipalUpper (P := UnitPoset) tt).
  intro p. exact (fix_no_world v tt (kripke_sound v p tt)).
Defined.
