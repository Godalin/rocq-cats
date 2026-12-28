From Cats.Logic.CPC Require Export Core.
From Cats.Logic.IPC Require Export Semantics.
From Cats.Data.Bool Require Import Order.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.

(** * Boolean Semantics

    In any Boolean algebra every instance of excluded middle
    evaluates to the greatest element. This is the only extra
    step needed in the Heyting soundness proof. *)

(** * 布尔语义

    在任意布尔代数中，排中律的每个实例都解释为最大元。
    在海廷可靠性证明上只需补充这一步。 *)

Definition boolean_deriv {V : Type} {B : BooleanAlgebra}
    (v : V → B) {Γ A} (p : Γ ⊢ᶜ A)
  : satisfies v Γ A.
Proof.
  refine (soundness_of_axioms v _ p). intros D [C].
  apply leq_of_equiv. symmetry.
  exact (boolean_excluded_middle (B := B) (interpret v C)).
Defined.

(** Mutual classical derivability gives a Boolean algebra
    because both double-negation rules hold in the syntax. *)

(** 经典互推给出的代数是布尔代数，因为语法中双重否定的
    引入与消去都成立。 *)

Definition ClassicalLindenbaum (V : Type)
  : BooleanAlgebra.
Proof.
  refine (BooleanAlgebraOfHeytingAlgebra
    (LindenbaumOfAxioms (@ClassicalAxiom V)) _).
  constructor. intro A. split.
  - exact (double_neg_elim newest).
  - exact (imp_i (imp_e newest (weaken newest))).
Defined.

(** A model designates a filter, exactly as in Heyting
    semantics. Neither theorem requires atom equality. *)

(** 与海廷语义一样，模型指定一个真值滤子。
    以下两条定理都不要求原子相等可判定。 *)

Definition BooleanSemantics (V : Type)
  : Semantics (Formula V)
  := SemanticsOfPredicate
    (λ (m : ∃ B : BooleanAlgebra, (V → B) * OrderFilter B) A,
      let '(B; (v, D)) := m in D (interpret (H := B) v A)).

Definition boolean_sound {V : Type}
  : is_sound (BooleanSemantics V) ClassicalDeriv.
Proof.
  intros Γ A p [B [v D]].
  exact (fst (satisfies_iff_filters (H := B) v Γ A)
    (boolean_deriv (B := B) v p) D).
Defined.

Definition boolean_complete {V : Type}
  : is_complete (BooleanSemantics V) ClassicalDeriv.
Proof.
  intros Γ A h. pose (B := ClassicalLindenbaum V).
  pose (v := atom : V → B).
  apply (reflect_deriv ClassicalAxiom).
  apply (snd (satisfies_iff_filters (H := B) v Γ A)).
  intro D. exact (h (B; (v, D))).
Defined.

(** ** Two Truth Values

    The two-element algebra gives an executable interpretation.
    The principal filter of true selects just true. *)

(** ** 二值解释

    二元布尔代数给出可执行的解释。由真生成的主滤子只选中真。 *)

Definition truth_value {V : Type} (v : V → bool) (A : Formula V)
  : bool
  := interpret (H := BoolAlgebra) v A.

Definition TruthSemantics (V : Type)
  : Semantics (Formula V)
  := SemanticsOfPredicate
    (λ (v : V → bool) A, bool_le true (truth_value v A)).

Definition TruthToBoolean (V : Type)
  : ModelTranslation (TruthSemantics V) (BooleanSemantics V).
Proof.
  unshelve refine (TranslationToPredicate _ _).
  - intro v. exact (BoolAlgebra;
      (v, PrincipalFilter (P := BoolAlgebra) true)).
  - intros v A. reflexivity.
Defined.

Definition truth_sound {V : Type}
  : is_sound (TruthSemantics V) ClassicalDeriv
  := translation_sound (TruthToBoolean V) boolean_sound.

(** ** Failure of the Disjunction Property

    Excluded middle is provable even for an atom whose two
    alternatives admit opposite countervaluations. *)

(** ** 析取性质失效

    对原子应用排中律得到可证的析取，
    但两个相反的赋值分别反驳它的两支。 *)

Definition classical_disjunction_failure {V : Type} (p : V)
  : (⊢ᶜ atom p ∨ᵢ ¬ᵢ atom p) ∧
    ¬ ((⊢ᶜ atom p) ∨ (⊢ᶜ ¬ᵢ atom p)).
Proof.
  split; [apply excluded_middle|]. intros [a|n].
  - exact (boolean_deriv (B := BoolAlgebra) (λ _, false) a).
  - exact (boolean_deriv (B := BoolAlgebra) (λ _, true) n).
Defined.
