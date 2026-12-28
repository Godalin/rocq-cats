From Cats.Logic.IPC Require Export Heyting.

#[local]
Open Scope list_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.

(** * The Lindenbaum Algebra

    Order formulas by derivability from one assumption.
    Reflexivity is the newest assumption and transitivity is
    cut. The induced setoid identifies interderivable formulas
    while retaining their syntax as representatives. *)

(** * 林登鲍姆代数

    按单一假设下的可推导性给公式排序。最新假设给出自反性，
    切割规则给出传递性。所得广集以相互可推导为相等，
    保留公式本身作为代表元。 *)

Section Lindenbaum.
Context {V : Type} (L : Formula V → Type).

Definition entails_formula (A B : Formula V)
  := A :: nil ⊢ₚ[L] B.

Definition FormulaPoset
  : Poset.
Proof.
  refine (@PosetOfRelation _ entails_formula _).
  split.
  - exact (λ _, newest).
  - exact (λ _ _ _ d p, cut d p).
Defined.

Definition FormulaPoset_HasMeet
  : HasMeet FormulaPoset.
Proof.
  refine {|meet := conjF; meet_universal := _|}.
  intros A B. split.
  - split.
    + exact (and_l newest).
    + exact (and_r newest).
  - intros C p q. exact (and_i p q).
Defined.

Definition FormulaPoset_HasJoin
  : HasJoin FormulaPoset.
Proof.
  refine (JoinOfUniversal disjF _).
  intros A B. split.
  - split; [apply or_l|apply or_r]; exact newest.
  - intros C p q. exact (or_e newest (cut newest p) (cut newest q)).
Defined.

Definition FormulaLattice
  : BoundedLattice.
Proof.
  refine (BoundedLatticeOfLattice
    (LatticeOfPoset FormulaPoset FormulaPoset_HasMeet
      FormulaPoset_HasJoin)
    {|top := truth; leq_top := _|}
    (BottomOfLeast falsity _)).
  - exact (λ _, truth_i).
  - exact (λ _, false_e newest).
Defined.

(** Combining the two assumptions into a conjunction and
    projecting them back gives the implication adjunction. *)

(** 将两个假设合取，再投影回两个假设，得到蕴含的伴随。 *)

Definition FormulaLattice_HasImplication
  : HasImplication FormulaLattice.
Proof.
  refine {|imply := implF; imply_universal := _|}.
  intros A B C. split.
  - intro d. apply imp_i.
    exact (cut (and_i (weaken newest) newest) d).
  - intro d. exact (imp_e (cut (and_l newest) d) (and_r newest)).
Defined.

Definition LindenbaumOfAxioms
  : HeytingAlgebra
  := HeytingAlgebraOfBoundedLattice FormulaLattice
    FormulaLattice_HasImplication.

End Lindenbaum.

Definition Lindenbaum (V : Type)
  : HeytingAlgebra
  := LindenbaumOfAxioms (V := V) (λ _, Empty_set).

(** ** Interpretation Respects Mutual Derivability

    Every valuation gives a monotone map out of the
    Lindenbaum algebra by soundness for a single premise. *)

(** ** 解释保持互相可推导性

    由单假设下的可靠性，每个赋值都给出从林登鲍姆代数
    出发的单调映射。 *)

Section Valuation.
Context {V : Type} {K : HeytingAlgebra} (v : V → K).

Definition interpret_monotone {A B : Lindenbaum V} (d : A ≤ B)
  : interpret v A ≤ interpret v B.
Proof.
  transitivity (⊤ ⊓ interpret v A).
  - apply leq_meet; [apply leq_top|reflexivity].
  - exact (soundness v (Γ := A :: nil) (A := B) d).
Defined.

#[global]
Instance interpret_proper
  : Proper ([≈S] ==> [≈S]) (interpret v : Lindenbaum V → K).
Proof.
  intros A B [d e]. apply leq_antisym; apply interpret_monotone;
    assumption.
Qed.

End Valuation.

(** ** Algebraic Completeness

    In the canonical valuation each atom denotes itself.
    Evaluating a formula recovers it up to mutual derivability.
    The assumptions together prove their finite conjunction. *)

(** ** 代数完备性

    典范赋值把每个原子命题解释为自身。解释任意公式得到与它
    互相可推导的公式。上下文中的假设可以合起来证明其有限合取。 *)

Section Reflection.
Context {V : Type} (L : Formula V → Type).
Let H := LindenbaumOfAxioms L.
Let v : V → H := atom.

Definition interpret_atom (A : Formula V)
  : interpret v A ≈S (A : H).
Proof.
  induction A as [p| | |A i B j|A i B j|A i B j].
  - exact (newest, newest).
  - exact (newest, newest).
  - exact (newest, newest).
  - exact (meet_monotone (S := H) (fst i) (fst j),
      meet_monotone (S := H) (snd i) (snd j)).
  - exact (join_monotone (S := H) (fst i) (fst j),
      join_monotone (S := H) (snd i) (snd j)).
  - exact (imply_mono (S := H) (snd i) (fst j),
      imply_mono (S := H) (fst i) (snd j)).
Defined.

Definition premises_deriv (Γ : list (Formula V))
  : Γ ⊢ₚ[L] premises v Γ.
Proof.
  induction Γ as [|A Γ ih].
  - exact truth_i.
  - exact (and_i (weaken ih) (cut newest (snd (interpret_atom A)))).
Defined.

Definition reflect_deriv {Γ : list (Formula V)} {A}
    (h : satisfies v Γ A)
  : Γ ⊢ₚ[L] A
  := cut (cut (premises_deriv Γ) h) (fst (interpret_atom A)).

End Reflection.

(** For IPC the canonical algebra has no additional axioms. *)

(** 对 IPC 取没有附加公理的典范代数。 *)

Section Completeness.
Context {V : Type}.
Let H := Lindenbaum V.
Let v : V → H := atom.

Definition completeness {Γ : list (Formula V)} {A}
    (h : valid Γ A)
  : Γ ⊢ᵢ A
  := reflect_deriv (λ _, Empty_set) (h H v).

(** Finite-context completeness uses only one instance of
    validity, at the Lindenbaum algebra. *)

(** 有限上下文的完备性只需将有效性实例化到林登鲍姆代数。 *)

Definition deriv_iff_valid (Γ : list (Formula V)) (A : Formula V)
  : (Γ ⊢ᵢ A) ↔ valid Γ A
  := ((λ d K w, soundness w d), completeness).

End Completeness.
