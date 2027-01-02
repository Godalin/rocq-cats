From Cats Require Import
  Logic.IPC.Completeness
  Logic.IPC.Semantics.
From Cats Require Export
  Logic.IPC.CCC.Universal
  Logic.IPC.CCC.Conservativity
  Order.Reachability.Model.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Terminal
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model
  Cat.Isomorphism.

#[local]
Open Scope list_scope.
#[local]
Open Scope order_scope.

(** * The Free Implicative Meet-Semilattice

    Restrict the existing IPC Lindenbaum order to the image
    of fragment formulas. Comparisons can still use every IPC rule.
    The three retained operations close on these codes. *)

(** * 自由带蕴含交半格

    将已有 IPC 林登鲍姆代数的序限制在片段公式的像上。
    比较仍可使用全部 IPC 规则，保留的三种运算在编码上封闭。 *)

Section FragmentFormulas.
Universe b.
Context (B : Type@{b}).
Let H := Lindenbaum B : HeytingAlgebra@{b b b}.

Definition FragmentFormulaPoset
  : Poset
  := @PosetOfRelation (Formula B)
    (λ A U, embed_formula A ≤[H] embed_formula U)
    (pullback_preorder (@leq H _) embed_formula).

Definition FragmentFormulaPoset_HasMeet
  : HasMeet FragmentFormulaPoset
  := @Build_HasMeet FragmentFormulaPoset _ conjF
    (λ A U,
      let m := meet_universal (S := H)
        (embed_formula A) (embed_formula U) in
      (fst m, λ X, snd m (embed_formula X))).

Definition FragmentLindenbaum
  : ImpMeetSemilattice.
Proof.
  refine (ImpMeetSemilatticeOfMeetSemilattice
    (MeetSemilatticeOfPoset FragmentFormulaPoset
      FragmentFormulaPoset_HasMeet)
    {|top := truth; leq_top := _|}
    {|imply := implF; imply_universal := _|}).
  - exact (λ A, leq_top (S := H) (embed_formula A)).
  - exact (λ A U X, imply_universal (S := H)
      (embed_formula A) (embed_formula U) (embed_formula X)).
Defined.

Definition FragmentFormulaModel
  : ImpMeetModel B
  := MakeImpMeetModel FragmentLindenbaum
    (Build_HasValuation B FragmentLindenbaum atom).

End FragmentFormulas.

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

Definition principal_forcing (A : Formula B)
  : ∀ x : P, kripke principal_valuation (embed_formula A) x
      ↔ x ≤ formula_obj (C := ImpMeetCCC P) v A.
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
      transitivity (x ⊓ formula_obj (C := ImpMeetCCC P) v A).
      * apply leq_meet; [exact e | exact (fst (i y) p)].
      * exact (imply_leq h).
Defined.

End Principal.

(** ** Initiality by Interpretation

    For a chosen target, monotonicity follows from
    conservativity for one assumption. A morphism fixing
    atoms is determined pointwise by induction on formulas. *)

(** ** 由解释证明始性

    对选定目标，单前提的保守性给出单调性。按公式归纳可知，
    保持原子解释的态射逐点唯一确定。 *)

Section Interpretation.
Context {B : Type} (P : ImpMeetModel B).
Let v := valuation (ImpMeetModel_hasValuation P).

Let value := formula_obj (C := ImpMeetCCC P) v.

Definition value_monotone
  : is_monotone (FragmentLindenbaum B) P value.
Proof.
  intros A U h.
  exact (proof_map (C := ImpMeetCCC P) v
    (snd (ipc_conservative (A :: nil) U) h)).
Defined.

Definition FragmentFormulaMap
  : Hom[ImpMeetModelCat B] (FragmentFormulaModel B) P
  := ImpMeetMapOfMonotone (P := FragmentFormulaModel B) (Q := P)
    value value_monotone (reflexivity _)
    (λ _ _, reflexivity _) (λ _ _, reflexivity _)
    (λ _, reflexivity _).

Lemma FragmentFormulaMap_unique
    (F : Hom[ImpMeetModelCat B] (FragmentFormulaModel B) P)
  : F ≈ FragmentFormulaMap.
Proof.
  apply (snd (imp_meet_map_eq F FragmentFormulaMap)).
  intro A. change (F A ≈S value A).
  induction A as [b| |A i U j|A i U j].
  - exact (imp_meet_map_gen F b).
  - exact (imp_meet_map_top F).
  - transitivity (F A ⊓ F U).
    + exact (imp_meet_map_meet F A U).
    + exact (meet_proper _ _ i _ _ j).
  - transitivity (F A ⇒ₕ F U).
    + exact (imp_meet_map_imply F A U).
    + exact (imply_proper _ _ i _ _ j).
Qed.

End Interpretation.

Definition FragmentFormulaModel_initial (B : Type)
  : @is_initial (ImpMeetModelCat B) (FragmentFormulaModel B).
Proof.
  intro P. exists (FragmentFormulaMap P).
  split; [exact I | intros F _; apply FragmentFormulaMap_unique].
Defined.

Definition free_model_comparison {B} {X : CCCModel B}
    (h : @is_initial (CCCModelCat B) X)
  : ReachModel X ≅[ImpMeetModelCat B] FragmentFormulaModel B
  := initial_unique (ReachModel_initial h)
    (FragmentFormulaModel_initial B).

(** ** Forgetting Proof Identity

    Inclusion preserves the proof tree. Conservativity gives a
    comparison in the other direction, up to mutual derivability. *)

(** ** 遗忘证明身份

    嵌入保留证明树。保守性给出反方向的比较，逆律按互推成立。 *)

Section Comparison.
Universes b e l.
Context (B : Type@{b}).
Let P := ProofModel B : CCCModel@{b l b b e} B.
Let L := FragmentFormulaModel B.
Let proof_initial : @is_initial (CCCModelCat B) P
  := ProofModel_initial B.

Definition ProofLindenbaumIso
  : ReachModel P ≅[ImpMeetModelCat B] L
  := free_model_comparison proof_initial.

Definition ProofFormulaIso
  : ReachModel P ≅[ImpMeetModelCat B] L.
Proof.
  exists (ImpMeetMapOfMonotone (P := ReachModel P) (Q := L)
    (λ x, x) (λ A U p, embed_deriv p) (reflexivity _)
    (λ _ _, reflexivity _) (λ _ _, reflexivity _)
    (λ _, reflexivity _)).
  exists (ImpMeetMapOfMonotone (P := L) (Q := ReachModel P)
    (λ x, x) (λ A U, snd (ipc_conservative (A :: nil) U))
    (reflexivity _) (λ _ _, reflexivity _)
    (λ _ _, reflexivity _) (λ _, reflexivity _)).
  split; apply (snd (imp_meet_map_eq _ _)); intro x; reflexivity.
Defined.

Lemma ProofLindenbaumIso_forward
  : ProofLindenbaumIso.1 ≈ ProofFormulaIso.1.
Proof.
  apply initial_arrow_eq.
  exact (ReachModel_initial proof_initial).
Qed.

Lemma ProofLindenbaumIso_inverse
  : ProofLindenbaumIso.2.1 ≈ ProofFormulaIso.2.1.
Proof.
  apply initial_arrow_eq. exact (FragmentFormulaModel_initial B).
Qed.

End Comparison.
