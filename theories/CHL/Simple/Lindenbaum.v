From Cats Require Export
  Order.Reachability.Model
  CHL.Simple.Provability
  CHL.Simple.Initial.
From Cats Require Import
  Logic.IPC.Completeness
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Terminal
  Cat.Isomorphism
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model.

#[local]
Open Scope order_scope.
#[local]
Open Scope stlc_ctx_scope.

(** * The Free Implicative Meet-Semilattice

    Restrict the existing IPC Lindenbaum order to the image
    of simple types. Comparisons can still use every IPC rule.
    The three retained operations close on these codes. *)

(** * 自由带蕴含交半格

    将已有 IPC 林登鲍姆代数的序限制在简单类型的像上。
    比较仍可使用全部 IPC 规则，保留的三种运算在编码上封闭。 *)

Section SimpleFormulas.
Universe b.
Context (B : Type@{b}).
Let H := Lindenbaum@{b b b Set} B.

Definition SimpleFormulaPoset
  : Poset
  := @PosetOfRelation (Ty B)
    (λ A U, formula_of_ty A ≤[H] formula_of_ty U)
    (pullback_preorder (@leq H _) formula_of_ty).

Definition SimpleFormulaPoset_HasMeet
  : HasMeet SimpleFormulaPoset
  := @Build_HasMeet SimpleFormulaPoset _ ty_prod
    (λ A U,
      let m := meet_universal (S := H)
        (formula_of_ty A) (formula_of_ty U) in
      (fst m, λ X, snd m (formula_of_ty X))).

Definition SimpleLindenbaum
  : ImpMeetSemilattice.
Proof.
  refine (ImpMeetSemilatticeOfMeetSemilattice
    (MeetSemilatticeOfPoset SimpleFormulaPoset
      SimpleFormulaPoset_HasMeet)
    {|top := ty_unit; leq_top := _|}
    {|imply := ty_arr; imply_universal := _|}).
  - exact (λ A, leq_top (S := H) (formula_of_ty A)).
  - exact (λ A U X, imply_universal (S := H)
      (formula_of_ty A) (formula_of_ty U) (formula_of_ty X)).
Defined.

Definition SimpleFormulaModel
  : ImpMeetModel B
  := MakeImpMeetModel SimpleLindenbaum
    (Build_HasValuation B SimpleLindenbaum ty_base).

End SimpleFormulas.

(** ** Initiality by Interpretation

    For a chosen target, monotonicity follows from
    conservativity for one assumption. A morphism fixing
    atoms is determined pointwise by induction on types. *)

(** ** 由解释证明始性

    对选定目标，单前提的保守性给出单调性。按类型归纳可知，
    保持原子解释的态射逐点唯一确定。 *)

Section Interpretation.
Context {B : Type} (P : ImpMeetModel B).
Let v := valuation (ImpMeetModel_hasValuation P).

Definition ty_value_monotone
  : is_monotone (SimpleLindenbaum B) P (ty_value v).
Proof.
  intros A U h.
  transitivity (⊤ ⊓ ty_value v A).
  - apply leq_meet; [apply leq_top | reflexivity].
  - exact (term_sound v (term_of_tree (∅ ▻ A) U h)).
Defined.

Definition SimpleFormulaMap
  : Hom[ImpMeetModelCat B] (SimpleFormulaModel B) P
  := ImpMeetMapOfMonotone (P := SimpleFormulaModel B) (Q := P)
    (ty_value v) ty_value_monotone (reflexivity _)
    (λ _ _, reflexivity _) (λ _ _, reflexivity _)
    (λ _, reflexivity _).

Lemma SimpleFormulaMap_unique
    (F : Hom[ImpMeetModelCat B] (SimpleFormulaModel B) P)
  : F ≈ SimpleFormulaMap.
Proof.
  apply (snd (imp_meet_map_eq F SimpleFormulaMap)).
  intro A. change (F A ≈S ty_value v A).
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

Definition SimpleFormulaModel_initial (B : Type)
  : @is_initial (ImpMeetModelCat B) (SimpleFormulaModel B).
Proof.
  intro P. exists (SimpleFormulaMap P).
  split; [exact I | intros F _; apply SimpleFormulaMap_unique].
Defined.

(** ** Comparing the Free Models

    The reflector preserves initial objects. This gives
    a second construction of a free model, starting with
    any of the three syntactic presentations. *)

(** ** 比较自由模型

    反射函子保持始对象。由此可从三种语法呈现中的任意一种
    出发，得到自由模型的另一种构造。 *)

Definition free_model_comparison {B} {X : CCCModel B}
    (h : @is_initial (CCCModelCat B) X)
  : ReachModel X ≅[ImpMeetModelCat B] SimpleFormulaModel B
  := initial_unique (ReachModel_initial h)
    (SimpleFormulaModel_initial B).

(** Fix the common universe bounds for the three presentations. *)

(** 固定三种呈现共用的宇宙界。 *)

Section Comparison.
Universes b e l.
Context (B : Type@{b}).
Let T := TyModel B : CCCModel@{b l b b e} B.
Let P := CertifiedModel B : CCCModel@{b l b b e} B.
Let C := CtxModel B : CCCModel@{b l b b e} B.
Let L := SimpleFormulaModel B.
Let ty_initial : @is_initial (CCCModelCat B) T := TyModel_initial B.
Let proof_initial : @is_initial (CCCModelCat B) P
  := CertifiedModel_initial B.
Let ctx_initial : @is_initial (CCCModelCat B) C
  := CtxModel_initial B.

Definition FreeImpMeetIso
  : ReachModel T ≅[ImpMeetModelCat B] L
  := free_model_comparison ty_initial.

Definition ProofLindenbaumIso
  : ReachModel P ≅[ImpMeetModelCat B] L
  := free_model_comparison proof_initial.

Definition CtxLindenbaumIso
  : ReachModel C ≅[ImpMeetModelCat B] L
  := free_model_comparison ctx_initial.

(** The direct map drops the fragment certificate. The
    reverse map can change the tree, but leaves the formula
    code unchanged. Both maps preserve generators. *)

(** 正向映射遗忘片段证书。逆向映射可以改变证明树，但保持
    公式编码不变。两者都保持生成元。 *)

Definition ProofFormulaIso
  : ReachModel P ≅[ImpMeetModelCat B] L.
Proof.
  exists (ImpMeetMapOfMonotone (P := ReachModel P) (Q := L)
    (λ x, x) (λ A U p, p.1) (reflexivity _)
    (λ _ _, reflexivity _) (λ _ _, reflexivity _)
    (λ _, reflexivity _)).
  exists (ImpMeetMapOfMonotone (P := L) (Q := ReachModel P)
    (λ x, x) (λ A U, fst (fragment_conservative (∅ ▻ A) U))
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
  apply initial_arrow_eq. exact (SimpleFormulaModel_initial B).
Qed.

(** The comparisons commute with any model map between
    these presentations, including [CurryHowardModelIso]
    and [HowardLambekModelIso] in the forward direction. *)

(** 比较与这些呈现间的任意模型映射交换，特别是两个 CHL 同构
    的正向翻译。 *)

Lemma FreeImpMeetIso_coherence (f : Hom[CCCModelCat B] P T)
  : FreeImpMeetIso.1 ∘ reach_map f
    ≈ ProofFormulaIso.1.
Proof.
  apply initial_arrow_eq.
  exact (ReachModel_initial proof_initial).
Qed.

Lemma CtxLindenbaumIso_coherence (f : Hom[CCCModelCat B] T C)
  : CtxLindenbaumIso.1 ∘ reach_map f
    ≈ FreeImpMeetIso.1.
Proof.
  apply initial_arrow_eq.
  exact (ReachModel_initial ty_initial).
Qed.

End Comparison.
