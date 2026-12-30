From Cats Require Export
  Logic.IPC.CCC.Equation.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.

(** * The Proof Category of the Cartesian Closed Fragment

    Objects are formulas in the three-connective grammar.
    An arrow keeps the actual single-premise derivation.
    Composition substitutes it at every use of the premise. *)

(** * 笛卡尔闭片段的证明范畴

    对象是由三个联结词构成的公式。态射保留实际的单前提推导，
    复合在每个使用该前提的位置代入推导。 *)

Section Category.
Universes b e l.
Context (V : Type@{b}).

#[program]
Definition ProofS (Γ : list (Formula V)) (A : Formula V)
  : SetC@{b e}
  := MakeSetC (Γ ⊢ᵢ A) {|set_equiv := ProofEq@{b e}|}.
Next Obligation.
  split.
  - intro p. apply pe_refl.
  - intros p q. apply pe_sym.
  - intros p q r. apply pe_trans.
Qed.

#[program]
Definition ProofCat
  : Cat@{b b e l l}
  := MakeCat (Formula V)
    {|CatHomSet A B := ProofS (A :: nil) B
    ; cat_id _ := newest
    ; cat_comp _ _ _ := proof_cut
    |}.
Next Obligation.
  intros f g h p q k. apply pe_sub; [exact h|].
  intros T [u|[]]. destruct u. exact k.
Qed.
Next Obligation.
  apply pe_identity. intros T [u|[]]. destruct u. apply pe_refl.
Qed.
Next Obligation. apply pe_tree. reflexivity. Qed.
Next Obligation.
  apply pe_comp. intros T [u|[]]. destruct u.
  apply pe_tree. reflexivity.
Qed.

#[program]
Definition ProofCat_HasTerminal
  : HasTerminal ProofCat
  := {|Term := truth|}.
Next Obligation.
  intro X. exists truth_i.
  split; [exact I|intros p _; apply pe_truth].
Defined.

#[program]
Definition ProofCat_HasProduct
  : HasProduct ProofCat
  :=
  {|Prod := conjF
  ; π1 X Y := and_l newest
  ; π2 X Y := and_r newest
  |}.
Next Obligation.
  intros Z p q. exists (and_i p q). split.
  - split; [apply pe_and_β1|apply pe_and_β2].
  - intros h [u v]. eapply pe_trans.
    + apply pe_sym. exact (pe_and_η h).
    + apply pe_and; [exact u|exact v].
Defined.

End Category.

(** ** Changing Premises

    Split a conjunctive premise into two assumptions. The
    inverse assignment projects both from one assumption. *)

(** ** 变换前提

    将一个合取前提拆成两个假设。反向赋值从同一假设投影出两支。 *)

Section Premises.
Universes b e.
Context {V : Type@{b}} {Z A U : Formula V}.

Definition split_proof (p : Deriv ((Z ∧ᵢ A) :: nil) U)
  : Deriv (A :: Z :: nil) U
  := proof_cut p (and_i (weaken A newest) newest).

Definition merge_env
  : Assignment (A :: Z :: nil) ((Z ∧ᵢ A) :: nil).
Proof.
  intros T [u|[u|[]]]; destruct u.
  - exact (and_r newest).
  - exact (and_l newest).
Defined.

Definition merge_proof
    (p : Deriv (A :: Z :: nil) U)
  := substitute merge_env p.

Definition apply_proof
    (p : Deriv (Z :: nil) (A ⇒ᵢ U))
  := imp_e (weaken A p) newest.

Lemma merge_split
    (p : Deriv ((Z ∧ᵢ A) :: nil) U)
  : ProofEq@{b e} (merge_proof (split_proof p)) p.
Proof.
  refine (pe_trans (pe_comp _ _ _ (λ B x, hyp x) _) _).
  - intros T [u|[]]. destruct u. apply pe_and_η.
  - apply pe_identity. intros. apply pe_refl.
Qed.

Lemma split_merge
    (p : Deriv (A :: Z :: nil) U)
  : ProofEq@{b e} (split_proof (merge_proof p)) p.
Proof.
  refine (pe_trans (pe_comp _ _ _ (λ B x, hyp x) _) _).
  - intros T [u|[u|[]]]; destruct u.
    + apply pe_and_β2.
    + apply pe_and_β1.
  - apply pe_identity. intros. apply pe_refl.
Qed.

Lemma apply_intro (p : Deriv (A :: Z :: nil) U)
  : ProofEq@{b e} (apply_proof (imp_i p)) p.
Proof.
  pose (r := λ B (x : Hyp (A :: Z :: nil) B),
    match x with
    | inl e => inl e
    | inr y => inr (inr y)
    end : Hyp (A :: A :: Z :: nil) B).
  pose (q := rename r p).
  refine (pe_trans (q := imp_e (imp_i q) newest) _ _).
  - apply pe_tree. reflexivity.
  - refine (pe_trans (pe_imp_β _ _) _).
    apply pe_tree.
    transitivity (substitute (λ B x, hyp x) p).
    + apply substitute_rename. intros T [u|x].
      * destruct u. reflexivity.
      * reflexivity.
    + apply substitute_id. reflexivity.
Qed.

End Premises.

(** ** Exponentials

    A transpose discharges the second premise. Conversely,
    the categorical evaluation of a pair implements modus
    ponens after merging the two hypotheses. *)

(** ** 指数

    转置解除第二个前提。反过来，范畴求值将两个假设合并后
    实施蕴涵消去。 *)

Section Implication.
Universes b e l.
Context (V : Type@{b}).
Let P := ProofCat V : Cat@{b b e l l}.
#[local]
Instance products : HasProduct P := ProofCat_HasProduct V.

Definition proof_eval_arrow (A U : Formula V)
  : ProofArrow (conjF (implF A U) A) U
  := imp_e (and_l newest)
       (and_r newest).

Lemma proof_body {Z A U : Formula V}
    (g : ProofArrow Z (implF A U))
  : @HomEq P (conjF Z A) U
      (@comp P _ (conjF (implF A U) A) U
        (proof_eval_arrow A U)
        (@cross P products Z A (implF A U) A g newest))
      (merge_proof (apply_proof g)).
Proof.
  rewrite cross_η.
  pose (f := proof_cut g (and_l
    (newest (A := Z ∧ᵢ A) (Γ := nil)))).
  pose (x := and_r
    (newest (A := Z ∧ᵢ A) (Γ := nil))).
  refine (pe_trans (q := imp_e
    (and_l (and_i f x))
    (and_r (and_i f x))) _ _).
  - apply pe_tree. reflexivity.
  - refine (pe_trans
      (pe_elim (pe_and_β1 f x) (pe_and_β2 f x)) _).
    apply pe_tree. cbn [merge_proof apply_proof].
    change (imp_e f x =
      imp_e (merge_proof (weaken A g)) x).
    f_equal. symmetry. apply substitute_rename.
    intros T [u|[]]. destruct u. reflexivity.
Qed.

#[program]
Definition ProofCat_HasExponential
  : HasExponential products
  := {|exp U A := implF A U; eval := proof_eval_arrow|}.
Next Obligation.
  intros Z f. exists (imp_i (split_proof f)). split.
  - refine (pe_trans (proof_body _) _).
    refine (pe_trans _ (merge_split f)).
    apply pe_sub; [apply apply_intro|intros; apply pe_refl].
  - intros g h.
    refine (pe_trans (pe_sym (pe_imp_η g)) _).
    apply pe_intro.
    refine (pe_trans (pe_sym (split_merge _)) _).
    apply pe_sub.
    + exact (pe_trans (pe_sym (proof_body g)) h).
    + intros. apply pe_refl.
Defined.

Definition ProofCCC
  : CCC@{b b e l l}
  := MakeCCC P (ProofCat_HasTerminal V) products
       ProofCat_HasExponential.

End Implication.
