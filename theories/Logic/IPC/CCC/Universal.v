From Cats Require Export
  Logic.IPC.CCC.Interpretation.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Terminal
  Cat.Product.Core
  Cat.Product.Transport
  Cat.Exponential.Core
  Cat.Exponential.Functor
  Cat.Exponential.Transport
  Cat.Isomorphism
  Cat.Morphism
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope hom_scope.
#[local]
Open Scope cat_scope.

(** * The Universal Map out of Natural Deduction

    Replacing assumptions under a discharge can either
    extend a list or split a conjunctive premise. The
    product equations identify the resulting proofs. *)

(** * 自然演绎的泛映射

    在解除假设时，可以扩张列表，也可以拆开一个合取前提。
    积的等式使两种代换得到的证明相等。 *)

Section Lifting.
Universes b e.
Context {V : Type@{b}} {Γ : list (Formula V)}
  {Z A : Formula V} (s : Assignment Γ (Z :: nil)).

Definition proof_lift
  : Assignment (A :: Γ) ((Z ∧ᵢ A) :: nil).
Proof.
  intros T [u|x].
  - destruct u. exact (and_r newest).
  - exact (proof_cut (s T x) (and_l newest)).
Defined.

Lemma proof_lift_intro {U} (p : Deriv (A :: Γ) U)
  : ProofEq@{b e} (substitute s (imp_i p))
      (imp_i (split_proof (substitute proof_lift p))).
Proof.
  cbn [substitute]. apply pe_intro, pe_sym, pe_comp.
  intros T [u|x].
  - destruct u. apply pe_and_β2.
  - pose (r := λ B (y : Hyp (Z :: nil) B),
      hyp (Γ := A :: Z :: nil) (inr y)).
    refine (pe_trans (pe_comp _ _ _ r _) _).
    + intros B [u|[]]. destruct u. apply pe_and_β1.
    + apply pe_tree. symmetry.
      transitivity
        (substitute (λ B y, hyp y) (weaken (B := A) (s T x))).
      * symmetry. apply substitute_id. reflexivity.
      * apply substitute_rename. reflexivity.
Qed.

End Lifting.

(** ** Uniqueness on Proofs

    Compare a candidate CCC functor with rule evaluation.
    The induction allows a change of source so it extends
    under implication introduction. *)

(** ** 证明上的唯一性

    比较任一候选笛卡尔闭函子与逐规则求值。归纳时允许
    变换源对象，以便在蕴含引入时扩充环境。 *)

Section Comparison.
Universes b e l.
Context {B : Type@{b}} {C : CCC}.
Let P := ProofCCC B : CCC@{b b e l l}.
Context (F : CCCFct P C) (v : B → C)
    (β : ∀ b, v b ≅ F (atom b)).

Fixpoint proof_compare (A : Formula B)
  : formula_obj v A ≅ F A.
Proof.
  destruct A as [x| |X Y|X Y].
  - exact (β x).
  - exact (terminal_unique terminal_universal (fct_terminal (F := F))).
  - exact (iso_trans (product_iso (proof_compare X) (proof_compare Y))
      (iso_symm (fct_product_iso F X Y))).
  - exact (iso_trans (exp_iso (proof_compare X) (proof_compare Y))
      (iso_symm (fct_exp_cmp F X Y; fct_exp (F := F) X Y))).
Defined.

Lemma proof_compare_product (X Y : Formula B)
  : (proof_compare (conjF X Y)).1
    ≈ fct_product_inv F X Y ∘
      ((proof_compare X).1 × (proof_compare Y).1).
Proof. reflexivity. Qed.

Lemma proof_compare_function (X Y : Formula B)
  : fct_exp_cmp F X Y ∘ (proof_compare (implF X Y)).1
    ≈ (exp_iso (proof_compare X) (proof_compare Y)).1.
Proof.
  change (fct_exp_cmp F X Y ∘
    ((fct_exp (F := F) X Y).1 ∘
      (exp_iso (proof_compare X) (proof_compare Y)).1)
    ≈ (exp_iso (proof_compare X) (proof_compare Y)).1).
  rewrite <- comp_assoc, (snd (fct_exp (F := F) X Y).2).
  apply comp_id_l.
Qed.

Local Definition compares {Z : Formula B} {X : C}
    (z : Hom X (F Z)) {U : Formula B}
    (p : Hom[P] Z U) (a : Hom X (formula_obj v U))
  := (proof_compare U).1 ∘ a ≈ fmap F p ∘ z.

Local Lemma compare_pair {Z : Formula B} {X : C}
    (z : Hom X (F Z)) {A U : Formula B}
    (p : Hom[P] Z A) (q : Hom[P] Z U)
    (a : Hom X (formula_obj v A)) (u : Hom X (formula_obj v U))
    (h : compares z p a) (k : compares z q u)
  : compares z (U := conjF A U) (Product.Core.pair p q)
      (Product.Core.pair a u).
Proof.
  unfold compares in *.
  etransitivity; [|apply comp_proper;
    [symmetry; exact (fct_pair F p q)|reflexivity]].
  rewrite proof_compare_product.
  etransitivity; [apply comp_assoc|].
  etransitivity; [|symmetry; apply comp_assoc].
  apply comp_proper; [reflexivity|].
  etransitivity; [apply product_comp_l|].
  etransitivity; [|symmetry; apply product_comp_r].
  apply product_pair_proper; assumption.
Qed.

Local Lemma compare_curry {Z A U : Formula B} {X : C}
    (z : Hom X (F Z)) (p : Hom[P] (conjF Z A) U)
    (a : Hom (X × formula_obj v A) (formula_obj v U))
    (h : compares
      (fct_product_inv F Z A ∘ (z × (proof_compare A).1)) p a)
  : compares z (U := implF A U)
      (@Exponential.Core.curry P _ _ A U Z p) (ƛ a).
Proof.
  unfold compares in *.
  apply (iso_mono (fct_exp_cmp F A U) (fct_exp (F := F) A U)).
  etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [|apply comp_assoc].
  etransitivity; [apply comp_proper;
    [apply proof_compare_function|reflexivity]|].
  etransitivity; [|apply comp_proper;
    [symmetry; exact (fct_curry F (X := A) (Y := U) (Z := Z) p)
    |reflexivity]].
  change (((proof_compare U).1 ^ (proof_compare A).2.1)%hom
    ∘ (ƛ a) ≈ ƛ (fmap F p ∘ fct_product_inv F Z A) ∘ z).
  rewrite <- exp_curry_dimap, <- exp_curry_comp_r.
  apply exp_curry_proper.
  rewrite h, !comp_assoc, <- cross_comp,
    comp_id_r, (snd (proof_compare A).2.2). reflexivity.
Qed.

Local Lemma compare_comp {Z A U : Formula B} {X : C}
    {z : Hom X (F Z)}
    {f : Hom[P] A U} {a : Hom (formula_obj v A) (formula_obj v U)}
    {p : Hom[P] Z A} {x : Hom X (formula_obj v A)}
    (h : compares (proof_compare A).1 f a)
    (k : compares z p x)
  : compares z (f ∘ p) (a ∘ x).
Proof.
  unfold compares in *.
  rewrite <- comp_assoc, h, comp_assoc, k, <- comp_assoc.
  apply comp_proper; [symmetry; exact (fmap_comp f p)|reflexivity].
Qed.

Local Lemma compare_left (A U : Formula B)
  : compares (proof_compare (conjF A U)).1 (U := A)
      (@π1 P _ A U) π1.
Proof.
  unfold compares. rewrite proof_compare_product.
  symmetry. etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [apply comp_proper;
    [exact (fst (fct_product_inv_β F A U))|reflexivity]|].
  rewrite cross_η. apply product_β1.
Qed.

Local Lemma compare_right (A U : Formula B)
  : compares (proof_compare (conjF A U)).1 (U := U)
      (@π2 P _ A U) π2.
Proof.
  unfold compares. rewrite proof_compare_product.
  symmetry. etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [apply comp_proper;
    [exact (snd (fct_product_inv_β F A U))|reflexivity]|].
  rewrite cross_η. apply product_β2.
Qed.

Local Lemma compare_eval (A U : Formula B)
  : compares (proof_compare (conjF (implF A U) A)).1
      (U := U) (@Exponential.Core.eval P _ _ A U)
      eval[formula_obj v A,formula_obj v U].
Proof.
  unfold compares. rewrite proof_compare_product.
  symmetry. etransitivity; [symmetry; apply comp_assoc|].
  etransitivity; [apply comp_proper;
    [symmetry; exact (fct_eval F A U)|reflexivity]|].
  etransitivity; [apply comp_assoc|].
  etransitivity; [|apply (exp_iso_eval
    (proof_compare A) (proof_compare U))].
  apply comp_proper; [reflexivity|].
  etransitivity; [symmetry; apply cross_comp|].
  apply cross_proper; [apply proof_compare_function|apply comp_id_l].
Qed.

Local Lemma compare_lift {Z A : Formula B} {X : C} {Γ}
    (s : Assignment Γ (Z :: nil)) (ρ : ProofEnv v X Γ)
    (z : Hom X (F Z))
    (h : ∀ (U : Formula B) x,
      compares z (U := U) (s U x) (ρ U x))
  : ∀ (U : Formula B) x, compares (U := U)
      (fct_product_inv F Z A ∘ (z × (proof_compare A).1))
      (proof_lift (Z := Z) (A := A) s U x)
      (env_lift v A ρ U x).
Proof.
  intros U [u|x].
  - destruct u. unfold compares.
    symmetry. etransitivity; [symmetry; apply comp_assoc|].
    etransitivity; [apply comp_proper;
      [exact (snd (fct_product_inv_β F Z A))|reflexivity]|].
    rewrite cross_η. apply product_β2.
  - change ((proof_compare U).1 ∘ (ρ U x ∘ π1) ≈
      fmap F ((s U x : Hom[P] Z U) ∘ π1) ∘
      (fct_product_inv F Z A ∘ (z × (proof_compare A).1))).
    etransitivity; [symmetry; apply comp_assoc|].
    etransitivity; [apply comp_proper; [exact (h U x)|reflexivity]|].
    rewrite fmap_comp.
    rewrite !comp_assoc, <- (comp_assoc (fmap F π1)),
      (fst (fct_product_inv_β F Z A)), cross_η, product_β1.
    reflexivity.
Qed.

(** Induction on a derivation compares evaluation with any
    structure-preserving interpretation agreeing on atoms. *)

(** 对推导归纳，比较求值与任意在原子上相容的保结构解释。 *)

Local Lemma compare_proof {Γ A} (p : @Deriv B Γ A)
  : ∀ (Z : Formula B) (X : C)
      (s : Assignment Γ (Z :: nil))
      (ρ : ProofEnv v X Γ) (z : Hom X (F Z)),
    (∀ U x, compares z (U := U) (s U x) (ρ U x)) →
    compares z (U := A) (substitute s p) (proof_eval v p ρ).
Proof.
  induction p; intros Z X s ρ z k.
  - exact (k A h).
  - apply terminal_arrow_eq. exact (fct_terminal (F := F)).
  - exact (compare_pair z _ _ _ _
      (IHp1 Z X s ρ z k) (IHp2 Z X s ρ z k)).
  - exact (compare_comp (compare_left A B0) (IHp Z X s ρ z k)).
  - exact (compare_comp (compare_right A B0) (IHp Z X s ρ z k)).
  - pose proof (IHp _ _ _ _ _
      (compare_lift (Z := Z) (A := A) s ρ z k)) as e.
    pose proof (compare_curry (Z := Z) (A := A) (U := B0)
      z _ _ e) as u.
    unfold compares in *. etransitivity; [exact u|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper, pe_sym.
    exact (proof_lift_intro (Z := Z) (A := A) s p).
  - pose proof (compare_pair z _ _ _ _
      (IHp1 Z X s ρ z k) (IHp2 Z X s ρ z k)) as e.
    pose proof (compare_comp (compare_eval A B0) e) as u.
    unfold compares in *. etransitivity; [exact u|].
    apply comp_proper; [|reflexivity].
    apply fmap_proper, pe_elim.
    + apply pe_and_β1.
    + apply pe_and_β2.
Qed.

Lemma proof_compare_natural {A U : Formula B}
    (p : ProofArrow A U)
  : (proof_compare U).1 ∘ proof_map v (A := A) (U := U) p
    ≈ fmap F p ∘ (proof_compare A).1.
Proof.
  pose (s := (λ T x, hyp x)
    : Assignment (A :: nil) (A :: nil)).
  assert (h : ∀ (T : Formula B) x,
    compares (proof_compare A).1 (U := T)
      (s T x) (single_env v A T x)).
  { intros T [u|[]]. destruct u.
    change ((proof_compare A).1 ∘ id
      ≈ fmap F (@Cat.Core.id P A) ∘ (proof_compare A).1).
    rewrite fmap_id, comp_id_l, comp_id_r. reflexivity. }
  etransitivity; [exact (compare_proof p _ _ _ _ _ h)|].
  apply comp_proper; [|reflexivity].
  apply fmap_proper, pe_tree, substitute_id. reflexivity.
Qed.

Definition ProofComparisonIso
  : (ProofInterpretF v : Fct P C) ≅N F.
Proof.
  unshelve notypeclasses refine
    (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
  - exact (λ X, (proof_compare X).1).
  - intros X Y f. exact (proof_compare_natural f).
  - exact (λ X, (proof_compare X).2).
Defined.

End Comparison.

(** ** Initiality with Fixed Atoms

    Evaluation supplies the universal arrow. The comparison
    above extends the prescribed isomorphisms on the atoms.
    This argument needs no initiality theorem for terms. *)

(** ** 固定原子时的始性

    求值给出泛箭头，以上比较扩张指定的原子同构。
    该论证无须项模型的始性定理。 *)

Section Universal.
Universes b e l.
Context (B : Type@{b}).
Let P := ProofCCC B : CCC@{b b e l l}.

Definition ProofModel
  : CCCModel@{b l b b e} B
  := MakeCCCModel P (Build_HasGenInterp B P atom).

Definition ProofModelMap (M : CCCModel@{b l b b e} B)
  : Hom[CCCModelCat B] ProofModel M.
Proof.
  pose (F := CCCFctOfIsCCCF (C := P) (D := M)
    (ProofInterpretF (gen M)) (ProofInterpretF_IsCCCF (gen M))).
  exact (CCCModelMapOfIso (X := ProofModel) (Y := M)
    F (λ _, iso_refl)).
Defined.

Definition ProofModel_initial
  : @is_initial (CCCModelCat B) ProofModel.
Proof.
  intro M. exists (ProofModelMap M). split; [exact I|].
  intros F _. change (CCCModelMapEq F (ProofModelMap M)).
  symmetry.
  exists (ProofComparisonIso (C := M) F (gen M) (gen_iso F)).
  intro x. apply comp_id_r.
Defined.

End Universal.

Arguments ProofModelMap {_} _.

(** ** Completeness for Proof Equality

    Any equation valid in every CCC holds in the proof
    category itself. Compare its evaluation functor with
    the identity, then cancel the comparison at the source. *)

(** ** 证明等式的完备性

    在所有笛卡尔闭范畴中成立的等式也在证明范畴中成立。
    将其求值函子与恒等函子比较，再消去源处的比较同构。 *)

Section Completeness.
Universes b e l.
Context {B : Type@{b}} {A D : Formula B}.
Let P := ProofCCC B : CCC@{b b e l l}.

Definition ProofModelEq (p q : ProofArrow A D)
  := ∀ (C : CCC@{b b e l l}) (v : B → C),
    proof_map v p ≈ proof_map v q.

Lemma proof_model_sound {p q : ProofArrow A D}
    (h : ProofEq@{b e} p q)
  : ProofModelEq p q.
Proof. intros C v. apply proof_sound. exact h. Qed.

Lemma proof_complete {p q : ProofArrow A D}
    (h : ProofModelEq p q)
  : ProofEq@{b e} p q.
Proof.
  pose (F := IdCCCF P).
  pose (v := @atom B : B → P).
  pose (β := λ x : B, @iso_refl P (v x)).
  change (fmap F p ≈ fmap F q).
  apply (iso_cancel_r (proof_compare F v β A)).
  rewrite <- (proof_compare_natural F v β p),
    <- (proof_compare_natural F v β q).
  apply comp_proper; [reflexivity|exact (h P v)].
Qed.

End Completeness.
