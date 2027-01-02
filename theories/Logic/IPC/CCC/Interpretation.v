From Cats Require Export
  Logic.IPC.CCC.Category.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Product.Transport
  Cat.Exponential.Core
  Cat.Functor.Core
  Cat.Isomorphism
  Cat.CCC.Core
  Cat.CCC.Functor.

#[local]
Open Scope list_scope.
#[local]
Open Scope imp_meet_scope.
#[local]
Open Scope hom_scope.
#[local]
Open Scope cat_scope.

(** * Evaluating IPC Proofs

    A valuation on atoms extends to the cartesian closed fragment.
    Each rule is evaluated using the chosen terminal object,
    products and exponentials. *)

(** * 解释 IPC 证明

    用指定的终对象、积和指数解释各推理规则，
    把原子赋值扩张到合取与蕴涵片段。 *)

Section Evaluation.
Universes b e.
Context {V : Type@{b}} {C : CCC} (v : V → C).

Fixpoint formula_obj (A : Formula V)
  : C
  := match A with
     | atom x => v x
     | truth => Term
     | conjF B D => (formula_obj B × formula_obj D)%ob
     | implF B D => (formula_obj D ^ formula_obj B)%ob
     end.

Definition ProofEnv (X : C) (Γ : list (Formula V))
  := ∀ A, Hyp@{b Set Set} Γ A → Hom X (formula_obj A).

Definition env_comp {X Y Γ} (ρ : ProofEnv X Γ) (f : Hom Y X)
  : ProofEnv Y Γ
  := λ A x, ρ A x ∘ f.

Definition env_lift {X Γ} (A : Formula V) (ρ : ProofEnv X Γ)
  : ProofEnv (X × formula_obj A)%ob (A :: Γ).
Proof.
  intros T [u|x].
  - destruct u. exact π2.
  - exact (ρ T x ∘ π1).
Defined.

Fixpoint proof_eval {Γ A} (p : @Deriv V Γ A)
    {X} (ρ : ProofEnv X Γ)
  : Hom X (formula_obj A).
Proof.
  destruct p.
  - exact (ρ _ h).
  - exact !.
  - exact ⟨proof_eval _ _ p1 _ ρ, proof_eval _ _ p2 _ ρ⟩.
  - exact (π1 ∘ proof_eval _ _ p _ ρ).
  - exact (π2 ∘ proof_eval _ _ p _ ρ).
  - exact (ƛ (proof_eval _ _ p _ (env_lift A ρ))).
  - exact (Exponential.Core.app (proof_eval _ _ p1 _ ρ)
      (proof_eval _ _ p2 _ ρ)).
Defined.

Lemma eval_ext {Γ A} (p : @Deriv V Γ A)
  : ∀ X (ρ τ : ProofEnv X Γ),
      (∀ T x, ρ T x ≈ τ T x) → proof_eval p ρ ≈ proof_eval p τ.
Proof.
  induction p; intros X ρ τ hρ; cbn [proof_eval].
  - apply hρ.
  - reflexivity.
  - apply product_pair_proper; auto.
  - apply comp_proper; auto. reflexivity.
  - apply comp_proper; auto. reflexivity.
  - apply exp_curry_proper, IHp. intros T [u|x].
    + destruct u. reflexivity.
    + apply comp_proper; [apply hρ|reflexivity].
  - apply exp_app_proper; auto.
Qed.

Lemma eval_comp {Γ A} (p : @Deriv V Γ A)
  : ∀ X Y (ρ : ProofEnv X Γ) (f : Hom Y X),
      proof_eval p (env_comp ρ f) ≈ proof_eval p ρ ∘ f.
Proof.
  induction p; intros X Y ρ f; cbn [proof_eval].
  - reflexivity.
  - symmetry. apply term_comp_l.
  - rewrite IHp1, IHp2. symmetry. apply product_comp_r.
  - rewrite IHp. symmetry. apply comp_assoc.
  - rewrite IHp. symmetry. apply comp_assoc.
  - etransitivity; [|apply exp_curry_comp_r].
    apply exp_curry_proper.
    etransitivity; [|apply IHp].
    apply eval_ext. intros T [u|x].
    + destruct u. cbn [env_lift env_comp].
      unfold env_comp. cbn [env_lift].
      rewrite cross_η, product_β2, comp_id_l. reflexivity.
    + unfold env_comp. cbn [env_lift].
      rewrite !comp_assoc, cross_η, product_β1. reflexivity.
  - rewrite IHp1, IHp2, exp_app_comp. reflexivity.
Qed.

(** Renaming selects entries. Substitution instead evaluates
    the assigned proofs. Under a binder both actions pass
    through the new projection. *)

(** 重命名选取环境条目，代换则解释所代入的证明。
    进入绑定时，两者都要处理新增加的投影。 *)

Lemma eval_rename {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (r : ∀ T, Hyp Γ T → Hyp Δ T) X (ρ : ProofEnv X Δ),
      proof_eval (rename r p) ρ ≈ proof_eval p (λ T x, ρ T (r T x)).
Proof.
  induction p; intros Δ r X ρ.
  - reflexivity.
  - reflexivity.
  - apply product_pair_proper; [apply IHp1|apply IHp2].
  - apply comp_proper; [reflexivity|apply IHp].
  - apply comp_proper; [reflexivity|apply IHp].
  - apply exp_curry_proper. etransitivity; [apply IHp|].
    apply eval_ext. intros T [u|x]; reflexivity.
  - apply exp_app_proper; [apply IHp1|apply IHp2].
Qed.

Lemma eval_subst {Γ A} (p : @Deriv V Γ A)
  : ∀ Δ (s : Assignment Γ Δ) X (ρ : ProofEnv X Δ),
      proof_eval (substitute s p) ρ
      ≈ proof_eval p (λ T x, proof_eval (s T x) ρ).
Proof.
  induction p; intros Δ s X ρ.
  - reflexivity.
  - reflexivity.
  - apply product_pair_proper; [apply IHp1|apply IHp2].
  - apply comp_proper; [reflexivity|apply IHp].
  - apply comp_proper; [reflexivity|apply IHp].
  - apply exp_curry_proper.
    etransitivity; [apply (IHp _ (lift_assignment s A))|].
    apply eval_ext. intros T [u|x].
    + destruct u. reflexivity.
    + etransitivity; [apply eval_rename|].
      apply eval_comp.
  - apply exp_app_proper; [apply IHp1|apply IHp2].
Qed.

(** ** Soundness

    Equations hold at every source and environment. In the
    implication rules, discharge extends the source by a
    product and application substitutes the actual proof. *)

(** ** 可靠性

    等式在任意源与环境下成立。蕴涵规则中，解除假设时以积扩张
    源对象，应用时则代入实际的证明。 *)

Lemma proof_sound {Γ A} {p q : @Deriv V Γ A}
    (h : ProofEq@{b e} p q)
  : ∀ X (ρ : ProofEnv X Γ), proof_eval p ρ ≈ proof_eval q ρ.
Proof.
  induction h; intros Z ρ.
  - reflexivity.
  - symmetry. apply IHh.
  - etransitivity; [apply IHh1|apply IHh2].
  - rewrite !eval_subst.
    etransitivity; [apply IHh|].
    apply eval_ext. intros. auto.
  - apply term_η.
  - apply product_pair_proper; [apply IHh1|apply IHh2].
  - apply comp_proper; [reflexivity|apply IHh].
  - apply comp_proper; [reflexivity|apply IHh].
  - apply exp_curry_proper, IHh.
  - apply exp_app_proper; [apply IHh1|apply IHh2].
  - apply product_β1.
  - apply product_β2.
  - symmetry. apply product_η.
  - rewrite eval_subst.
    change (Exponential.Core.app
      (ƛ (proof_eval p (env_lift A ρ))) (proof_eval q ρ)
      ≈ proof_eval p (λ T x, proof_eval (plug q T x) ρ)).
    rewrite exp_app_β.
    etransitivity; [symmetry; apply eval_comp|].
    apply eval_ext. intros T [u|x].
    + destruct u. apply product_β2.
    + unfold env_comp. cbn [env_lift].
      rewrite comp_assoc, product_β1, comp_id_r. reflexivity.
  - etransitivity; [|apply exp_app_η].
    apply exp_curry_proper, exp_app_proper; [|reflexivity].
    etransitivity.
    + exact (eval_rename p (A :: Γ) (λ T x, inr x)
        _ (env_lift A ρ)).
    + exact (eval_comp p _ _ ρ (π1 (Y := formula_obj A))).
Qed.

End Evaluation.

(** ** The Interpretation Functor

    Evaluate a single-premise proof at the identity. The
    substitution lemma and reindexing give preservation
    of cut. Products and evaluation use the chosen arrows
    of the target category. *)

(** ** 解释函子

    以恒等态射解释唯一的前提。代换引理与源对象变换给出
    切规则的保持性。积和求值使用目标范畴指定的态射。 *)

Section Interpretation.
Universes b e l.
Context {V : Type@{b}} {C : CCC} (v : V → C).
Let P := ProofCCC V : CCC@{b b e l l}.

Definition single_env (A : Formula V)
  : ProofEnv v (formula_obj v A) (A :: nil).
Proof.
  intros T [u|[]]. destruct u. exact id.
Defined.

Definition proof_map {A U : Formula V} (p : ProofArrow A U)
  : Hom (formula_obj v A) (formula_obj v U)
  := proof_eval v p (single_env A).

#[program]
Definition ProofInterpretF
  : Fct P C
  := MakeFct
    {|fobj := formula_obj v
    ; fmap X Y := @proof_map X Y
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g h. apply proof_sound. exact h. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation.
  change (proof_eval v (substitute (single_assignment g) f)
      (single_env X)
    ≈ proof_eval v f (single_env Y)
      ∘ proof_eval v g (single_env X)).
  rewrite eval_subst.
  etransitivity; [|apply eval_comp].
  apply eval_ext. intros T [u|[]]. destruct u.
  symmetry. apply comp_id_l.
Qed.

#[program]
Definition ProofInterpretF_IsCCCF
  : @IsCCCF P C ProofInterpretF
  :=
  {|IsCCCF_preservesTerminal :=
      {|fct_terminal := terminal_universal|}
  ; IsCCCF_preservesProduct := {|fct_product X Y := _|}
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  refine (product_cone_equiv _ _ (@product_universal C
    (CartCat_hasProduct C) (formula_obj v X) (formula_obj v Y))).
  - symmetry. apply comp_id_r.
  - symmetry. apply comp_id_r.
Defined.
Next Obligation.
  refine (is_iso_equiv (f := id) _ iso_refl.2).
  symmetry. unfold fct_exp_cmp, exp_cmp.
  etransitivity; [|apply exp_curry_eval].
  apply exp_curry_proper.
  etransitivity; [|apply comp_id_r].
  apply comp_proper.
  - change (Exponential.Core.app (π1 (C := C)
      (X := (formula_obj v Y ^ formula_obj v X)%ob)
      (Y := formula_obj v X) ∘ id) (π2 ∘ id)
      ≈ eval[formula_obj v X,formula_obj v Y]).
    rewrite !comp_id_r. unfold Exponential.Core.app.
    etransitivity; [|apply comp_id_r].
    apply comp_proper; [reflexivity|].
    symmetry. apply product_pair_unique. split; apply comp_id_r.
  - symmetry. unfold preserved_product_inv.
    match goal with
    | |- _ ≈ (?w).1 => apply (that w.2)
    end.
    split; rewrite comp_id_r; apply comp_id_r.
Defined.

End Interpretation.
