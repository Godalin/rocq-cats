From Cats Require Export
  CHL.Simple.Translation.
From Cats Require Import
  Logic.IPC.CCC.Interpretation
  STLC.Semantics
  STLC.Equational
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope hom_scope.
#[local]
Open Scope cat_scope.
#[local]
Open Scope list_scope.

(** * Comparing the Two Interpreters

    Evaluation on each side uses its own syntax and environments.
    Only the objects interpreting the indices need transport. *)

(** * 比较两种解释

    两端各自按本身的语法和环境求值，仅搬移解释指标的对象。 *)

Section Models.
Universes b e.
Context {V : Type@{b}} {C : CCC} (I : V → C).

Local Definition along {X Y Z : C} (e : Y = Z) (f : Hom X Y)
  : Hom X Z.
Proof. destruct e. exact f. Defined.

Local Definition binary_path (op : C → C → C)
    {A B A' B'} (a : A = A') (b : B = B')
  : op A B = op A' B'.
Proof. destruct a, b. reflexivity. Defined.

Fixpoint formula_obj_type (A : Formula V)
  : formula_obj I A = TyI I (to_type A).
Proof.
  destruct A as [x| |A U|A U].
  - reflexivity.
  - reflexivity.
  - exact (binary_path (λ X Y, (X × Y)%ob)
      (formula_obj_type A) (formula_obj_type U)).
  - exact (binary_path (λ X Y, (Y ^ X)%ob)
      (formula_obj_type A) (formula_obj_type U)).
Defined.

Local Definition proof_env {X Γ} (ρ : Env I X (to_context Γ))
  : ProofEnv I X Γ
  := λ T x, along (eq_sym (formula_obj_type T)) (ρ _ (to_var x)).

Local Lemma along_proper {X Y Z : C} (e : Y = Z)
    (f g : Hom X Y) (h : f ≈ g)
  : along e f ≈ along e g.
Proof. destruct e. exact h. Qed.

Local Lemma along_comp {X Y U W : C} (d : U = W)
    (f : Hom X U) (g : Hom Y X)
  : along d (f ∘ g) ≈ along d f ∘ g.
Proof. destruct d. reflexivity. Qed.

Local Lemma along_curry {X A A' U U' : C}
    (a : A = A') (u : U = U')
    (f : Hom (X × A)%ob U) (g : Hom (X × A')%ob U')
    (h : along u f ≈ g ∘ ⟨π1, along a π2⟩)
  : along (binary_path (λ Y Z, (Z ^ Y)%ob) a u) (ƛ f) ≈ ƛ g.
Proof.
  destruct a, u. apply exp_curry_proper.
  etransitivity; [exact h|]. etransitivity; [|apply comp_id_r].
  apply comp_proper; [reflexivity|]. symmetry.
  apply product_pair_unique. split; apply comp_id_r.
Qed.

Local Lemma along_pair {X A A' U U' : C}
    (a : A = A') (u : U = U') (f : Hom X A) (g : Hom X U)
  : along (binary_path (λ Y Z, (Y × Z)%ob) a u) (⟨f, g⟩)
    ≈ ⟨along a f, along u g⟩.
Proof. destruct a, u. reflexivity. Qed.

Local Lemma along_fst {X A A' U U' : C}
    (a : A = A') (u : U = U') (f : Hom X (A × U)%ob)
  : along a (π1 ∘ f)
    ≈ π1 ∘ along (binary_path (λ Y Z, (Y × Z)%ob) a u) f.
Proof. destruct a, u. reflexivity. Qed.

Local Lemma along_snd {X A A' U U' : C}
    (a : A = A') (u : U = U') (f : Hom X (A × U)%ob)
  : along u (π2 ∘ f)
    ≈ π2 ∘ along (binary_path (λ Y Z, (Y × Z)%ob) a u) f.
Proof. destruct a, u. reflexivity. Qed.

Local Lemma along_app {X A A' U U' : C}
    (a : A = A') (u : U = U')
    (f : Hom X (U ^ A)%ob) (g : Hom X A)
  : along u (app f g)
    ≈ app (along (binary_path (λ Y Z, (Z ^ Y)%ob) a u) f)
        (along a g).
Proof. destruct a, u. reflexivity. Qed.

(** Under a binder the new assumption is the second projection.
    The first projection reindexes all older assumptions. *)

(** 在绑定处，第二投影给出新假设，第一投影重索引全部旧假设。 *)

Lemma proof_eval_to_term {Γ A} (p : @Deriv V Γ A)
  : ∀ X (ρ : ProofEnv I X Γ) (τ : Env I X (to_context Γ)),
      (∀ T x, along (formula_obj_type T) (ρ T x)
        ≈ τ _ (to_var x)) →
      along (formula_obj_type A) (proof_eval I p ρ)
        ≈ tm_eval I (to_term p) τ.
Proof.
  induction p; intros X ρ τ hρ; cbn [proof_eval to_term tm_eval].
  - apply hρ.
  - reflexivity.
  - etransitivity; [apply along_pair|].
    apply product_pair_proper; auto.
  - etransitivity; [apply (along_fst _ (formula_obj_type B))|].
    apply comp_proper; [reflexivity|auto].
  - etransitivity; [apply (along_snd (formula_obj_type A) _)|].
    apply comp_proper; [reflexivity|auto].
  - apply (along_curry (formula_obj_type A) (formula_obj_type B)).
    etransitivity; [|apply tm_eval_comp].
    apply IHp. intros T [u|x].
    + destruct u. cbn. symmetry. apply product_β2.
    + change (along (formula_obj_type T) (ρ T x ∘ π1)
        ≈ (τ _ (to_var x) ∘ π1)
          ∘ ⟨π1, along (formula_obj_type A) π2⟩).
      rewrite along_comp, hρ, comp_assoc, product_β1. reflexivity.
  - etransitivity; [apply (along_app (formula_obj_type A) _)|].
    apply exp_app_proper; auto.
Qed.

Definition proof_interp {Γ A} (p : @Deriv V Γ A)
  : Hom (CtxI I (to_context Γ)) (TyI I (to_type A))
  := along (formula_obj_type A)
       (proof_eval I p (proof_env (ctx_env I (to_context Γ)))).

Lemma proof_interp_to_term {Γ A} (p : @Deriv V Γ A)
  : proof_interp p ≈ tm_interp I (to_term p).
Proof.
  apply proof_eval_to_term. intros T x. unfold proof_env.
  generalize (ctx_env I (to_context Γ) _ (to_var x)).
  destruct (formula_obj_type T). intro. reflexivity.
Qed.

Lemma proof_interp_sound {Γ A} {p q : @Deriv V Γ A}
    (h : ProofEq@{b e} p q)
  : proof_interp p ≈ proof_interp q.
Proof.
  apply along_proper. exact (proof_sound I h _ _).
Qed.

End Models.

(** Open proofs agree in all models exactly when IPC equates them. *)

(** 开放证明在所有模型中相等，当且仅当 IPC 的证明等式成立。 *)

Definition OpenProofModelEq@{b e l +} {V : Type@{b}} {Γ A}
    (p q : @Deriv V Γ A)
  := ∀ (C : CCC@{b b e l l}) (I : V → C),
      @HomEq C _ _ (proof_interp I p) (proof_interp I q).

Theorem proof_soundness_iff_completeness@{b e l +}
    {V : Type@{b}} {Γ A} (p q : @Deriv V Γ A)
  : ProofEq@{b e} p q ↔ OpenProofModelEq@{b e l _ _ _ _ _ _} p q.
Proof.
  split.
  - intros h C I. exact (proof_interp_sound I h).
  - intro h.
    apply to_term_reflect.
    apply (snd (tm_soundness_iff_completeness _ _)).
    intros C I. specialize (h C I).
    rewrite !proof_interp_to_term in h. exact h.
Defined.
