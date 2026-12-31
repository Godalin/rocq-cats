From Cats Require Export
  STLC.Interpretation
  STLC.RenamingCategory.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CCC.Core.

(** * Variable Projections and Context Comparisons

    A context presents the product of its entries. Its
    projections commute with all renamings. No action on
    arbitrary substitutions is required of a comparison. *)

(** * 变量投影和上下文比较

    上下文给出各个条目的积。其投影与所有重命名交换。
    比较无需与任意代换相容。 *)

Minks.Mixin HasTuples {B : Type} {C : Cat}
    (R : Ty B → C) (J : Fct (RenamingCat B) C)
  :=
  { project_var Γ A : Var Γ A → Hom (J Γ) (R A)
  ; assemble {X Γ} : (∀ A, Var Γ A → Hom X (R A)) → Hom X (J Γ)
  ; project_rename {Γ Δ} (ρ : Ren Δ Γ) A (x : Var Γ A)
    : project_var Γ A x ∘ fmap J ρ ≈ project_var Δ A (ρ A x)
  ; assemble_β {X Γ} (f : ∀ A, Var Γ A → Hom X (R A)) A x
    : project_var Γ A x ∘ assemble f ≈ f A x
  ; project_ext {X Γ} (f g : Hom X (J Γ))
    : (∀ A x, project_var Γ A x ∘ f ≈ project_var Γ A x ∘ g) →
      f ≈ g
  }.

Arguments project_var {_ _ _ _} _ _ _ _.
Arguments assemble {_ _ _ _} _ {_ _} _.
Arguments project_rename {_ _ _ _} _ {_ _} _ _ _.
Arguments assemble_β {_ _ _ _} _ {_ _} _ _ _.
Arguments project_ext {_ _ _ _} _ {_ _} _ _ _.

(** A family of maps on types determines a unique
    projection-compatible natural transformation. *)

(** 类型上的映射族唯一确定与投影相容的自然变换。 *)

Section Tuples.
Context {B : Type} {C : Cat} {R S : Ty B → C}
    {J K : Fct (RenamingCat B) C}
    (P : HasTuples R J) (Q : HasTuples S K)
    (a : ∀ A, Hom (R A) (S A)).

#[program]
Definition TupleN
  : J ⇒ K
  := MakeNat
    {|nt Γ := assemble Q (λ A x, a A ∘ project_var P Γ A x)|}
    {|nat_naturality := _|}.
Next Obligation.
  apply (project_ext Q). intros A x.
  rewrite <- !comp_assoc, !assemble_β, project_rename, assemble_β,
    comp_assoc, project_rename. reflexivity.
Qed.

Definition tuple_law (α : J ⇒ K)
  := ∀ Γ A x,
       project_var Q Γ A x ∘ α Γ ≈ a A ∘ project_var P Γ A x.

Lemma tuple_canonical : tuple_law TupleN.
Proof.
  intros Γ A x. exact (assemble_β Q
    (λ U y, a U ∘ project_var P Γ U y) A x).
Qed.

Lemma tuple_unique (α : J ⇒ K) (p : tuple_law α)
  : α ≈N TupleN.
Proof.
  intro Γ. apply (project_ext Q). intros A x.
  transitivity (a A ∘ project_var P Γ A x).
  - apply p.
  - symmetry. apply tuple_canonical.
Qed.

End Tuples.

(** The free interpretation has tuples by context extension
    and the environment beta and eta laws. *)

(** 自由解释的元组来自上下文扩张及环境的 βη 定律。 *)

#[program]
Definition SemanticTuples {B : Type} {C : CCC} (I : B → C)
  : HasTuples (TyI I) (InterpretF I ∘F RenamingToContextF B)
  :=
  {|project_var := ctx_env I
  ; assemble _ _ := env_tuple I
  |}.
Next Obligation.
  exact (env_tuple_β I
    (λ U y, tm_interp I (RenSub ρ U y)) A x).
Qed.
Next Obligation. exact (env_tuple_β I f A x). Qed.
Next Obligation.
  rewrite <- (env_tuple_η I f), <- (env_tuple_η I g).
  apply env_tuple_ext. assumption.
Qed.

#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.

(** ** Recovering the Type Components

    The renaming from a context to a singleton picks any
    variable. Naturality at these arrows forces the tuple
    equations for every natural transformation. *)

(** ** 恢复类型分量

    由上下文到单变量上下文的重命名可选出任一变量。
    这些箭头上的自然性使任意自然变换都满足元组方程。 *)

Section Singletons.
Context {B : Type} {C : Cat} {R : Ty B → C}
    {J : Fct (RenamingCat B) C} (P : HasTuples R J).

Definition only_var {Γ : Ctx B} {A : Ty B} (x : Var Γ A)
  : Ren Γ (∅ ▻ A).
Proof.
  intros U [v|v]; destruct v. exact x.
Defined.

Definition singleton_tuple (A : Ty B)
  : Hom (R A) (J (∅ ▻ A)).
Proof.
  apply (assemble P). intros U [v|v]; destruct v. exact id.
Defined.

Lemma singleton_project (A : Ty B)
  : project_var P (∅ ▻ A) A 𝟘 ∘ singleton_tuple A ≈ id.
Proof. unfold singleton_tuple. rewrite assemble_β. reflexivity. Qed.

Lemma singleton_select {Γ : Ctx B} {A : Ty B} (x : Var Γ A)
  : singleton_tuple A ∘ project_var P Γ A x ≈ fmap J (only_var x).
Proof.
  apply (project_ext P). intros U [v|v]; destruct v.
  rewrite <- comp_assoc, singleton_project, comp_id_l,
    project_rename. reflexivity.
Qed.

End Singletons.

(** Reading a transformation at one variable inverts tupling. *)

(** 在单变量处读取变换是组装元组的逆操作。 *)

Section Components.
Context {B : Type} {C : Cat} {R S : Ty B → C}
    {J K : Fct (RenamingCat B) C}
    (P : HasTuples R J) (Q : HasTuples S K).

Definition at_type (α : J ⇒ K) (A : Ty B)
  : Hom (R A) (S A)
  := project_var Q (∅ ▻ A) A 𝟘 ∘ α (∅ ▻ A) ∘ singleton_tuple P A.

Lemma at_type_law (α : J ⇒ K)
  : tuple_law P Q (at_type α) α.
Proof.
  intros Γ A x. unfold at_type.
  rewrite !comp_assoc, (singleton_select P x), (nat_naturality α),
    <- comp_assoc, (project_rename Q). reflexivity.
Qed.

Lemma at_type_tuple (a : ∀ A, Hom (R A) (S A)) A
  : at_type (TupleN P Q a) A ≈ a A.
Proof.
  unfold at_type. rewrite tuple_canonical, comp_assoc,
    singleton_project. apply comp_id_r.
Qed.

End Components.
