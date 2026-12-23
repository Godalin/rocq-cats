From Cats Require Import
  STLC.TermPresheaf
  STLC.SubstitutionRepresentation
  STLC.Exponential
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Product.Core
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Natural.
From Cats.Set.Category Require Import
  Core
  Product
  Hom.

(** * Transposition with a Representable Syntax Parameter *)

(** * 带可表语法参数的转置 *)

(** ** Application and universal-context recovery

    Use actual full-substitution term presheaves in a common Hom ambient
    bound. The equality bound remains separate. Only a singleton term
    presheaf is allowed as parameter; this is not an exponential claim
    for arbitrary presheaves or for the original relation model. *)

(** ** 应用与通用上下文恢复

    在共同 Hom 环境界中使用实际全代换项预层，相等界仍独立。
    参数仅取单变量项预层；不对任意预层或原关系模型作指数断言。 *)

Section TermRepresentableCurry.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.
Local Instance term_products : HasProduct SetCat@{b e _ l} := SetCat_HasProduct.
Local Open Scope stlc_ctx_scope.
Local Open Scope stlc_var_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_sub_scope.

(** Actual application commutes with all substitutions. *)

(** 实际应用与全部代换交换。 *)

Program Definition TermApplicationN (A U : Ty B)
  : PointwiseProductF (P (ty_arr A U)) (P A) ⇒ P U
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func z := tm_app (fst z) (snd z)|}|}
    {|nat_naturality := _|}.
Next Obligation. intros [f a] [g v] [H K]. apply tm_eq_app; assumption. Qed.
Next Obligation. intros [g v]. reflexivity. Qed.

Context (Z A U : Ty B).
Let ΓZ : Ctx B := ∅ ▻ Z.
Let ΓZA : Ctx B := ΓZ ▻ A.
Let z0 : Var ΓZA Z := ↑v 𝟘.
Let a0 : Var ΓZA A := 𝟘.
Let Q := PointwiseProductF (P Z) (P A).

(** Assign arbitrary terms to the two universal variables. *)

(** 将任意项赋给两个通用变量。 *)

Definition term_binary_sub {Δ : Ctx B} (z : Tm Δ Z) (a : Tm Δ A) : Sub Δ ΓZA
  := sub_empty ▻Sub z ▻Sub a.

(** Read a binary natural map at all assignments into its universal context.
    The target singleton view is the already accepted assignment interface. *)

(** 在到通用上下文的全部赋值处读取二元自然映射，目标单变量视图使用已接收赋值接口。 *)

Program Definition TermBinaryAssignmentsN (α : Q ⇒ P U)
  : SubstitutionSyntaxN@{b e l _ _ _ _} ΓZA U
  := MakeNat
    {|nt Δ := MakeFunS_resp
        {|resp_func σ := sub_empty ▻Sub (α Δ (σ Z z0, σ A a0))|}|}
    {|nat_naturality := _|}.
Next Obligation.
  intros σ τ H V [x | x]; [destruct x | destruct x].
  apply (func_proper (α Δ)); split; apply H.
Qed.
Next Obligation.
  intros σ V [x | x]; [destruct x | destruct x].
  exact (nat_naturality α f (σ Z z0, σ A a0)).
Qed.

(** Respectfulness of the assignment interface follows componentwise from
    the specified natural equality of the binary maps. *)

(** 赋值接口的保相等性逐分量来自二元映射的指定自然相等。 *)

Global Instance term_binary_assignments_proper
  : Proper (NatEq ==> NatEq) TermBinaryAssignmentsN.
Proof.
  intros α β H Δ σ V [x | x]; [destruct x | destruct x].
  exact (H Δ (σ Z z0, σ A a0)).
Qed.

(** Reuse the original syntactic transpose, retaining its actual lambda. *)

(** 复用原语法转置，保留其实际 λ 项。 *)

Definition term_representable_transpose (α : Q ⇒ P U)
  : Sub ΓZ (∅ ▻ (ty_arr A U))
  := substitution_syntax_transpose (TermBinaryAssignmentsN α).

(** The original transpose is respectful by the same term congruence. *)

(** 原转置由同一项同余保持相等。 *)

Global Instance term_representable_transpose_proper
  : Proper (NatEq ==> SubTmEq@{b e _}) term_representable_transpose.
Proof.
  intros α β H V [x | x]; [destruct x | destruct x].
  apply tm_eq_lam. exact (H ΓZA (# z0, # a0)).
Qed.

(** Apply the selected transpose to the actual parameter term through the
    existing singleton Hom comparison. *)

(** 通过已有单变量 Hom 比较，将选定转置作用于实际参数项。 *)

Definition TermRepresentableCurryN (α : Q ⇒ P U) : P Z ⇒ P (ty_arr A U)
  := SingletonTermN (ty_arr A U) ∘Nv
      (@nt_comp_post C ΓZ (∅ ▻ (ty_arr A U)) (term_representable_transpose α) ∘Nv
        TermSingletonN Z).

(** Binary naturality recovers each actual pair of terms from the universal
    pair; the specified beta/eta relation is not replaced by native equality. *)

(** 二元自然性从通用项对恢复每个实际项对；指定 βη 关系不替换为原生相等。 *)

Lemma term_binary_reconstruct (α : Q ⇒ P U) {Δ : Ctx B} (z : Tm Δ Z) (a : Tm Δ A)
  : TmEq@{b e _} ((α ΓZA (# z0, # a0))[term_binary_sub z a]) (α Δ (z,a)).
Proof. exact (symmetry (nat_naturality α (term_binary_sub z a) (# z0, # a0))). Qed.

(** Weakening followed by the binary assignment simply substitutes the
    parameter term into the old singleton context. *)

(** 弱化后作二元赋值，等于把参数项代入原单变量上下文。 *)

Lemma term_weaken_binary_sub {Δ : Ctx B} {T : Ty B}
    (t : Tm ΓZ T) (z : Tm Δ Z) (a : Tm Δ A)
  : t⟨(@ren_weaken B ΓZ A)⟩[term_binary_sub z a] = t[sub_empty ▻Sub z].
Proof.
  rewrite subst_rename. apply subst_ext.
  intros V [x | x]; [destruct x | destruct x]. reflexivity.
Qed.

(** The original transpose beta equation gives actual application at every
    pair of terms, using only binary naturality for reconstruction. *)

(** 原转置 β 方程在每个实际项对处给出应用，仅用二元自然性作重构。 *)

Lemma term_representable_curry_β (α : Q ⇒ P U)
    {Δ : Ctx B} (z : Tm Δ Z) (a : Tm Δ A)
  : TmEq@{b e _} (tm_app (TermRepresentableCurryN α Δ z) a) (α Δ (z,a)).
Proof.
  pose proof (substitution_syntax_transpose_β (TermBinaryAssignmentsN α) U var_zero) as H.
  pose proof (singleton_eval_comp (term_representable_transpose α) U var_zero) as K.
  pose proof (tm_eq_trans (tm_eq_sym K) H) as E.
  change (TmEq@{b e _}
    (tm_app ((term_representable_transpose α (ty_arr A U) var_zero)⟨(@ren_weaken B ΓZ A)⟩) (# a0))
    (α ΓZA (# z0, # a0))) in E.
  pose proof (tm_eq_subst E Δ (term_binary_sub z a)) as S.
  change (TmEq@{b e _}
    (tm_app (((term_representable_transpose α (ty_arr A U) var_zero)⟨(@ren_weaken B ΓZ A)⟩)
      [term_binary_sub z a]) a)
    ((α ΓZA (# z0, # a0))[term_binary_sub z a])) in S.
  rewrite term_weaken_binary_sub in S.
  exact (tm_eq_trans S (term_binary_reconstruct α z a)).
Qed.

(** Package the same beta equation as specified natural equality. *)

(** 将同一 β 方程打包为指定自然相等。 *)

Lemma term_representable_curry_nat_β (α : Q ⇒ P U)
  : (TermApplicationN A U ∘Nv PointwiseProductN (TermRepresentableCurryN α) IdN) ≈N α.
Proof. intros Δ [z a]. exact (term_representable_curry_β α z a). Qed.

(** Every parameter-natural map is reconstructed from its actual term at
    the singleton variable, directly by naturality. *)

(** 每个参数自然映射由单变量处的实际项通过自然性重构。 *)

Lemma term_parameter_reconstruct (k : P Z ⇒ P (ty_arr A U))
    {Δ : Ctx B} (z : Tm Δ Z)
  : TmEq@{b e _} ((k ΓZ (# var_zero))[sub_empty ▻Sub z]) (k Δ z).
Proof. exact (symmetry (nat_naturality k (sub_empty ▻Sub z) (# var_zero))). Qed.

(** In the fresh extension, a singleton substitution agrees with weakening. *)

(** 在新鲜扩充中，单变量代换与弱化一致。 *)

Lemma term_singleton_weaken {T : Ty B} (t : Tm ΓZ T)
  : t⟨(@ren_weaken B ΓZ A)⟩ = t[sub_empty ▻Sub (# z0)].
Proof.
  rewrite <- subst_ren. apply subst_ext.
  intros V [x | x]; [destruct x | destruct x]. reflexivity.
Qed.

(** Uniqueness reduces an arbitrary natural candidate to its actual term,
    then invokes the already accepted original transpose uniqueness. *)

(** 唯一性把任意自然候选归约到其实际项，再调用已接收原转置唯一性。 *)

Lemma term_representable_curry_unique (α : Q ⇒ P U) (k : P Z ⇒ P (ty_arr A U))
    (H : (TermApplicationN A U ∘Nv PointwiseProductN k IdN) ≈N α)
  : k ≈N TermRepresentableCurryN α.
Proof.
  pose (t := k ΓZ (# var_zero)).
  pose (h := sub_empty ▻Sub t).
  assert (K : SubTmEq@{b e _}
    (singleton_eval A U ∘Sub
      @cross C (CtxCat_HasProduct B) ΓZ (∅ ▻ A) (∅ ▻ (ty_arr A U)) (∅ ▻ A) h sub_id)
    (substitution_syntax_term (TermBinaryAssignmentsN α))).
  { transitivity (sub_empty ▻Sub (tm_app (t⟨(@ren_weaken B ΓZ A)⟩) (# a0))).
    - exact (singleton_eval_comp h).
    - intros V [x | x]; [destruct x | destruct x].
      transitivity (tm_app (k ΓZA (# z0)) (# a0)).
      + apply tm_eq_app; [|reflexivity].
        rewrite term_singleton_weaken. exact (term_parameter_reconstruct k (# z0)).
      + exact (H ΓZA (# z0, # a0)). }
  pose proof (substitution_syntax_transpose_unique (TermBinaryAssignmentsN α) h K) as L.
  intros Δ z. transitivity (t[sub_empty ▻Sub z]).
  - symmetry. exact (term_parameter_reconstruct k z).
  - exact (tm_eq_subst (L (ty_arr A U) var_zero) Δ (sub_empty ▻Sub z)).
Qed.

(** Re-transposing evaluation of a natural candidate returns that candidate,
    as natural equality rather than equality of its stored laws. *)

(** 对自然候选的求值再转置，按自然相等恢复候选，而非比较其存储定律相等。 *)

Lemma term_representable_curry_η (k : P Z ⇒ P (ty_arr A U))
  : k ≈N TermRepresentableCurryN
      (TermApplicationN A U ∘Nv PointwiseProductN k IdN).
Proof.
  refine (term_representable_curry_unique
    (TermApplicationN A U ∘Nv PointwiseProductN k IdN) k _).
  reflexivity.
Qed.

(** Respectfulness is derived from the original syntax congruence and does
    not impose any extra field on the binary natural map. *)

(** 保相等性由原语法同余导出，不对二元自然映射增加字段要求。 *)

Global Instance term_representable_curry_proper
  : Proper (NatEq ==> NatEq) TermRepresentableCurryN.
Proof.
  intros α β H Δ z.
  change (TmEq@{b e _}
    ((tm_lam (α ΓZA (# z0, # a0)))[sub_empty ▻Sub z])
    ((tm_lam (β ΓZA (# z0, # a0)))[sub_empty ▻Sub z])).
  apply tm_eq_subst. apply tm_eq_lam. exact (H ΓZA (# z0, # a0)).
Qed.

End TermRepresentableCurry.
