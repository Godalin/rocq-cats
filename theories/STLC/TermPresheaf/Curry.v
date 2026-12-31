From Cats Require Import
  STLC.TermPresheaf.Core
  STLC.TermPresheaf.Representation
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

(** * Currying with a Representable Parameter *)

(** * 带可表参数的柯里化 *)

Section TermPresheafCurry.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.

(** ** Application and universal-context recovery

    Use actual full-substitution term presheaves in a common Hom ambient
    bound. The equality bound remains separate. Only a singleton term
    presheaf is allowed as parameter; this is not an exponential claim
    for arbitrary presheaves or for the original relation model. *)

(** ** 应用与通用上下文恢复

    在共同 Hom 环境界中使用实际全代换项预层，相等界仍独立。
    参数仅取单变量项预层；不对任意预层或原关系模型作指数断言。 *)

Section TermRepresentableCurry.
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

(** ** Parameter substitution and result maps

    Use the accepted representable-parameter correspondence at its same
    common Hom bound. Evaluation equations determine the comparisons by
    its existing uniqueness theorem. This does not enlarge the parameter
    class or change any semantic model. *)

(** ** 参数代入与结果映射

    在同一共同 Hom 界使用已接收的可表参数对应，求值方程通过其已有唯一性
    决定比较。不扩大参数类别，也不改变任何语义模型。 *)

Section TermCurryNaturality.
Let N := FctCat (C^op) SetCat@{b e _ l}.

(** Postcompose a function's actual result, using the selected original
    lambda transpose rather than selecting another function representation. *)

(** 用选定的原 λ 转置后合成函数的实际结果，不另选函数表示。 *)

Definition TermCodomainMapN (A U V : Ty B) (g : P U ⇒ P V)
  : P (ty_arr A U) ⇒ P (ty_arr A V)
  := TermRepresentableCurryN (ty_arr A U) A V (g ∘Nv TermApplicationN A U).

(** The accepted beta law describes application of the mapped function. *)

(** 已接收 β 律描述映射后函数的应用。 *)

Lemma term_codomain_map_β (A U V : Ty B) (g : P U ⇒ P V)
    {Γ : Ctx B} (f : Tm Γ (ty_arr A U)) (a : Tm Γ A)
  : TmEq@{b e _} (tm_app (TermCodomainMapN A U V g Γ f) a) (g Γ (tm_app f a)).
Proof.
  exact (term_representable_curry_β (ty_arr A U) A V
    (g ∘Nv TermApplicationN A U) f a).
Qed.

(** Respectfulness follows from the already derived curry congruence. *)

(** 保相等性来自已导出的柯里化同余。 *)

Global Instance term_codomain_map_proper (A U V : Ty B)
  : Proper (NatEq ==> NatEq) (TermCodomainMapN A U V).
Proof.
  intros g h H.
  refine (term_representable_curry_proper (ty_arr A U) A V
    (g ∘Nv TermApplicationN A U) (h ∘Nv TermApplicationN A U) _).
  intros Γ [f a]. exact (H Γ (tm_app f a)).
Qed.

(** Mapping the identity is naturally the identity, although the stored
    syntax may still be eta expanded. *)

(** 映射恒等按自然相等为恒等，尽管存储语法仍可能作 η 展开。 *)

Lemma term_codomain_map_id (A U : Ty B)
  : TermCodomainMapN A U U IdN ≈N IdN.
Proof.
  symmetry. refine (term_representable_curry_unique (ty_arr A U) A U
    (IdN ∘Nv TermApplicationN A U) IdN _).
  intros Γ [f a]. reflexivity.
Qed.

(** Mapping a result composite agrees with composing the two selected maps. *)

(** 映射结果复合与复合两个选定映射一致。 *)

Lemma term_codomain_map_comp (A U V W : Ty B) (g : P U ⇒ P V) (h : P V ⇒ P W)
  : TermCodomainMapN A U W (h ∘Nv g) ≈N
      (TermCodomainMapN A V W h ∘Nv TermCodomainMapN A U V g).
Proof.
  symmetry. refine (term_representable_curry_unique (ty_arr A U) A W
    ((h ∘Nv g) ∘Nv TermApplicationN A U)
    (TermCodomainMapN A V W h ∘Nv TermCodomainMapN A U V g) _).
  intros Γ [f a].
  exact (tm_eq_trans
    (term_codomain_map_β A V W h (TermCodomainMapN A U V g Γ f) a)
    (func_proper (h Γ) _ _ (term_codomain_map_β A U V g f a))).
Qed.

(** Curry commutes with arbitrary natural changes of its term parameter. *)

(** 柯里化与项参数的任意自然变换交换。 *)

Lemma term_curry_parameter (Y Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (k : P Y ⇒ P Z)
  : TermRepresentableCurryN Y A U (α ∘Nv PointwiseProductN k IdN) ≈N
      (TermRepresentableCurryN Z A U α ∘Nv k).
Proof.
  symmetry. refine (term_representable_curry_unique Y A U
    (α ∘Nv PointwiseProductN k IdN) (TermRepresentableCurryN Z A U α ∘Nv k) _).
  intros Γ [y a]. exact (term_representable_curry_β Z A U α (k Γ y) a).
Qed.

(** The identity parameter path uses the original natural-composition unit. *)

(** 恒等参数路径使用原自然复合单位律。 *)

Lemma term_curry_parameter_id (Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U)
  : TermRepresentableCurryN Z A U (α ∘Nv PointwiseProductN IdN IdN) ≈N
      TermRepresentableCurryN Z A U α.
Proof.
  transitivity (TermRepresentableCurryN Z A U α ∘Nv IdN).
  - exact (term_curry_parameter Z Z A U α IdN).
  - exact (@comp_id_r N _ _ (TermRepresentableCurryN Z A U α)).
Qed.

(** A composite parameter has the same path as two successive changes;
    the associativity boundary is the existing functor-category law. *)

(** 复合参数与两次相继变换有相同路径，结合边界为已有函子范畴律。 *)

Lemma term_curry_parameter_comp (X Y Z A U : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (k : P Y ⇒ P Z) (j : P X ⇒ P Y)
  : TermRepresentableCurryN X A U (α ∘Nv PointwiseProductN (k ∘Nv j) IdN) ≈N
      ((TermRepresentableCurryN Z A U α ∘Nv k) ∘Nv j).
Proof.
  transitivity (TermRepresentableCurryN Z A U α ∘Nv (k ∘Nv j)).
  - exact (term_curry_parameter X Z A U α (k ∘Nv j)).
  - symmetry. exact (@comp_assoc N _ _ _ _ (TermRepresentableCurryN Z A U α) k j).
Qed.

(** Curry commutes with postcomposition of its result through the actual
    codomain map, without equality of the chosen lambda terms. *)

(** 柯里化通过实际余域映射与结果后合成交换，不要求选定 λ 项相等。 *)

Lemma term_curry_result (Z A U V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (g : P U ⇒ P V)
  : TermRepresentableCurryN Z A V (g ∘Nv α) ≈N
      (TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α).
Proof.
  symmetry. refine (term_representable_curry_unique Z A V (g ∘Nv α)
    (TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α) _).
  intros Γ [z a].
  exact (tm_eq_trans
    (term_codomain_map_β A U V g (TermRepresentableCurryN Z A U α Γ z) a)
    (func_proper (g Γ) _ _ (term_representable_curry_β Z A U α z a))).
Qed.

(** The mixed square retains the displayed vertical association. Parameter
    and result naturality compare its selected paths by natural equality,
    not equality of coherence witnesses. *)

(** 混合方形保留所示垂直结合；参数与结果自然性按自然相等比较选定路径，
    而非要求相干见证相等。 *)

Lemma term_curry_mixed (Y Z A U V : Ty B)
    (α : PointwiseProductF (P Z) (P A) ⇒ P U) (k : P Y ⇒ P Z) (g : P U ⇒ P V)
  : TermRepresentableCurryN Y A V ((g ∘Nv α) ∘Nv PointwiseProductN k IdN) ≈N
      ((TermCodomainMapN A U V g ∘Nv TermRepresentableCurryN Z A U α) ∘Nv k).
Proof.
  transitivity (TermRepresentableCurryN Z A V (g ∘Nv α) ∘Nv k).
  - exact (term_curry_parameter Y Z A V (g ∘Nv α) k).
  - apply nat_comp_proper; [exact (term_curry_result Z A U V α g) | reflexivity].
Qed.

End TermCurryNaturality.

End TermPresheafCurry.
