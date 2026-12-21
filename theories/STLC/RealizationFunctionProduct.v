From Cats Require Export
  STLC.RealizationProductCodomain.
From Cats Require Import
  STLC.LogicalRelation
  Cat.Presheaf.Kripke
  STLC.CategoricalGluing
  Cat.Exponential.Product
  Cat.Exponential.Comparison
  Cat.Exponential.Transport
  Cat.Exponential.Terminal
  Cat.Exponential.Core
  Cat.Core
  Cat.Natural
  Cat.Diagram.Core
  Cat.Terminal
  Cat.Induced
  Cat.Isomorphism
  Cat.Product.Transport
  Cat.Product.Core
  Cat.Comma.Isomorphism
  Cat.Gluing.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Functor.Cartesian
  Instance.Set.Core
  Instance.Set.Lift
  Instance.Set.Product
  Instance.Set.Terminal.

(** * Functions into Products of the Original Relation Family

    Decompose actual functions by projection and reassemble them by pairing.
    Specify both syntax and semantic operations and retain relatedness. *)

(** * 原关系族中到积的函数

    用投影分解实际函数，以配对重组。显式给出语法与语义运算，并保留关联性。 *)

Local Open Scope stlc_ty_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_ren_scope.

(** ** The Original Objects and Their Selected Projections

    Bind each original categorical relation object once and read its
    actual projections. Semantic and equation bounds remain independent;
    no reconstructed functor or commuting-law records are compared. *)

(** ** 原对象及其选定投影

    绑定每个原范畴关系对象并读取其实际投影。语义与等式界限保持独立；
    不比较重建的函子或交换律记录。 *)

Section RealizationFunctionProduct.
Universes b r s l e u p.
Constraint b <= e.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
Local Instance pointwise_products : HasProduct P
  := @FctCat_HasProduct _ _ SetCat_HasProduct.
Local Instance pointwise_terminal : HasTerminal P
  := @FctCat_HasTerminal _ _ SetCat_HasTerminal.
Let G := Gluing (@IdF P).
Let O (A : Ty B) : Ob G := NormalizationRelationOb@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _} A.
Let S (A : Ty B) := comma_right_ob (O A).
Let R (A : Ty B) := comma_left_ob (O A).
Let products (X Y : P) := @product_universal P pointwise_products X Y.
Local Instance gluing_products : HasProduct G := Gluing_HasProduct IdF products.
Local Instance gluing_terminal : HasTerminal G := Gluing_HasTerminal IdF.

(** ** Syntax Operations and Their Equations

    Work at the original equation bound. Every function comparison uses
    beta/eta equality, not native equality of terms or substitutions. *)

(** ** 语法运算及其方程

    使用原等式界。每个函数比较均用 βη 相等，而非项或替换的原生相等。 *)

Definition function_fst_tm {Γ : Ctx B} {A U V : Ty B}
    (t : Tm Γ (ty_arr A (ty_prod U V))) : Tm Γ (ty_arr A U)
  := tm_lam (tm_fst (tm_app (rename t ren_weaken) (tm_var var_zero))).

(** The second projection observes the same future application. *)

(** 第二投影观察同一次未来应用。 *)

Definition function_snd_tm {Γ : Ctx B} {A U V : Ty B}
    (t : Tm Γ (ty_arr A (ty_prod U V))) : Tm Γ (ty_arr A V)
  := tm_lam (tm_snd (tm_app (rename t ren_weaken) (tm_var var_zero))).

(** Pair two function results under one binder. *)

(** 在同一个绑定变量之下配对两个函数的结果。 *)

Definition function_pair_tm {Γ : Ctx B} {A U V : Ty B}
    (f : Tm Γ (ty_arr A U)) (g : Tm Γ (ty_arr A V))
  : Tm Γ (ty_arr A (ty_prod U V))
  := tm_lam (tm_pair (tm_app (rename f ren_weaken) (tm_var var_zero))
      (tm_app (rename g ren_weaken) (tm_var var_zero))).

(** Beta at any future world computes the first observation. *)

(** 任意未来世界处的 β 计算首观察。 *)

Lemma function_fst_beta {Γ Δ : Ctx B} {A U V : Ty B}
    (t : Tm Γ (ty_arr A (ty_prod U V))) (ρ : Ren Δ Γ) (a : Tm Δ A)
  : TmEq@{b e _} (tm_app (rename (function_fst_tm t) ρ) a)
      (tm_fst (tm_app (rename t ρ) a)).
Proof.
  unfold function_fst_tm. eapply tm_eq_trans; [apply tm_eq_function_β |].
  apply tm_eq_of_eq. cbn. rewrite rename_weaken, subst_weaken_single. reflexivity.
Qed.

(** Beta at any future world computes the second observation. *)

(** 任意未来世界处的 β 计算第二观察。 *)

Lemma function_snd_beta {Γ Δ : Ctx B} {A U V : Ty B}
    (t : Tm Γ (ty_arr A (ty_prod U V))) (ρ : Ren Δ Γ) (a : Tm Δ A)
  : TmEq@{b e _} (tm_app (rename (function_snd_tm t) ρ) a)
      (tm_snd (tm_app (rename t ρ) a)).
Proof.
  unfold function_snd_tm. eapply tm_eq_trans; [apply tm_eq_function_β |].
  apply tm_eq_of_eq. cbn. rewrite rename_weaken, subst_weaken_single. reflexivity.
Qed.

(** Beta computes both results while preserving the common argument. *)

(** β 计算两个结果，并保留共用实参。 *)

Lemma function_pair_beta {Γ Δ : Ctx B} {A U V : Ty B}
    (f : Tm Γ (ty_arr A U)) (g : Tm Γ (ty_arr A V))
    (ρ : Ren Δ Γ) (a : Tm Δ A)
  : TmEq@{b e _} (tm_app (rename (function_pair_tm f g) ρ) a)
      (tm_pair (tm_app (rename f ρ) a) (tm_app (rename g ρ) a)).
Proof.
  unfold function_pair_tm. eapply tm_eq_trans; [apply tm_eq_function_β |].
  apply tm_eq_of_eq. cbn. rewrite !rename_weaken, !subst_weaken_single. reflexivity.
Qed.

(** Fresh-variable application detects specified function equality. *)

(** 新鲜变量处的应用检测指定函数相等。 *)

Local Lemma function_tm_ext {Γ : Ctx B} {A U : Ty B}
    (f g : Tm Γ (ty_arr A U))
    (H : TmEq@{b e _} (tm_app (rename f ren_weaken) (tm_var var_zero))
      (tm_app (rename g ren_weaken) (tm_var var_zero))) : TmEq@{b e _} f g.
Proof.
  transitivity (tm_lam (tm_app (rename f ren_weaken) (tm_var var_zero))).
  - symmetry. apply tm_eq_function_η.
  - transitivity (tm_lam (tm_app (rename g ren_weaken) (tm_var var_zero))).
    + apply tm_eq_lam. exact H.
    + apply tm_eq_function_η.
Qed.

(** Product eta and function eta reassemble one original function. *)

(** 积 η 与函数 η 重组原函数。 *)

Lemma function_product_eta {Γ : Ctx B} {A U V : Ty B}
    (t : Tm Γ (ty_arr A (ty_prod U V)))
  : TmEq@{b e _} (function_pair_tm (function_fst_tm t) (function_snd_tm t)) t.
Proof.
  apply function_tm_ext. eapply tm_eq_trans; [apply function_pair_beta |].
  transitivity (tm_pair
    (tm_fst (tm_app (rename t ren_weaken) (tm_var var_zero)))
    (tm_snd (tm_app (rename t ren_weaken) (tm_var var_zero)))).
  - apply tm_eq_pair; [apply function_fst_beta | apply function_snd_beta].
  - apply tm_eq_product_η.
Qed.

(** The first observation of a reassembled function is the first input. *)

(** 重组函数的首观察为首输入。 *)

Lemma function_product_beta1 {Γ : Ctx B} {A U V : Ty B}
    (f : Tm Γ (ty_arr A U)) (g : Tm Γ (ty_arr A V))
  : TmEq@{b e _} (function_fst_tm (function_pair_tm f g)) f.
Proof.
  apply function_tm_ext. eapply tm_eq_trans; [apply function_fst_beta |].
  transitivity (tm_fst (tm_pair
    (tm_app (rename f ren_weaken) (tm_var var_zero))
    (tm_app (rename g ren_weaken) (tm_var var_zero)))).
  - apply tm_eq_fst. apply function_pair_beta.
  - apply tm_eq_product_β1.
Qed.

(** The second observation of a reassembled function is the second input. *)

(** 重组函数的第二观察为第二输入。 *)

Lemma function_product_beta2 {Γ : Ctx B} {A U V : Ty B}
    (f : Tm Γ (ty_arr A U)) (g : Tm Γ (ty_arr A V))
  : TmEq@{b e _} (function_snd_tm (function_pair_tm f g)) g.
Proof.
  apply function_tm_ext. eapply tm_eq_trans; [apply function_snd_beta |].
  transitivity (tm_snd (tm_pair
    (tm_app (rename f ren_weaken) (tm_var var_zero))
    (tm_app (rename g ren_weaken) (tm_var var_zero)))).
  - apply tm_eq_snd. apply function_pair_beta.
  - apply tm_eq_product_β2.
Qed.

(** ** Semantic Operations and Realization

    Project or pair the existing future-world applications. Their stored
    respectfulness and reindexing equations supply the corresponding laws. *)

(** ** 语义运算与实现关系

    投影或配对既有未来世界应用，使用所存保相等性与重索引方程给出相应定律。 *)

Local Lemma sem_product_fst_eq {Γ : Ctx B} {U V : Ty B}
    (x y : SemF (ty_prod U V) Γ) (h : x ≈S y) : fst x ≈S fst y.
Proof. destruct x as [x1 x2], y as [y1 y2]. exact (fst h). Qed.

Local Lemma sem_product_snd_eq {Γ : Ctx B} {U V : Ty B}
    (x y : SemF (ty_prod U V) Γ) (h : x ≈S y) : snd x ≈S snd y.
Proof. destruct x as [x1 x2], y as [y1 y2]. exact (snd h). Qed.

Local Lemma sem_product_eta {Γ : Ctx B} {U V : Ty B}
    (x : SemF (ty_prod U V) Γ) : (fst x, snd x) ≈S x.
Proof. destruct x as [x1 x2]. split; reflexivity. Qed.

(** Project the first future result, retaining the original function as input. *)

(** 投影首个未来结果，将原函数保留为输入。 *)

Program Definition function_fst_value {Γ : Ctx B} {A U V : Ty B}
    (v : SemF (ty_arr A (ty_prod U V)) Γ)
  : SemF (ty_arr A U) Γ
  := MakeKripkeFunction
    {|kripke_apply Δ ρ a := fst (v Δ ρ a)|}
    {|kripke_apply_proper := _; kripke_naturality := _|}.
Next Obligation.
  intros ρ τ h a c k.
  apply sem_product_fst_eq. apply kripke_apply_proper; assumption.
Qed.
Next Obligation.
  exact (sem_product_fst_eq _ _
    (kripke_naturality (hasKripkeApply := v) f g x)).
Qed.

(** The first function observation preserves realization by beta transport. *)

(** 首个函数观察通过 β 运输保持实现关系。 *)

Definition function_fst_realizes {Γ : Ctx B} {A U V : Ty B}
    (t : Tm Γ (ty_arr A (ty_prod U V))) (v : SemF (ty_arr A (ty_prod U V)) Γ)
    (h : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (ty_arr A (ty_prod U V)) Γ t v)
  : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (ty_arr A U) Γ (function_fst_tm t) (function_fst_value v).
Proof.
  intros Δ ρ a w k.
  exact (realizes_tm_eq U Δ _ _ _ (tm_eq_sym (function_fst_beta t ρ a))
    (fst (h Δ ρ a w k))).
Defined.

(** Project the second future result, retaining the original function as input. *)

(** 投影第二个未来结果，将原函数保留为输入。 *)

Program Definition function_snd_value {Γ : Ctx B} {A U V : Ty B}
    (v : SemF (ty_arr A (ty_prod U V)) Γ)
  : SemF (ty_arr A V) Γ
  := MakeKripkeFunction
    {|kripke_apply Δ ρ a := snd (v Δ ρ a)|}
    {|kripke_apply_proper := _; kripke_naturality := _|}.
Next Obligation.
  intros ρ τ h a c k.
  apply sem_product_snd_eq. apply kripke_apply_proper; assumption.
Qed.
Next Obligation.
  exact (sem_product_snd_eq _ _
    (kripke_naturality (hasKripkeApply := v) f g x)).
Qed.

(** The second function observation preserves realization by beta transport. *)

(** 第二个函数观察通过 β 运输保持实现关系。 *)

Definition function_snd_realizes {Γ : Ctx B} {A U V : Ty B}
    (t : Tm Γ (ty_arr A (ty_prod U V))) (v : SemF (ty_arr A (ty_prod U V)) Γ)
    (h : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (ty_arr A (ty_prod U V)) Γ t v)
  : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (ty_arr A V) Γ (function_snd_tm t) (function_snd_value v).
Proof.
  intros Δ ρ a w k.
  exact (realizes_tm_eq V Δ _ _ _ (tm_eq_sym (function_snd_beta t ρ a))
    (snd (h Δ ρ a w k))).
Defined.

(** Pair future results without comparing their coherence records. *)

(** 配对未来结果，不比较其相干性记录。 *)

Program Definition function_pair_value {Γ : Ctx B} {A U V : Ty B}
    (v : SemF (ty_arr A U) Γ) (w : SemF (ty_arr A V) Γ)
  : SemF (ty_arr A (ty_prod U V)) Γ
  := MakeKripkeFunction
    {|kripke_apply Δ ρ a := (v Δ ρ a, w Δ ρ a)|}
    {|kripke_apply_proper := _; kripke_naturality := _|}.
Next Obligation.
  intros ρ τ h a c k. split; apply kripke_apply_proper; assumption.
Qed.
Next Obligation. split.
  - exact (kripke_naturality (hasKripkeApply := v) f g x).
  - exact (kripke_naturality (hasKripkeApply := w) f g x).
Qed.

(** Realization of the pair uses the two supplied witnesses at the same
    future world and argument, then transports the beta equation. *)

(** 配对实现在同一未来世界与实参处使用两个给定见证，再运输 β 方程。 *)

Definition function_pair_realizes {Γ : Ctx B} {A U V : Ty B}
    (f : Tm Γ (ty_arr A U)) (g : Tm Γ (ty_arr A V))
    (v : SemF (ty_arr A U) Γ) (w : SemF (ty_arr A V) Γ)
    (h : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (ty_arr A U) Γ f v) (k : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (ty_arr A V) Γ g w)
  : Realizes@{b r s l e
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} (ty_arr A (ty_prod U V)) Γ (function_pair_tm f g) (function_pair_value v w).
Proof.
  intros Δ ρ a c q.
  refine (realizes_tm_eq (ty_prod U V) Δ _ _ _
    (tm_eq_sym (function_pair_beta f g ρ a)) _).
  split.
  - exact (realizes_tm_eq U Δ _ _ _ (tm_eq_sym (tm_eq_product_β1 _ _)) (h Δ ρ a c q)).
  - exact (realizes_tm_eq V Δ _ _ _ (tm_eq_sym (tm_eq_product_β2 _ _)) (k Δ ρ a c q)).
Defined.


(** ** Natural Maps of the Actual Diagrams

    Use the original diagram endpoints throughout. Equality sees stored
    syntax and values, while every carrier still contains its membership. *)

(** ** 实际图式的自然映射

    始终使用原图式端点。相等观察所存语法和值，而每个载体仍含隶属见证。 *)

Program Definition FunctionProductSyntaxN (A U V : Ty B)
  : S (ty_arr A (ty_prod U V)) ⇒ PointwiseProductF (S (ty_arr A U)) (S (ty_arr A V))
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func t :=
          (Lift (function_fst_tm (lower t)), Lift (function_snd_tm (lower t)))
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros [t] [u] [h]. split; refine {|lower := _|}.
  - apply tm_eq_lam. apply tm_eq_fst. apply tm_eq_app; [apply tm_eq_rename; exact h | reflexivity].
  - apply tm_eq_lam. apply tm_eq_snd. apply tm_eq_app; [apply tm_eq_rename; exact h | reflexivity].
Qed.
Next Obligation.
  intros [t]. split; refine {|lower := _|}; apply tm_eq_of_eq;
    unfold function_fst_tm, function_snd_tm; cbn; rewrite rename_weaken; reflexivity.
Qed.

(** Reassemble both syntactic components under their common input binder. *)

(** 在共用输入绑定变量之下重组两个语法分量。 *)

Program Definition FunctionProductSyntaxInvN (A U V : Ty B)
  : PointwiseProductF (S (ty_arr A U)) (S (ty_arr A V)) ⇒ S (ty_arr A (ty_prod U V))
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
          Lift (function_pair_tm (lower (fst z)) (lower (snd z)))
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros [[f] [g]] [[f'] [g']] [[hf] [hg]]. refine {|lower := _|}.
  apply tm_eq_lam. apply tm_eq_pair; apply tm_eq_app;
    try reflexivity; apply tm_eq_rename; assumption.
Qed.
Next Obligation.
  intros [[ft] [gt]]. refine {|lower := _|}. apply tm_eq_of_eq.
  unfold function_pair_tm. cbn. rewrite !rename_weaken. reflexivity.
Qed.

(** Decompose one related function and transport its two observations. *)

(** 分解一个相关函数，并运输其两个观察。 *)

Program Definition FunctionProductN (A U V : Ty B)
  : R (ty_arr A (ty_prod U V)) ⇒ PointwiseProductF (R (ty_arr A U)) (R (ty_arr A V))
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
          (((Lift (function_fst_tm (lower (fst z.1))),
              Lift (function_fst_value (lower (snd z.1)))); _),
           ((Lift (function_snd_tm (lower (fst z.1))),
              Lift (function_snd_value (lower (snd z.1)))); _))
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  exact (@function_fst_realizes Γ A U V _ _ z.2).
Defined.
Next Obligation.
  exact (@function_snd_realizes Γ A U V _ _ z.2).
Defined.
Next Obligation.
  intros [[[t] [v]] h] [[[u] [w]] k] [[ht] [hv]]. split; split; refine {|lower := _|}.
  - apply tm_eq_lam. apply tm_eq_fst. apply tm_eq_app; [apply tm_eq_rename; exact ht | reflexivity].
  - intros Δ ρ a. exact (sem_product_fst_eq _ _ (hv Δ ρ a)).
  - apply tm_eq_lam. apply tm_eq_snd. apply tm_eq_app; [apply tm_eq_rename; exact ht | reflexivity].
  - intros Δ ρ a. exact (sem_product_snd_eq _ _ (hv Δ ρ a)).
Qed.
Next Obligation.
  intros [[[t] [v]] h]. split; split; refine {|lower := _|}.
  - apply tm_eq_of_eq. unfold function_fst_tm. cbn. rewrite rename_weaken. reflexivity.
  - intros Δ ρ a. reflexivity.
  - apply tm_eq_of_eq. unfold function_snd_tm. cbn. rewrite rename_weaken. reflexivity.
  - intros Δ ρ a. reflexivity.
Qed.

(** Reassemble the two related functions, preserving both input witnesses. *)

(** 重组两个相关函数，保留两个输入见证。 *)

Program Definition FunctionProductInvN (A U V : Ty B)
  : PointwiseProductF (R (ty_arr A U)) (R (ty_arr A V)) ⇒ R (ty_arr A (ty_prod U V))
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
          ((Lift (function_pair_tm (lower (fst (fst z).1)) (lower (fst (snd z).1))),
            Lift (function_pair_value (lower (snd (fst z).1)) (lower (snd (snd z).1)))); _)
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  exact (@function_pair_realizes Γ A U V _ _ _ _ (fst z).2 (snd z).2).
Defined.
Next Obligation.
  intros [[[[f] [v]] h] [[[g] [w]] k]] [[[[f'] [v']] h'] [[[g'] [w']] k']]
    [[[hf] [hv]] [[hg] [hw]]]. split; refine {|lower := _|}.
  - apply tm_eq_lam. apply tm_eq_pair; apply tm_eq_app;
      try reflexivity; apply tm_eq_rename; assumption.
  - intros Δ ρ a. split; [exact (hv Δ ρ a) | exact (hw Δ ρ a)].
Qed.
Next Obligation.
  intros [[[[ft] [v]] h] [[[gt] [w]] k]]. split; refine {|lower := _|}.
  - apply tm_eq_of_eq. unfold function_pair_tm. cbn. rewrite !rename_weaken. reflexivity.
  - intros Δ ρ a. split; reflexivity.
Qed.

(** ** Specified Inverses and the Complete Gluing Comparison

    Inverse laws observe values only, never equality of stored witnesses. *)

(** ** 指定逆与完整粘合比较

    互逆律只观察值，从不比较所存见证相等。 *)

Lemma function_product_syntax_inv_l (A U V : Ty B)
  : (FunctionProductSyntaxInvN A U V ∘Nv FunctionProductSyntaxN A U V) ≈N IdN.
Proof. intros Γ [t]. refine {|lower := _|}. apply function_product_eta. Qed.

(** The two syntax observations recover both supplied functions. *)

(** 两个语法观察恢复两个给定函数。 *)

Lemma function_product_syntax_inv_r (A U V : Ty B)
  : (FunctionProductSyntaxN A U V ∘Nv FunctionProductSyntaxInvN A U V) ≈N IdN.
Proof. intros Γ [[ft] [gt]]. split; refine {|lower := _|}.
  - apply function_product_beta1.
  - apply function_product_beta2.
Qed.

(** The syntax isomorphism saves the specified abstraction maps. *)

(** 语法同构保存指定抽象映射。 *)

Definition function_product_syntax_iso (A U V : Ty B)
  : S (ty_arr A (ty_prod U V)) ≅N PointwiseProductF (S (ty_arr A U)) (S (ty_arr A V))
  := (FunctionProductSyntaxN A U V; λ Γ, (FunctionProductSyntaxInvN A U V Γ;
      (function_product_syntax_inv_l A U V Γ, function_product_syntax_inv_r A U V Γ))).

(** Product eta reconstructs both future results of the original function. *)

(** 积 η 重构原函数的两个未来结果。 *)

Lemma function_product_inv_l (A U V : Ty B)
  : (FunctionProductInvN A U V ∘Nv FunctionProductN A U V) ≈N IdN.
Proof.
  intros Γ [[[t] [v]] h]. split; refine {|lower := _|}.
  - apply function_product_eta.
  - intros Δ ρ a. exact (sem_product_eta (v Δ ρ a)).
Qed.

(** Each future observation recovers its original semantic function. *)

(** 每个未来观察恢复其原语义函数。 *)

Lemma function_product_inv_r (A U V : Ty B)
  : (FunctionProductN A U V ∘Nv FunctionProductInvN A U V) ≈N IdN.
Proof.
  intros Γ [[[[ft] [v]] h] [[[gt] [w]] k]]. split; split; refine {|lower := _|}.
  - apply function_product_beta1.
  - intros Δ ρ a. reflexivity.
  - apply function_product_beta2.
  - intros Δ ρ a. reflexivity.
Qed.

(** Relatedness stays in the carriers of both sides of this isomorphism. *)

(** 此同构两边的载体都保留关联性。 *)

Definition function_product_iso (A U V : Ty B)
  : R (ty_arr A (ty_prod U V)) ≅N PointwiseProductF (R (ty_arr A U)) (R (ty_arr A V))
  := (FunctionProductN A U V; λ Γ, (FunctionProductInvN A U V Γ;
      (function_product_inv_l A U V Γ, function_product_inv_r A U V Γ))).

(** Both diagram maps form one square of the original Gluing objects. *)

(** 两个图式映射形成原粘合对象的同一个方形。 *)

Program Definition RealizationFunctionProductM (A U V : Ty B)
  : @Hom G (O (ty_arr A (ty_prod U V))) (O (ty_arr A U) × O (ty_arr A V))
  :=
  {|CommaHom_commaSides :=
    {|comma_left := FunctionProductN A U V
    ; comma_right := FunctionProductSyntaxN A U V
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. intros Γ z. split; refine {|lower := _|}; reflexivity. Qed.

(** The comma criterion retains both specified inverse diagrams. *)

(** 逗号判据保留两个指定逆图式。 *)

Definition realization_function_product_is_iso (A U V : Ty B)
  : is_iso (RealizationFunctionProductM A U V)
  := comma_is_iso (RealizationFunctionProductM A U V)
      (nat_iso_is_iso (FunctionProductN A U V) (function_product_iso A U V).2)
      (nat_iso_is_iso (FunctionProductSyntaxN A U V) (function_product_syntax_iso A U V).2).

(** ** Compatibility with Actual Application

    Match both original result observations before transporting any
    exponential property. No global exponentials are used. *)

(** ** 与实际应用相容

    在运输指数性质之前，匹配原有两个结果观察。不使用全局指数。 *)

(** The related evaluation equation is first proved at an individual
    world, so no complete Gluing records enter the witness calculation. *)

(** 先在单个世界处证明相关求值方程，避免完整粘合记录进入见证计算。 *)

Lemma function_product_eval_point (A U V : Ty B) (Γ : Ctx B)
    (z : R (ty_arr A (ty_prod U V)) Γ) (a : R A Γ)
  : @carrier_equiv (PointwiseProductF (R U) (R V) Γ)
      (RealizationProductN U V Γ (RealizationAppN A (ty_prod U V) Γ (z,a)))
      (RealizationAppN A U Γ (fst (FunctionProductN A U V Γ z),a),
       RealizationAppN A V Γ (snd (FunctionProductN A U V Γ z),a)).
Proof.
  destruct z as [[[t] [v]] h], a as [[[a] [w]] k].
  split; split; refine {|lower := _|}.
  - pose proof (function_fst_beta t idRen a) as H. rewrite !rename_id in H. symmetry. exact H.
  - reflexivity.
  - pose proof (function_snd_beta t idRen a) as H. rewrite !rename_id in H. symmetry. exact H.
  - reflexivity.
Qed.

(** The syntax equation uses exactly the same beta observations. *)

(** 语法方程使用完全相同的 β 观察。 *)

Lemma function_product_syntax_eval_point (A U V : Ty B) (Γ : Ctx B)
    (t : S (ty_arr A (ty_prod U V)) Γ) (a : S A Γ)
  : @carrier_equiv (PointwiseProductF (S U) (S V) Γ)
      (RealizationSyntaxProductN U V Γ (RealizationSyntaxAppN A (ty_prod U V) Γ (t,a)))
      (RealizationSyntaxAppN A U Γ (fst (FunctionProductSyntaxN A U V Γ t),a),
       RealizationSyntaxAppN A V Γ (snd (FunctionProductSyntaxN A U V Γ t),a)).
Proof.
  destruct t as [t], a as [a]. split; refine {|lower := _|}.
  - pose proof (function_fst_beta t idRen a) as H. rewrite !rename_id in H. symmetry. exact H.
  - pose proof (function_snd_beta t idRen a) as H. rewrite !rename_id in H. symmetry. exact H.
Qed.

(** The inverse related equation uses the named reassembly map directly. *)

(** 逆向相关方程直接使用命名重组映射。 *)

Lemma function_product_inverse_eval_point (A U V : Ty B) (Γ : Ctx B)
    (f : R (ty_arr A U) Γ) (g : R (ty_arr A V) Γ) (a : R A Γ)
  : @carrier_equiv (R (ty_prod U V) Γ)
      (RealizationAppN A (ty_prod U V) Γ (FunctionProductInvN A U V Γ (f,g),a))
      (RealizationProductInvN U V Γ (RealizationAppN A U Γ (f,a), RealizationAppN A V Γ (g,a))).
Proof.
  destruct f as [[[ft] [v]] h], g as [[[gt] [w]] k], a as [[[a] [c]] q].
  split; refine {|lower := _|}.
  - pose proof (function_pair_beta ft gt idRen a) as H. rewrite !rename_id in H. exact H.
  - split; reflexivity.
Qed.

(** The inverse syntax equation does not compare membership or law fields. *)

(** 逆向语法方程不比较隶属或定律字段。 *)

Lemma function_product_syntax_inverse_eval_point (A U V : Ty B) (Γ : Ctx B)
    (f : S (ty_arr A U) Γ) (g : S (ty_arr A V) Γ) (a : S A Γ)
  : @carrier_equiv (S (ty_prod U V) Γ)
      (RealizationSyntaxAppN A (ty_prod U V) Γ (FunctionProductSyntaxInvN A U V Γ (f,g),a))
      ({|lower := tm_pair (tm_app (lower f) (lower a)) (tm_app (lower g) (lower a))|}).
Proof.
  destruct f as [ft], g as [gt], a as [a]. refine {|lower := _|}.
  pose proof (function_pair_beta ft gt idRen a) as H. rewrite !rename_id in H. exact H.
Qed.

Lemma realization_function_product_eval (A U V : Ty B)
  : @HomEq G ((O (ty_arr A (ty_prod U V)) × O A)%ob) ((O U × O V)%ob)
      (RealizationGluingProductM U V ∘ RealizationGluingAppM A (ty_prod U V))
      (product_exp_eval (evU := RealizationGluingAppM A U) (evV := RealizationGluingAppM A V) ∘
        (RealizationFunctionProductM A U V × id)).
Proof. split.
  - intros Γ [z a]. exact (function_product_eval_point A U V Γ z a).
  - intros Γ [t a]. exact (function_product_syntax_eval_point A U V Γ t a).
Qed.

(** Reassembling functions computes the original pair of applications. *)

(** 重组函数计算出原先两个应用的配对。 *)

Lemma realization_function_product_inverse_eval (A U V : Ty B)
  : @HomEq G (((O (ty_arr A U) × O (ty_arr A V)) × O A)%ob) (O (ty_prod U V))
      (RealizationGluingAppM A (ty_prod U V) ∘ ((realization_function_product_is_iso A U V).1 × id))
      (RealizationProductEvalM A U V
        (evU := RealizationGluingAppM A U) (evV := RealizationGluingAppM A V)).
Proof. split.
  - intros Γ [[f g] a]. exact (function_product_inverse_eval_point A U V Γ f g a).
  - intros Γ [[f g] a]. exact (function_product_syntax_inverse_eval_point A U V Γ f g a).
Qed.

(** ** Conditional Closure of the Actual Function Objects

    Given the original two codomain clauses, the original product-codomain
    arrow object inherits their candidate property. Base clauses remain
    explicit; this is not a claim of general CCC structure. *)

(** ** 实际函数对象的条件式封闭性

    给定原先两个余域条款，原积余域函数对象继承其候选性质。基条款仍显式给出，
    不声称一般 CCC 结构。 *)

Definition realization_function_product_exp (A U V : Ty B)
    (HU : is_exp (O A) (O U) (O (ty_arr A U)) (RealizationGluingAppM A U))
    (HV : is_exp (O A) (O V) (O (ty_arr A V)) (RealizationGluingAppM A V))
  : is_exp (O A) (O (ty_prod U V)) (O (ty_arr A (ty_prod U V)))
      (RealizationGluingAppM A (ty_prod U V))
  := exp_apex_iso (realization_product_exp A U V HU HV)
      (iso_symm (RealizationFunctionProductM A U V; realization_function_product_is_iso A U V))
      (RealizationGluingAppM A (ty_prod U V)) (realization_function_product_inverse_eval A U V).

End RealizationFunctionProduct.
