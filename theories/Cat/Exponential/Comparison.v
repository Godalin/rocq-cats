From Cats Require Export
  Cat.Exponential.Core.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Product.Core
  Cat.Product.Transport
  Cat.Comma.Structured
  Cat.Isomorphism.

(** * Comparing Candidate Exponentials

    An evaluation is a universal arrow for the product functor read in
    the opposite category. Reuse universal-arrow uniqueness to compare
    two representing objects. The chosen transposes remain computational
    witnesses, while the comparison laws use specified Hom equality. *)

(** * 比较候选指数

    求值是反范畴中积函子的泛箭头。复用泛箭头唯一性来比较两个表示对象；
    选定转置仍为可计算见证，比较定律则使用指定 Hom 相等。 *)

(** A candidate exponential is the same universal-arrow property in the
    opposite category. Only the supplied binary products are needed. *)

(** 候选指数就是反范畴中的同一泛箭头性质；只需要所给的二元积。 *)

Definition exp_universal_arrow {C : Cat} `{HP : !HasProduct C}
    {X Y E : C} {ev : Hom (E × X) Y} (HE : is_exp X Y E ev)
  : @is_universal_arrow (C^op) (C^op) ((-× X)^opF) Y E ev
  := HE.

(** The candidate evaluation detects equality of maps into its representing
    object, by the existing uniqueness law for universal arrows. *)

(** 候选求值检测指向其表示对象的映射相等，证明复用泛箭头的唯一性定律。 *)

Lemma exp_candidate_ext {C : Cat} `{HP : !HasProduct C}
    {X Y E : C} {ev : Hom (E × X) Y} (HE : is_exp X Y E ev)
    {Z : C} {f g : Hom Z E}
    (H : ev ∘ (f × id) ≈ ev ∘ (g × id))
  : f ≈ g.
Proof.
  exact (universal_arrow_hom_unique ((-× X)^opF)
    (exp_universal_arrow HE) f g H).
Qed.

(** Read inverse evaluation with an abstract isomorphism before supplying
    the universal-arrow comparison; its stored proofs need not normalize. *)

(** 先对抽象同构读取逆向求值，再给出泛箭头比较，避免归约其保存的证明。 *)

Local Lemma candidate_inverse_eval {C : Cat} `{HP : !HasProduct C}
    {X Y E E' : C} {ev : Hom (E × X) Y} {ev' : Hom (E' × X) Y}
    (i : E ≅ E') (H : ev' ∘ (i.1 × id) ≈ ev)
  : ev ∘ (i.2.1 × id) ≈ ev'.
Proof.
  symmetry.
  exact (fst (iso_move_r (product_iso i (@iso_refl C X)) ev' ev) H).
Qed.

(** Transport inverse equations between specified-equal maps before
    specializing to computational universal-property witnesses. *)

(** 在特化到可计算泛性质见证之前，沿指定映射相等运输互逆方程。 *)

Local Lemma candidate_inverse_laws {C : Cat} {E E' : C} (i : E ≅ E')
    {f : Hom E E'} {g : Hom E' E} (Hf : i.1 ≈ f) (Hg : i.2.1 ≈ g)
  : is_inv_of f g.
Proof.
  split; unfold is_linv_of, is_rinv_of; rewrite <- Hf, <- Hg.
  - exact (fst i.2.2).
  - exact (snd i.2.2).
Qed.

(** ** Two Representing Objects

    Fix one argument and result, two evaluation arrows and their candidate
    universal properties. No family of chosen exponentials is assumed. *)

(** ** 两个表示对象

    固定参数与结果、两条求值箭头及其候选泛性质，不假设整族选定指数。 *)

Section ExponentialComparison.
Context {C : Cat} `{HP : !HasProduct C}.
Context {X Y E E' : C} {ev : Hom (E × X) Y} {ev' : Hom (E' × X) Y}.
Context (HE : is_exp X Y E ev) (HE' : is_exp X Y E' ev').

(** Read the universal-arrow comparison back in [C], reversing the two
    candidates. It supplies the inverse laws, independently of how its
    structured-arrow witnesses reduce. *)

(** 交换两个候选，再将泛箭头比较读回 [C]。此比较提供互逆律，不依赖其结构
    箭头见证如何归约。 *)

Let universal_comparison
  : E ≅ E'
  := iso_op (universal_arrow_iso ((-× X)^opF)
      (exp_universal_arrow HE') (exp_universal_arrow HE)).1.

(** Identify its forward arrow by the target universal property. *)

(** 用目标泛性质识别其正向箭头。 *)

Local Lemma universal_comparison_forward
  : universal_comparison.1 ≈ (HE' E ev).1.
Proof.
  apply (HE' E ev).2.
  exact (universal_arrow_iso ((-× X)^opF)
    (exp_universal_arrow HE') (exp_universal_arrow HE)).2.
Qed.

(** The inverse evaluation equation identifies the reverse transpose. *)

(** 逆向求值方程识别反向转置。 *)

Local Lemma universal_comparison_inverse
  : universal_comparison.2.1 ≈ (HE E' ev').1.
Proof.
  apply (HE E' ev').2.
  apply (candidate_inverse_eval universal_comparison).
  exact (universal_arrow_iso ((-× X)^opF)
    (exp_universal_arrow HE') (exp_universal_arrow HE)).2.
Qed.

(** Store both supplied transposes directly. Transport only the universal
    comparison's inverse laws, so abstract selected mediators also compute
    by primitive projection without inspecting any law witness. *)

(** 直接保存两侧给定转置，只运输泛比较的互逆律。这样抽象选定中介也可通过
    原始投影计算，而不检查任何定律见证。 *)

Program Definition exp_unique
  : E ≅ E'
  := ((HE' E ev).1; ((HE E' ev').1; _)).
Next Obligation.
  exact (candidate_inverse_laws universal_comparison
    universal_comparison_forward universal_comparison_inverse).
Qed.

(** The comparison commutes with the two evaluations. *)

(** 比较与两条求值交换。 *)

Lemma exp_unique_eval
  : ev' ∘ ((exp_unique).1 × id) ≈ ev.
Proof.
  exact (this (HE' E ev).2).
Qed.

(** The forward comparison is the selected target transpose in Hom
    equality; no equality of universal-property witnesses is required. *)

(** 正向比较按 Hom 相等为所选目标转置，不要求泛性质见证相等。 *)

Lemma exp_unique_map
  : (exp_unique).1 ≈ (HE' E ev).1.
Proof. reflexivity. Qed.

End ExponentialComparison.

(** ** Unit and Composition of Candidate Comparisons

    Keep only the chosen products. Uniqueness at the common argument and
    result compares identity and composite paths without identifying
    representing objects or universal-property witnesses by native equality. *)

(** ** 候选比较的单位与复合

    仍只使用选定积。固定参数与结果处的唯一性比较恒等与复合路径，不以原生
    相等识别表示对象或泛性质见证。 *)

Section ExponentialComparisonCoherence.
Context {C : Cat} `{HP : !HasProduct C}.
Context {X Y E : C} {ev : Hom (E × X) Y} (HE : is_exp X Y E ev).

(** Comparing a candidate with itself is identity in Hom equality. *)

(** 候选与自身的比较按 Hom 相等为恒等。 *)

Lemma exp_unique_id
  : (exp_unique HE HE).1 ≈ id[E].
Proof.
  apply (exp_candidate_ext HE).
  rewrite exp_unique_eval, cross_id, comp_id_r. reflexivity.
Qed.

(** Comparing through an intermediate candidate agrees with the direct
    comparison. Only the evaluation equations enter this coherence law. *)

(** 经中间候选的比较与直接比较相同；此相干律只使用求值方程。 *)

Lemma exp_unique_comp {E' E'' : C}
    {ev' : Hom (E' × X) Y} {ev'' : Hom (E'' × X) Y}
    (HE' : is_exp X Y E' ev') (HE'' : is_exp X Y E'' ev'')
  : (exp_unique HE' HE'').1 ∘ (exp_unique HE HE').1 ≈
      (exp_unique HE HE'').1.
Proof.
  apply (exp_candidate_ext HE'').
  transitivity ((ev'' ∘ ((exp_unique HE' HE'').1 × id)) ∘
    ((exp_unique HE HE').1 × id)).
  - rewrite comp_assoc, <- cross_comp, comp_id_l. reflexivity.
  - rewrite !exp_unique_eval. reflexivity.
Qed.

End ExponentialComparisonCoherence.
