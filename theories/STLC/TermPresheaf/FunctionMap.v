From Cats Require Import
  STLC.TermPresheaf.Curry
  STLC.TermPresheaf.Core
  STLC.Category
  STLC.Set
  Cat.Core
  Cat.Natural
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Product.Core.
From Cats.Set.Category Require Import
  Core
  Product.

(** * Mapping Functions and Isomorphisms *)

(** * 函数与同构的映射 *)

Section TermPresheafFunctionMap.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let P (T : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh T.

(** ** Argument contravariance and result covariance

    Work in the existing full-substitution term presheaves at the common
    Hom bound. Argument maps use the original selected curry. Result
    maps remain the previously accepted construction. Their evaluation
    equations give interchange and two-sided functoriality by the same
    existing uniqueness, without assembling a new CCC or semantic model. *)

(** ** 参数反变与结果协变

    在共同 Hom 界的已有全代换项预层中工作。参数映射使用原选定柯里化，
    结果映射保留此前已接收构造。求值方程通过同一已有唯一性给出交换律及
    双边函子律，不组装新的 CCC 或语义模型。 *)

Section TermFunctionMap.
Let N := FctCat (C^op) SetCat@{b e _ l}.

(** Precompose the actual argument before evaluation and reuse curry. *)

(** 求值前预合成实际参数，再复用柯里化。 *)

Definition TermDomainMapN (A D U : Ty B) (d : P D ⇒ P A)
  : P (ty_arr A U) ⇒ P (ty_arr D U)
  := TermRepresentableCurryN (ty_arr A U) D U
      (TermApplicationN A U ∘Nv PointwiseProductN IdN d).

(** Application retains the supplied argument map. *)

(** 应用保留所给参数映射。 *)

Lemma term_domain_map_β (A D U : Ty B) (d : P D ⇒ P A)
    {Γ : Ctx B} (f : Tm Γ (ty_arr A U)) (a : Tm Γ D)
  : TmEq@{b e _} (tm_app (TermDomainMapN A D U d Γ f) a) (tm_app f (d Γ a)).
Proof.
  exact (term_representable_curry_β (ty_arr A U) D U
    (TermApplicationN A U ∘Nv PointwiseProductN IdN d) f a).
Qed.

(** Respectfulness is derived, not required of a new structure. *)

(** 保相等性为导出结论，不作为新结构的额外要求。 *)

Global Instance term_domain_map_proper (A D U : Ty B)
  : Proper (NatEq ==> NatEq) (TermDomainMapN A D U).
Proof.
  intros d d' H.
  refine (term_representable_curry_proper (ty_arr A U) D U
    (TermApplicationN A U ∘Nv PointwiseProductN IdN d)
    (TermApplicationN A U ∘Nv PointwiseProductN IdN d') _).
  intros Γ [f a]. exact (tm_eq_app (tm_eq_refl f) (H Γ a)).
Qed.

(** Identity arguments give specified identity, not native eta reduction. *)

(** 恒等参数给出指定恒等，而非原生 η 归约。 *)

Lemma term_domain_map_id (A U : Ty B) : TermDomainMapN A A U IdN ≈N IdN.
Proof.
  symmetry. refine (term_representable_curry_unique (ty_arr A U) A U
    (TermApplicationN A U ∘Nv PointwiseProductN IdN IdN) IdN _).
  intros Γ [f a]. reflexivity.
Qed.

(** Argument composition reverses the order of the selected function maps. *)

(** 参数复合反转选定函数映射的顺序。 *)

Lemma term_domain_map_comp (A D E U : Ty B) (d : P D ⇒ P A) (j : P E ⇒ P D)
  : TermDomainMapN A E U (d ∘Nv j) ≈N
      (TermDomainMapN D E U j ∘Nv TermDomainMapN A D U d).
Proof.
  symmetry. refine (term_representable_curry_unique (ty_arr A U) E U
    (TermApplicationN A U ∘Nv PointwiseProductN IdN (d ∘Nv j))
    (TermDomainMapN D E U j ∘Nv TermDomainMapN A D U d) _).
  intros Γ [f a]. exact (tm_eq_trans
    (term_domain_map_β D E U j (TermDomainMapN A D U d Γ f) a)
    (term_domain_map_β A D U d f (j Γ a))).
Qed.

(** Argument and result maps commute by their common evaluation equation;
    neither the selected lambdas nor their law records are equated. *)

(** 参数与结果映射由共同求值方程交换，不比较选定 λ 项或其定律记录相等。 *)

Lemma term_function_map_interchange (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
  : (TermDomainMapN A D V d ∘Nv TermCodomainMapN A U V g) ≈N
      (TermCodomainMapN D U V g ∘Nv TermDomainMapN A D U d).
Proof.
  transitivity (TermRepresentableCurryN (ty_arr A U) D V
    (g ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN d))).
  - refine (term_representable_curry_unique (ty_arr A U) D V
      (g ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN d))
      (TermDomainMapN A D V d ∘Nv TermCodomainMapN A U V g) _).
    intros Γ [f a]. exact (tm_eq_trans
      (term_domain_map_β A D V d (TermCodomainMapN A U V g Γ f) a)
      (term_codomain_map_β A U V g f (d Γ a))).
  - symmetry. refine (term_representable_curry_unique (ty_arr A U) D V
      (g ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN d))
      (TermCodomainMapN D U V g ∘Nv TermDomainMapN A D U d) _).
    intros Γ [f a]. exact (tm_eq_trans
      (term_codomain_map_β D U V g (TermDomainMapN A D U d Γ f) a)
      (func_proper (g Γ) _ _ (term_domain_map_β A D U d f a))).
Qed.

(** Keep the result-after-argument route as the two-sided operation. *)

(** 将先参数后结果的路径保留为双边运算。 *)

Definition TermFunctionMapN (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
  : P (ty_arr A U) ⇒ P (ty_arr D V)
  := TermCodomainMapN D U V g ∘Nv TermDomainMapN A D U d.

(** The two-sided evaluation equation preserves both supplied maps. *)

(** 双边求值方程保留两个所给映射。 *)

Lemma term_function_map_β (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
    {Γ : Ctx B} (f : Tm Γ (ty_arr A U)) (a : Tm Γ D)
  : TmEq@{b e _} (tm_app (TermFunctionMapN A D U V d g Γ f) a) (g Γ (tm_app f (d Γ a))).
Proof. exact (tm_eq_trans
  (term_codomain_map_β D U V g (TermDomainMapN A D U d Γ f) a)
  (func_proper (g Γ) _ _ (term_domain_map_β A D U d f a))). Qed.

(** Congruence inherits the already derived congruences of both factors. *)

(** 同余继承两个因子已导出的同余。 *)

Global Instance term_function_map_proper (A D U V : Ty B)
  : Proper (NatEq ==> NatEq ==> NatEq) (TermFunctionMapN A D U V).
Proof.
  intros d d' H g g' K. unfold TermFunctionMapN.
  apply nat_comp_proper.
  - exact (term_codomain_map_proper D U V g g' K).
  - exact (term_domain_map_proper A D U d d' H).
Qed.

(** Compare the stored two-stage route with the single original transpose,
    retaining their different native syntax. *)

(** 将存储的两阶段路径与单次原转置比较，保留其不同原生语法。 *)

Lemma term_function_map_curry (A D U V : Ty B) (d : P D ⇒ P A) (g : P U ⇒ P V)
  : TermFunctionMapN A D U V d g ≈N TermRepresentableCurryN (ty_arr A U) D V
      (g ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN d)).
Proof.
  refine (term_representable_curry_unique (ty_arr A U) D V
    (g ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN d))
    (TermFunctionMapN A D U V d g) _).
  intros Γ [f a]. exact (term_function_map_β A D U V d g f a).
Qed.

(** The two identity factors reduce only by their specified natural laws. *)

(** 两个恒等因子仅按其指定自然律化简。 *)

Lemma term_function_map_id (A U : Ty B) : TermFunctionMapN A A U U IdN IdN ≈N IdN.
Proof.
  transitivity ((@IdN (C^op) SetCat@{b e _ l} (P (ty_arr A U))) ∘Nv IdN).
  - apply nat_comp_proper; [exact (term_codomain_map_id A U) | exact (term_domain_map_id A U)].
  - exact (@comp_id_l N (P (ty_arr A U)) (P (ty_arr A U))
      (@IdN (C^op) SetCat@{b e _ l} (P (ty_arr A U)))).
Qed.

(** Simultaneous contravariant/covariant composition follows by the common
    evaluation equation, without choosing any new inverse or structure. *)

(** 同时反变/协变复合由共同求值方程给出，不选择新的逆或结构。 *)

Lemma term_function_map_comp (A D E U V W : Ty B)
    (d : P D ⇒ P A) (j : P E ⇒ P D) (g : P U ⇒ P V) (h : P V ⇒ P W)
  : TermFunctionMapN A E U W (d ∘Nv j) (h ∘Nv g) ≈N
      (TermFunctionMapN D E V W j h ∘Nv TermFunctionMapN A D U V d g).
Proof.
  transitivity (TermRepresentableCurryN (ty_arr A U) E W
    ((h ∘Nv g) ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN (d ∘Nv j)))).
  - exact (term_function_map_curry A E U W (d ∘Nv j) (h ∘Nv g)).
  - symmetry. refine (term_representable_curry_unique (ty_arr A U) E W
      ((h ∘Nv g) ∘Nv (TermApplicationN A U ∘Nv PointwiseProductN IdN (d ∘Nv j)))
      (TermFunctionMapN D E V W j h ∘Nv TermFunctionMapN A D U V d g) _).
    intros Γ [f a]. exact (tm_eq_trans
      (term_function_map_β D E V W j h (TermFunctionMapN A D U V d g Γ f) a)
      (func_proper (h Γ) _ _ (term_function_map_β A D U V d g f (j Γ a)))).
Qed.

End TermFunctionMap.

(** ** Retaining the chosen inverse maps

    Fix the existing term presheaves at the common Hom bound. Two-sided
    mapping preserves explicitly supplied natural isomorphisms by its
    accepted identity/composition laws. The inverse below reads the given
    inverse components; it does not choose defaults or equate witnesses. *)

(** ** 保留选定逆映射

    固定共同 Hom 界的已有项预层。双边映射由已接收恒等/复合律保持显式给定
    自然同构。下方的逆读取所给逆分量，不选择默认值，也不比较见证相等。 *)

Section TermFunctionIso.

(** Use the actual specified inverse of each input isomorphism. *)

(** 使用每个输入同构实际指定的逆。 *)

Definition TermFunctionInverseN (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : P (ty_arr D V) ⇒ P (ty_arr A U)
  := TermFunctionMapN D A V U (InvN d.1 d.2) (InvN g.1 g.2).

(** Applying the stored inverse after the forward map gives the first
    specified inverse path, using argument contravariance and result covariance. *)

(** 存储逆在正向之后给出第一条指定逆路径，使用参数反变与结果协变。 *)

Lemma term_function_inverse_l (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : (TermFunctionInverseN A D U V d g ∘Nv TermFunctionMapN A D U V d.1 g.1) ≈N IdN.
Proof.
  transitivity (TermFunctionMapN A A U U
    (d.1 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv g.1)).
  - symmetry. exact (term_function_map_comp A D A U V U
      d.1 (InvN d.1 d.2) g.1 (InvN g.1 g.2)).
  - transitivity (TermFunctionMapN A A U U IdN IdN).
    + apply term_function_map_proper; intros Γ;
        [exact (snd (d.2 Γ).2) | exact (fst (g.2 Γ).2)].
    + exact (term_function_map_id A U).
Qed.

(** The opposite path uses the other original inverse equations. *)

(** 反向路径使用另外两条原逆方程。 *)

Lemma term_function_inverse_r (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : (TermFunctionMapN A D U V d.1 g.1 ∘Nv TermFunctionInverseN A D U V d g) ≈N IdN.
Proof.
  transitivity (TermFunctionMapN D D V V
    (InvN d.1 d.2 ∘Nv d.1) (g.1 ∘Nv InvN g.1 g.2)).
  - symmetry. exact (term_function_map_comp D A D V U V
      (InvN d.1 d.2) d.1 (InvN g.1 g.2) g.1).
  - transitivity (TermFunctionMapN D D V V IdN IdN).
    + apply term_function_map_proper; intros Γ;
        [exact (fst (d.2 Γ).2) | exact (snd (g.2 Γ).2)].
    + exact (term_function_map_id D V).
Qed.

(** Bundle the original forward operation with exactly the inverse above.
    Inverse paths are proof-only; the saved inverse remains transparent. *)

(** 将原正向运算与上方确切的逆打包。逆路径只作证明，存储逆保持透明。 *)

Definition TermFunctionNatIso (A D U V : Ty B) (d : P D ≅N P A) (g : P U ≅N P V)
  : P (ty_arr A U) ≅N P (ty_arr D V).
Proof.
  exists (TermFunctionMapN A D U V d.1 g.1).
  intros Γ. exists (TermFunctionInverseN A D U V d g Γ). split.
  - exact (term_function_inverse_l A D U V d g Γ).
  - exact (term_function_inverse_r A D U V d g Γ).
Defined.

(** Selected inverse maps of two successive changes compose in the reverse
    direction. The comparison retains both displayed chosen inverses and
    uses the accepted two-sided composition law, not record equality. *)

(** 两次相继变换的选定逆按反向复合。比较保留所示两个选定逆，使用已接收
    双边复合律，而非记录相等。 *)

Lemma term_function_inverse_comp (A D E U V W : Ty B)
    (d : P D ≅N P A) (j : P E ≅N P D) (g : P U ≅N P V) (h : P V ≅N P W)
  : (TermFunctionInverseN A D U V d g ∘Nv TermFunctionInverseN D E V W j h) ≈N
      TermFunctionMapN E A W U
        (InvN j.1 j.2 ∘Nv InvN d.1 d.2) (InvN g.1 g.2 ∘Nv InvN h.1 h.2).
Proof.
  symmetry. exact (term_function_map_comp E D A W V U
    (InvN j.1 j.2) (InvN d.1 d.2) (InvN h.1 h.2) (InvN g.1 g.2)).
Qed.

End TermFunctionIso.

End TermPresheafFunctionMap.
