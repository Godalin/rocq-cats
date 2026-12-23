From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Functor.Product
  Cat.Natural
  Cat.Isomorphism
  Cat.Monoidal.Bifct
  Cat.Monoidal.Functor
  Cat.Monoidal.Cartesian.
From Cats.Set.Category Require Import
  Core
  Lift
  Hom.
From Cats Require Import Cat.Yoneda.
From Cats.Set.Category Require Import
  Terminal
  Product
  Representable.
From Cats Require Export
  Cat.Day.Monoidal
  Cat.Monoidal.Monoid.

Local Open Scope monoidal_scope.

(** * Day Monoids and Lax Monoidal Functors *)

(** * Day 幺半群与 Lax Monoidal 函子 *)

(** ** The Representable Unit Correspondence

    Fix an object and a setoid-valued functor at independent ambient
    carrier/equality sizes. Lifted Yoneda reconstructs a transformation
    from its value at the identity. No convolution choice is needed. *)

(** ** 可表单位对应

    固定对象和环境载体／相等大小相互独立的广集值函子。提升 Yoneda 从恒等处
    的值重构变换，不需要卷积选择。 *)

Section UnitCorrespondence.
Universes u p.
Context {C : Cat} {I : C} {F : Fct C (SetCat@{u p _ _})}.

(** Extract the value classifying a map from the representable unit. *)

(** 提取分类可表单位出射映射的值。 *)

Definition day_unit_value (η : DayUnitF I ⇒ F)
  : F I
  := η I {|lower := id|}.

(** Reuse lifted Yoneda to extend a chosen unit value naturally. *)

(** 复用提升 Yoneda，将选定单位值自然地延拓。 *)

Definition DayUnitExtN (e : F I)
  : DayUnitF I ⇒ F
  := LiftedYonedaN F e.

(** Evaluation after extension recovers the selected value. *)

(** 延拓后求值恢复选定值。 *)

Lemma day_unit_value_ext (e : F I)
  : day_unit_value (DayUnitExtN e) ≈S e.
Proof.
  cbn. rewrite fmap_id. simpl. reflexivity.
Qed.

(** Reindex the same components along the double opposite for Yoneda. *)

(** 沿双反范畴重新包装相同分量，以便应用 Yoneda。 *)

Local Program Definition DayUnitOpN (η : DayUnitF I ⇒ F)
  : (LiftF ∘F (ℎ2F (C := C^op) I)) ⇒
      (F ∘F FromDoubleOpF)
  := MakeNat {|nt X := η X|} {|nat_naturality := _|}.
Next Obligation. exact (nat_naturality η f). Qed.

(** Extension after evaluation reuses presheaf Yoneda on the opposite,
    just as the existing lifted covariant construction does. *)

(** 求值后延拓在反范畴上复用预层 Yoneda，与已有提升协变构造一致。 *)

Lemma day_unit_ext_value (η : DayUnitF I ⇒ F)
  : DayUnitExtN (day_unit_value η) ≈N η.
Proof.
  intros X [j].
  exact (presheaf_yoneda_η (DayUnitOpN η) X {|lower := j|}).
Defined.

(** Unit extension preserves the specified equality of values. *)

(** 单位延拓保持值的指定相等。 *)

Lemma day_unit_ext_proper (e e' : F I) (H : e ≈S e')
  : DayUnitExtN e ≈N DayUnitExtN e'.
Proof.
  intros X [j]. cbn. rewrite H. reflexivity.
Defined.

End UnitCorrespondence.

(** ** The Native Cartesian Tensorator

    Fix a monoidal base and the existing explicit finite products on the
    value setoids. The derived cartesian tensor action is compared with
    the external value pair; their functor records are not identified. *)

(** ** 原生笛卡尔 Tensorator

    固定幺半基底和已有显式选定的值广集有限积。比较导出的笛卡尔张量作用
    与外部值对，不识别它们的函子记录。 *)

Section NativeTensorator.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}.

(** Regard a lax tensorator as the natural binary operation required by
    Day extension. Only the tensor-map comparison is necessary. *)

(** 将 lax tensorator 看作 Day 延拓所需的自然二元操作，只需张量映射比较。 *)

Program Definition LaxDayTensorN
    (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : DayValuesF L L ⇒ (L ∘F tensorF)
  := MakeNat
    {|nt q := lax_tensorN (LaxMonoidalFct_hasLaxMonoidalF L) q|}
    {|nat_naturality := _|}.
Next Obligation.
  destruct X as [X1 X2], Y as [Y1 Y2], f as [f g].
  intros [x y]. exact (lax_tensor_natural L f g (x,y)).
Qed.

(** Restore the native cartesian tensorator from a binary operation. *)

(** 从二元操作恢复原生笛卡尔 tensorator。 *)

Program Definition DayLaxTensorN
    {F : Fct C (SetCat@{u p _ _})}
    (β : DayValuesF F F ⇒ (F ∘F tensorF))
  : (tensorF ∘F (F ×F F)) ⇒ (F ∘F tensorF)
  := MakeNat {|nt q := β q|} {|nat_naturality := _|}.
Next Obligation.
  destruct X as [X1 X2], Y as [Y1 Y2], f as [f g].
  change (β (Y1,Y2) ∘ tensor_map (fmap F f) (fmap F g)
    ≈ fmap F (fmap tensorF (f,g)) ∘ β (X1,X2)).
  intros [x y]. exact (nat_naturality β (f,g) (x,y)).
Qed.

(** A unit value defines the constant map from the selected terminal setoid. *)

(** 单位值定义从选定终广集出发的常映射。 *)

Program Definition DayLaxUnit
    {F : Fct C (SetCat@{u p _ _})} (e : F 𝐈)
  : Hom[SetCat] 1 (F 𝐈)
  := MakeFunS_resp {|resp_func _ := e|}.
Next Obligation. intros x y H. reflexivity. Qed.

End NativeTensorator.

(** ** Unit Diagrams through the Original Unit Isomorphisms

    Fix a monoidal base, explicit convolution choices, a functor and two
    candidate natural operations. Precomposing with each unitor's inverse
    tests the entire unit diagram on ordinary values, rather than all coend
    representatives. No monoid or lax laws are assumed by the computation. *)

(** ** 通过原单位同构比较单位图

    固定幺半基底、显式卷积选择、函子及两个候选自然操作。与各单位子之逆
    预合成，即可在通常值上检验整个单位图，无需遍历 coend 代表。
    计算本身不假定幺半群或 lax 定律。 *)

Section UnitDiagrams.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}.
Let T
  : Fct (C ×C C) C
  := tensorF.
Let I
  : C
  := 𝐈.
Let L
  : AtLF T I ≅N IdF
  := TensorUnitorLIsoN.
Let R
  : AtRF T I ≅N IdF
  := TensorUnitorRIsoN.
Context `{HD : !HasDayFamily T}.
Context {F : Fct C (SetCat@{u p _ _})}
    (η : DayUnitF I ⇒ F) (μ : DayF T F F ⇒ F).

(** The left inverse unitor inserts just the identity representable value. *)

(** 左逆单位子仅插入可表恒等值。 *)

Lemma day_unit_l_compute (X : C) (x : F X)
  : μ X (DayMapN T η IdN X (day_left_unitor_inv T L F X x))
    ≈S fmap F (L.1 X)
      (DayRestrictN T μ (I,X) (day_unit_value η,x)).
Proof.
  transitivity (μ X (day_inject T F F (I,X) (L.1 X)
    (η I {|lower := id|},x))).
  - apply func_proper.
    exact (day_map_inject T η IdN
      (I,X) (L.1 X) {|lower := id|} x).
  - exact (day_transform_inject T μ (I,X) (L.1 X)
      (day_unit_value η,x)).
Qed.

(** The right computation uses the other original inverse unitor. *)

(** 右侧计算使用另一个原逆单位子。 *)

Lemma day_unit_r_compute (X : C) (x : F X)
  : μ X (DayMapN T IdN η X (day_right_unitor_inv T R F X x))
    ≈S fmap F (R.1 X)
      (DayRestrictN T μ (X,I) (x,day_unit_value η)).
Proof.
  transitivity (μ X (day_inject T F F (X,I) (R.1 X)
    (x,η I {|lower := id|}))).
  - apply func_proper.
    exact (day_map_inject T IdN η
      (X,I) (R.1 X) x {|lower := id|}).
  - exact (day_transform_inject T μ (X,I) (R.1 X)
      (x,day_unit_value η)).
Qed.

(** The full left Day unit diagram is equivalent to its value equation. *)

(** 完整左 Day 单位图等价于其值方程。 *)

Theorem day_unit_l_law
  : μ ∘Nv DayMapN T η IdN ≈N DayUnitorLN T L F
    ↔ ∀ X (x : F X), fmap F (L.1 X)
      (DayRestrictN T μ (I,X) (day_unit_value η,x)) ≈S x.
Proof.
  split; intros H.
  - intros X x.
    transitivity (μ X (DayMapN T η IdN X
      (day_left_unitor_inv T L F X x))).
    + symmetry. exact (day_unit_l_compute X x).
    + transitivity (DayUnitorLN T L F X
        (day_left_unitor_inv T L F X x)).
      * exact (H X (day_left_unitor_inv T L F X x)).
      * exact (day_left_unitor_inv_r T L F X x).
  - intros X. apply (iso_cancel_r
      (iso_symm (DayUnitorLN T L F X; (DayUnitorLIsoN T L F).2 X))).
    intros x.
    transitivity (fmap F (L.1 X)
      (DayRestrictN T μ (I,X) (day_unit_value η,x))).
    + exact (day_unit_l_compute X x).
    + transitivity x; [exact (H X x) |].
      symmetry. exact (day_left_unitor_inv_r T L F X x).
Qed.

(** The full right unit diagram is equivalent to its other value equation. *)

(** 完整右单位图等价于另一值方程。 *)

Theorem day_unit_r_law
  : μ ∘Nv DayMapN T IdN η ≈N DayUnitorRN T R F
    ↔ ∀ X (x : F X), fmap F (R.1 X)
      (DayRestrictN T μ (X,I) (x,day_unit_value η)) ≈S x.
Proof.
  split; intros H.
  - intros X x.
    transitivity (μ X (DayMapN T IdN η X
      (day_right_unitor_inv T R F X x))).
    + symmetry. exact (day_unit_r_compute X x).
    + transitivity (DayUnitorRN T R F X
        (day_right_unitor_inv T R F X x)).
      * exact (H X (day_right_unitor_inv T R F X x)).
      * exact (day_right_unitor_inv_r T R F X x).
  - intros X. apply (iso_cancel_r
      (iso_symm (DayUnitorRN T R F X; (DayUnitorRIsoN T R F).2 X))).
    intros x.
    transitivity (fmap F (R.1 X)
      (DayRestrictN T μ (X,I) (x,day_unit_value η))).
    + exact (day_unit_r_compute X x).
    + transitivity x; [exact (H X x) |].
      symmetry. exact (day_right_unitor_inv_r T R F X x).
Qed.

End UnitDiagrams.

(** ** Multiplication Diagrams on Ternary Generators

    Fix the same monoidal base and explicit convolution family, but only
    a candidate multiplication. Restriction gives its binary operation.
    The inverse associator moves the Day diagram to right generators;
    naturality leaves the ordinary lax associativity equation. *)

(** ** 三元生成元上的乘法图

    固定同一幺半基底及显式卷积族，只给定候选乘法。限制给出其二元操作。
    逆结合子将 Day 图移到右生成元，自然性留下通常 lax 结合方程。 *)

Section MultiplicationDiagrams.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}.
Let T
  : Fct (C ×C C) C
  := tensorF.
Let A
  : Tensor3LF T ≅N Tensor3RF T
  := TensorAssocIsoN.
Context `{HD : !HasDayFamily T}.
Context {F : Fct C (SetCat@{u p _ _})} (μ : DayF T F F ⇒ F).
Let β
  : DayValuesF F F ⇒ (F ∘F T)
  := DayRestrictN T μ.
Let ML
  : DayF T (DayF T F F) F ⇒ F
  := μ ∘Nv DayMapN T μ IdN.
Let MR
  : DayF T F (DayF T F F) ⇒ F
  := μ ∘Nv DayMapN T IdN μ.

(** Restriction exposes multiplication on an identity generator. *)

(** 限制暴露恒等生成元上的乘法。 *)

Lemma day_mul_gen (q : C ×C C) (xy : DayValuesF F F q)
  : μ (T q) (DayGenN T F F q xy) ≈S β q xy.
Proof. reflexivity. Qed.

(** Multiplying the left nested generator first combines its first two values. *)

(** 对左嵌套生成元相乘，先组合前两个值。 *)

Lemma day_mul_l_compute (a b c : C) (x : F a) (y : F b) (z : F c)
  : ML (T (T (a,b),c))
      (DayTripleLeftGenN T F F F ((a,b),c) ((x,y),z))
    ≈S β (T (a,b),c) (β (a,b) (x,y),z).
Proof.
  transitivity (μ (T (T (a,b),c))
    (day_inject T F F (T (a,b),c) id
      (μ (T (a,b)) (DayGenN T F F (a,b) (x,y)),z))).
  - apply (func_proper (μ (T (T (a,b),c)))).
    exact (day_map_inject T μ IdN (T (a,b),c) id
      (DayGenN T F F (a,b) (x,y)) z).
  - transitivity (β (T (a,b),c)
      (μ (T (a,b)) (DayGenN T F F (a,b) (x,y)),z)).
    + exact (day_mul_gen (T (a,b),c)
        (μ (T (a,b)) (DayGenN T F F (a,b) (x,y)),z)).
    + apply func_proper.
      split; [exact (day_mul_gen (a,b) (x,y)) | reflexivity].
Qed.

(** The right nested computation first combines the last two values. *)

(** 右嵌套计算先组合后两个值。 *)

Lemma day_mul_r_compute (a b c : C) (x : F a) (y : F b) (z : F c)
  : MR (T (a,T (b,c)))
      (DayTripleRightGenN T F F F ((a,b),c) ((x,y),z))
    ≈S β (a,T (b,c)) (x,β (b,c) (y,z)).
Proof.
  transitivity (μ (T (a,T (b,c)))
    (day_inject T F F (a,T (b,c)) id
      (x,μ (T (b,c)) (DayGenN T F F (b,c) (y,z))))).
  - apply (func_proper (μ (T (a,T (b,c))))).
    exact (day_map_inject T IdN μ (a,T (b,c)) id
      x (DayGenN T F F (b,c) (y,z))).
  - transitivity (β (a,T (b,c))
      (x,μ (T (b,c)) (DayGenN T F F (b,c) (y,z)))).
    + exact (day_mul_gen (a,T (b,c))
        (x,μ (T (b,c)) (DayGenN T F F (b,c) (y,z)))).
    + apply func_proper.
      split; [reflexivity | exact (day_mul_gen (b,c) (y,z))].
Qed.

(** Inverse Day associativity exposes the forward base associator. *)

(** Day 逆结合性暴露基正向结合子。 *)

Lemma day_mul_assoc_inv_compute (a b c : C)
    (x : F a) (y : F b) (z : F c)
  : ML (T (a,T (b,c)))
      (DayAssociatorInvN T A F F F (T (a,T (b,c)))
        (DayTripleRightGenN T F F F ((a,b),c) ((x,y),z)))
    ≈S fmap F (A.1 ((a,b),c)) (β (T (a,b),c) (β (a,b) (x,y),z)).
Proof.
  transitivity (ML (T (a,T (b,c)))
    (fmap (DayF T (DayF T F F) F) (A.1 ((a,b),c))
      (DayTripleLeftGenN T F F F ((a,b),c) ((x,y),z)))).
  - apply func_proper.
    exact (day_associator_inv_gen T A F F F ((a,b),c) ((x,y),z)).
  - transitivity (fmap F (A.1 ((a,b),c))
      (ML (T (T (a,b),c))
        (DayTripleLeftGenN T F F F ((a,b),c) ((x,y),z)))).
    + exact (nat_naturality ML (A.1 ((a,b),c))
        (DayTripleLeftGenN T F F F ((a,b),c) ((x,y),z))).
    + apply func_proper. exact (day_mul_l_compute a b c x y z).
Qed.

(** Associativity of the full Day multiplication is equivalent to the
    ordinary lax associativity equation on the restricted binary operation. *)

(** 完整 Day 乘法的结合律等价于受限二元操作上的通常 lax 结合方程。 *)

Theorem day_mul_assoc_law
  : ML ≈N MR ∘Nv DayAssociatorN T A F F F
    ↔ ∀ a b c (x : F a) (y : F b) (z : F c),
      fmap F (A.1 ((a,b),c)) (β (T (a,b),c) (β (a,b) (x,y),z))
      ≈S β (a,T (b,c)) (x,β (b,c) (y,z)).
Proof.
  split; intros H.
  - intros a b c x y z.
    pose (v := DayTripleRightGenN T F F F ((a,b),c) ((x,y),z)).
    transitivity (ML (T (a,T (b,c)))
      (DayAssociatorInvN T A F F F (T (a,T (b,c))) v)).
    + symmetry. exact (day_mul_assoc_inv_compute a b c x y z).
    + transitivity (MR (T (a,T (b,c)))
        (DayAssociatorN T A F F F (T (a,T (b,c)))
          (DayAssociatorInvN T A F F F (T (a,T (b,c))) v))).
      * exact (H (T (a,T (b,c)))
          (DayAssociatorInvN T A F F F (T (a,T (b,c))) v)).
      * transitivity (MR (T (a,T (b,c))) v).
        -- apply func_proper.
           exact (day_associator_inv_r_at T A F F F (T (a,T (b,c))) v).
        -- exact (day_mul_r_compute a b c x y z).
  - assert (Hinv : (ML ∘Nv DayAssociatorInvN T A F F F) ≈N MR).
    { apply (day_triple_right_nat_ext T F F F).
      intros [[a b] c] [[x y] z].
      transitivity (fmap F (A.1 ((a,b),c))
        (β (T (a,b),c) (β (a,b) (x,y),z))).
      - exact (day_mul_assoc_inv_compute a b c x y z).
      - transitivity (β (a,T (b,c)) (x,β (b,c) (y,z))).
        + exact (H a b c x y z).
        + symmetry. exact (day_mul_r_compute a b c x y z). }
    intros X v.
    transitivity (ML X (DayAssociatorInvN T A F F F X
      (DayAssociatorN T A F F F X v))).
    + apply func_proper. symmetry.
      exact (day_associator_inv_l_at T A F F F X v).
    + exact (Hinv X (DayAssociatorN T A F F F X v)).
Qed.

End MultiplicationDiagrams.

(** ** Pointwise Lax Coherence for the Same Operations

    Fix a monoidal source and a setoid-valued functor. A unit value and a
    natural binary operation satisfy the native lax diagrams exactly when
    their value equations hold. The existing lax interface remains the
    complete structure; this predicate merely compares fixed data. *)

(** ** 相同运算的逐点 Lax 相干性

    固定幺半来源及广集值函子。单位值和自然二元操作满足原生 lax 图，当且
    仅当其值方程成立。完整结构仍使用已有 lax 接口，此谓词仅比较固定数据。 *)

Section PointwiseLax.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}.
Let T
  : Fct (C ×C C) C
  := tensorF.
Let I
  : C
  := 𝐈.

(** Fixed-data coherence keeps the chosen base unitors and associator. *)

(** 固定数据的相干性保留选定基单位子和结合子。 *)

Definition is_day_lax {F : Fct C (SetCat@{u p _ _})}
    (e : F I) (β : DayValuesF F F ⇒ (F ∘F T))
  : Type
  := (∀ X (x : F X),
        fmap F λ[X] (β (I,X) (e,x)) ≈S x) ∧
     (∀ X (x : F X),
        fmap F ρ[X] (β (X,I) (x,e)) ≈S x) ∧
     (∀ a b c (x : F a) (y : F b) (z : F c),
        fmap F α[a; b; c]
          (β (T (a,b),c) (β (a,b) (x,y),z)) ≈S
        β (a,T (b,c)) (x,β (b,c) (y,z))).

(** A native lax functor satisfies the pointwise equations by evaluation. *)

(** 对原生 lax 函子求值即得逐点方程。 *)

Lemma lax_day_coherence (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : is_day_lax (φ₀[L] tt) (LaxDayTensorN L).
Proof.
  split; [| split].
  - intros X x.
    exact (lax_unit_l (LaxMonoidalFct_hasLaxMonoidalF L) X (tt,x)).
  - intros X x.
    exact (lax_unit_r (LaxMonoidalFct_hasLaxMonoidalF L) X (x,tt)).
  - intros a b c x y z.
    exact (lax_assoc
      (LaxMonoidalFct_hasLaxMonoidalF L) a b c ((x,y),z)).
Qed.

(** Recover the existing complete lax interface from those same operations. *)

(** 从相同运算恢复已有的完整 lax 接口。 *)

Program Definition DayOperationLax
    {F : Fct C (SetCat@{u p _ _})}
    (e : F I) (β : DayValuesF F F ⇒ (F ∘F T))
    (H : is_day_lax e β)
  : LaxMonoidalFct C (SetCat@{u p _ _})
  := MakeLaxMonoidalFct F
    {|lax_unit := DayLaxUnit e
    ; lax_tensorN := DayLaxTensorN β
    |}.
Next Obligation.
  intros [t x]. destruct t. exact (fst H X x).
Qed.
Next Obligation.
  intros [x t]. destruct t. exact (fst (snd H) X x).
Qed.
Next Obligation.
  intros [[x y] z]. exact (snd (snd H) X Y Z x y z).
Qed.

(** Equivalent unit values and binary operations satisfy the same coherence.
    Transport only their equations, never their proof records. *)

(** 等价单位值与二元操作满足相同相干性；只运输其方程，不比较证明记录。 *)

Lemma day_lax_transport {F : Fct C (SetCat@{u p _ _})}
    (e e' : F I) (β β' : DayValuesF F F ⇒ (F ∘F T))
    (He : e ≈S e') (Hβ : β ≈N β') (H : is_day_lax e β)
  : is_day_lax e' β'.
Proof.
  destruct H as [Hl [Hr Ha]]. split; [| split].
  - intros X x. transitivity (fmap F λ[X]
      (β (I,X) (e,x))); [| exact (Hl X x)].
    apply func_proper.
    transitivity (β' (I,X) (e,x)).
    + apply func_proper.
      split; [symmetry; exact He | reflexivity].
    + symmetry. exact (Hβ (I,X) (e,x)).
  - intros X x. transitivity (fmap F ρ[X]
      (β (X,I) (x,e))); [| exact (Hr X x)].
    apply func_proper.
    transitivity (β' (X,I) (x,e)).
    + apply func_proper.
      split; [reflexivity | symmetry; exact He].
    + symmetry. exact (Hβ (X,I) (x,e)).
  - intros a b c x y z.
    assert (K : β' (T (a,b),c) (β' (a,b) (x,y),z) ≈S
      β (T (a,b),c) (β (a,b) (x,y),z)).
    { transitivity (β' (T (a,b),c) (β (a,b) (x,y),z)).
      - apply func_proper.
        split; [symmetry; exact (Hβ (a,b) (x,y)) | reflexivity].
      - symmetry. exact (Hβ (T (a,b),c) (β (a,b) (x,y),z)). }
    transitivity (fmap F α[a; b; c]
      (β (T (a,b),c) (β (a,b) (x,y),z))).
    + apply func_proper. exact K.
    + transitivity (β (a,T (b,c)) (x,β (b,c) (y,z)));
        [exact (Ha a b c x y z) |].
      transitivity (β' (a,T (b,c)) (x,β (b,c) (y,z))).
      * exact (Hβ (a,T (b,c)) (x,β (b,c) (y,z))).
      * apply func_proper.
        split; [reflexivity | exact (Hβ (b,c) (y,z))].
Qed.

End PointwiseLax.

(** ** Fixed-Data Monoid Characterization

    Fix a monoidal base and a uniform family of selected Day convolutions.
    Keep those same choices throughout both presentations; the derived
    tensor map is compared by natural equality, not by record equality. *)

(** ** 固定数据上的幺半群刻画

    固定幺半基及统一选定的 Day 卷积族。两个呈现始终保留相同选择；导出张量
    映射按自然相等比较，不要求记录相等。 *)

Section MonoidCharacterization.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}
  `{HD : !HasDayFamily (tensorF (C := C))}.

(** The three monoid diagrams are precisely the lax value equations.
    All coend existence and size conditions remain in [HD]. *)

(** 三个幺半群图恰好对应 lax 值方程；全部 coend 存在及大小条件仍在 [HD] 中。 *)

Theorem day_monoid_laws {F : FctCat C (SetCat@{u p _ _})}
    (η : DayUnitF 𝐈 ⇒ F)
    (μ : DayF tensorF F F ⇒ F)
  : IsMonoidObj F η μ
    ↔ is_day_lax (day_unit_value η)
        (DayRestrictN tensorF μ).
Proof.
  unfold is_day_lax.
  split; [intros [Hl Hr Ha]; split;
    [| split] | intros [Hl [Hr Ha]]; constructor].
  - apply (fst (day_unit_l_law η μ)).
    rewrite <- (day_monoidal_map η IdN). exact Hl.
  - apply (fst (day_unit_r_law η μ)).
    rewrite <- (day_monoidal_map IdN η). exact Hr.
  - apply (fst (day_mul_assoc_law μ)).
    rewrite <- (day_monoidal_map μ IdN),
      <- (day_monoidal_map IdN μ). exact Ha.
  - pose proof (snd (day_unit_l_law η μ) Hl) as K.
    rewrite <- (day_monoidal_map η IdN) in K. exact K.
  - pose proof (snd (day_unit_r_law η μ) Hr) as K.
    rewrite <- (day_monoidal_map IdN η) in K. exact K.
  - pose proof (snd (day_mul_assoc_law μ) Ha) as K.
    rewrite <- (day_monoidal_map μ IdN),
      <- (day_monoidal_map IdN μ) in K. exact K.
Qed.

End MonoidCharacterization.

(** ** Constructive Structure Conversions

    Fix the same monoidal base and explicit convolution choices. The native
    cartesian setoid target is unchanged. Both conversions retain the
    underlying functor and compare their operations in designated equality. *)

(** ** 构造性的结构转换

    固定相同幺半基及显式卷积选择，保持原生笛卡尔广集目标。两个转换均保留
    底层函子，并按指定相等比较其运算。 *)

Section StructureConversions.
Universes u p.
Context {C : Cat} `{MC : !HasMonoidal C}
  `{HD : !HasDayFamily (tensorF (C := C))}.

(** Extending a lax unit and tensorator satisfies the Day monoid diagrams. *)

(** 延拓 lax 单位和张量子即满足 Day 幺半群图。 *)

Lemma lax_day_monoid_laws
    (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : IsMonoidObj (L : FctCat C (SetCat@{u p _ _}))
      (DayUnitExtN (φ₀[L] tt))
      (DayExtN tensorF (LaxDayTensorN L)).
Proof.
  apply (snd (day_monoid_laws _ _)).
  refine (day_lax_transport (φ₀[L] tt) _
    (LaxDayTensorN L) _ _ _ (lax_day_coherence L)).
  - symmetry. exact (day_unit_value_ext (φ₀[L] tt)).
  - symmetry.
    exact (day_restrict_ext tensorF (LaxDayTensorN L)).
Qed.

(** A lax monoidal functor is a monoid for the selected Day structure. *)

(** Lax monoidal 函子构成选定 Day 结构下的幺半群。 *)

Program Definition LaxDayMonoid
    (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : MonoidObj (FctCat C (SetCat@{u p _ _}))
  := MakeMonoidObj L
    {|monoid_obj_unit := DayUnitExtN (φ₀[L] tt)
    ; monoid_obj_mul := DayExtN tensorF (LaxDayTensorN L)
    ; isMonoidObj := lax_day_monoid_laws L
    |}.

(** Restrict a Day monoid by Yoneda evaluation and binary generation. *)

(** 通过 Yoneda 求值与二元生成，限制 Day 幺半群。 *)

Definition DayMonoidLax
    (M : MonoidObj (FctCat C (SetCat@{u p _ _})))
  : LaxMonoidalFct C (SetCat@{u p _ _})
  := DayOperationLax
      (day_unit_value e[M])
      (DayRestrictN tensorF m[M])
      (fst (day_monoid_laws e[M] m[M]) (isMonoidObj M)).

(** The Day unit survives restriction followed by extension. *)

(** Day 单位在先限制后延拓的往返中保持不变。 *)

Lemma day_monoid_unit_roundtrip
    (M : MonoidObj (FctCat C (SetCat@{u p _ _})))
  : e[LaxDayMonoid (DayMonoidLax M)] ≈N e[M].
Proof.
  exact (day_unit_ext_value e[M]).
Qed.

(** The Day multiplication survives the same round trip. *)

(** Day 乘法在相同往返中保持不变。 *)

Lemma day_monoid_mul_roundtrip
    (M : MonoidObj (FctCat C (SetCat@{u p _ _})))
  : m[LaxDayMonoid (DayMonoidLax M)] ≈N m[M].
Proof.
  transitivity (DayExtN tensorF
    (DayRestrictN tensorF m[M])).
  - apply (day_ext_proper tensorF
      (F := (M : Ob _)) (G := (M : Ob _)) (H := (M : Ob _))
      (HD := hasDay (HasDayFamily := HD) (M : Ob _) (M : Ob _))).
    intros [X Y] [x y]. reflexivity.
  - exact (day_ext_restrict tensorF m[M]).
Qed.

(** The native lax unit survives extension followed by restriction. *)

(** 原生 lax 单位在先延拓后限制的往返中保持不变。 *)

Lemma day_lax_unit_roundtrip
    (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : φ₀[DayMonoidLax (LaxDayMonoid L)] ≈ φ₀[L].
Proof.
  intros []. exact (day_unit_value_ext (φ₀[L] tt)).
Qed.

(** The native tensorator survives that round trip in natural equality. *)

(** 原生张量子在该往返中按自然相等保持不变。 *)

Lemma day_lax_tensor_roundtrip
    (L : LaxMonoidalFct C (SetCat@{u p _ _}))
  : lax_tensorN
    (LaxMonoidalFct_hasLaxMonoidalF (DayMonoidLax (LaxDayMonoid L)))
    ≈N lax_tensorN (LaxMonoidalFct_hasLaxMonoidalF L).
Proof.
  intros q xy.
  exact (day_restrict_ext tensorF (LaxDayTensorN L) q xy).
Qed.

End StructureConversions.
