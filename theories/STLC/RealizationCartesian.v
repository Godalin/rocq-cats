From Cats Require Export
  STLC.RealizationProducts.
From Cats Require Import
  STLC.CategoricalGluing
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

(** * Finite-Product Comparisons of the Actual Relation Objects

    Pair the accepted relation-diagram comparison with a syntax beta/eta
    comparison on the base. The comma isomorphism criterion then compares
    the full Gluing objects, not only their left diagrams. *)

(** * 实际关系对象的有限积比较

    将已接收的关系图式比较与基上的语法 βη 比较配对，再用逗号同构判据
    比较完整粘合对象，而不仅是其左图式。 *)

Local Open Scope stlc_ty_scope.
Local Open Scope stlc_tm_scope.

(** ** The Original Objects and Their Selected Projections

    Bind each original categorical relation object once and read its
    actual projections. Semantic and equation bounds remain independent;
    no reconstructed functor or commuting-law records are compared. *)

(** ** 原对象及其选定投影

    绑定每个原范畴关系对象并读取其实际投影。语义与等式界限保持独立；
    不比较重建的函子或交换律记录。 *)

Section RealizationCartesian.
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

(** The syntax comparison observes the two term projections. *)

(** 语法比较观察两个项投影。 *)

Program Definition RealizationSyntaxProductN (A U : Ty B)
  : S (ty_prod A U) ⇒ PointwiseProductF (S A) (S U)
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func t :=
            ({|lower := tm_fst (lower t)|}, {|lower := tm_snd (lower t)|})
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros [t] [v] [h]. split; refine {|lower := _|}.
  - exact (tm_eq_fst h).
  - exact (tm_eq_snd h).
Qed.
Next Obligation. intros [t]. split; refine {|lower := _|}; reflexivity. Qed.

(** Its inverse forms the original syntactic pair. *)

(** 其逆构造原语法配对。 *)

Program Definition RealizationSyntaxProductInvN (A U : Ty B)
  : PointwiseProductF (S A) (S U) ⇒ S (ty_prod A U)
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func t := {|lower := tm_pair (lower (fst t)) (lower (snd t))|}
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros [[t] [v]] [[t'] [v']] [[ht] [hv]].
  exact {|lower := tm_eq_pair ht hv|}.
Qed.
Next Obligation. intros [[t] [v]]. refine {|lower := _|}. reflexivity. Qed.

(** Beta and eta compare syntax values, without native equality of terms. *)

(** β 与 η 比较语法值，而非项的原生相等。 *)

Lemma realization_syntax_product_inv_l (A U : Ty B)
  : (RealizationSyntaxProductInvN A U ∘Nv RealizationSyntaxProductN A U) ≈N IdN.
Proof. intros Γ [t]. exact {|lower := tm_eq_product_η t|}. Qed.

(** The two beta equations give the reverse composite. *)

(** 两条 β 方程给出反向复合。 *)

Lemma realization_syntax_product_inv_r (A U : Ty B)
  : (RealizationSyntaxProductN A U ∘Nv RealizationSyntaxProductInvN A U) ≈N IdN.
Proof.
  intros Γ [[t] [v]]. split; refine {|lower := _|}.
  - exact (tm_eq_product_β1 t v).
  - exact (tm_eq_product_β2 t v).
Qed.

(** The syntax legs form an explicit natural isomorphism. *)

(** 语法锥腿组成显式自然同构。 *)

Definition realization_syntax_product_iso (A U : Ty B)
  : S (ty_prod A U) ≅N PointwiseProductF (S A) (S U)
  := (RealizationSyntaxProductN A U;
      λ Γ, (RealizationSyntaxProductInvN A U Γ;
        (realization_syntax_product_inv_l A U Γ,
         realization_syntax_product_inv_r A U Γ))).

(** Combine the original relation and syntax comparisons in one actual
    Gluing square, using precisely its selected product object. *)

(** 将原关系比较与语法比较组合为实际粘合方形，使用其选定积对象。 *)

Program Definition RealizationGluingProductM (A U : Ty B)
  : @Hom G (O (ty_prod A U)) ((O A × O U)%ob)
  :=
  {|CommaHom_commaSides :=
    {|comma_left := RealizationProductN A U
    ; comma_right := RealizationSyntaxProductN A U
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation.
  intros Γ [[[t] [[a v]]] h]. split; refine {|lower := _|}; reflexivity.
Qed.

(** Apply the componentwise comma criterion to the independently
    specified left and base inverse maps. *)

(** 对独立指定的左侧与基逆映射应用逐分量逗号判据。 *)

Definition realization_gluing_product_iso (A U : Ty B)
  : is_iso (RealizationGluingProductM A U)
  := comma_is_iso (RealizationGluingProductM A U)
      (nat_iso_is_iso (RealizationProductN A U) (realization_product_iso A U).2)
      (nat_iso_is_iso (RealizationSyntaxProductN A U)
        (realization_syntax_product_iso A U).2).

(** Syntax unit maps to the chosen terminal diagram. *)

(** 语法单位映到选定终图式。 *)

Definition RealizationSyntaxUnitN : S ty_unit ⇒ ConstF (W^op) UnitS
  := PointwiseTerminalN (W^op) SetCat (S ty_unit).

(** Its inverse chooses the actual unit term. *)

(** 其逆选择实际单位项。 *)

Program Definition RealizationSyntaxUnitInvN : ConstF (W^op) UnitS ⇒ S ty_unit
  := MakeNat
    {|nt Γ := MakeFunS_resp {|resp_func _ := {|lower := tm_unit|}|}|}
    {|nat_naturality := _|}.
Next Obligation. intros x y H. refine {|lower := _|}. apply tm_eq_refl. Qed.
Next Obligation. intros x. refine {|lower := _|}. apply tm_eq_refl. Qed.

(** Unit eta supplies the first inverse equation. *)

(** 单位 η 提供第一条互逆方程。 *)

Lemma realization_syntax_unit_inv_l
  : (RealizationSyntaxUnitInvN ∘Nv RealizationSyntaxUnitN) ≈N IdN.
Proof. intros Γ [t]. refine {|lower := _|}. symmetry. exact (tm_eq_unit_η t). Qed.

(** The reverse equation compares the single unit observation. *)

(** 反向方程比较唯一的单位观察。 *)

Lemma realization_syntax_unit_inv_r
  : (RealizationSyntaxUnitN ∘Nv RealizationSyntaxUnitInvN) ≈N IdN.
Proof. intros Γ x. exact tt. Qed.

(** Syntax unit is explicitly isomorphic to the terminal diagram. *)

(** 语法单位显式同构于终图式。 *)

Definition realization_syntax_unit_iso : S ty_unit ≅N ConstF (W^op) UnitS
  := (RealizationSyntaxUnitN;
      λ Γ, (RealizationSyntaxUnitInvN Γ;
        (realization_syntax_unit_inv_l Γ, realization_syntax_unit_inv_r Γ))).

(** Both unit diagram comparisons form the actual terminal Gluing square. *)

(** 两个单位图式比较组成实际的终粘合方形。 *)

Program Definition RealizationGluingUnitM : @Hom G (O ty_unit) (@Term G gluing_terminal)
  :=
  {|CommaHom_commaSides :=
    {|comma_left := RealizationUnitN
    ; comma_right := RealizationSyntaxUnitN
    |}
  ; CommaHom_isCommaHom := {|comma_comm := _|}
  |}.
Next Obligation. intros Γ z. exact tt. Qed.

(** Its inverse retains the old realized unit and the syntactic unit. *)

(** 其逆保留原已实现单位及语法单位。 *)

Definition realization_gluing_unit_iso : is_iso RealizationGluingUnitM
  := comma_is_iso RealizationGluingUnitM
      (nat_iso_is_iso RealizationUnitN realization_unit_iso.2)
      (nat_iso_is_iso RealizationSyntaxUnitN realization_syntax_unit_iso.2).

(** ** The Object-Indexed Finite-Product Model

    Select exactly the original relation objects, retaining the ambient
    Gluing Hom setoids via InducedCat. Transport only their selected
    terminal and product properties; no exponential structure is asserted. *)

(** ** 对象索引的有限积模型

    恰好选取原关系对象，通过 InducedCat 保留环境粘合 Hom 广集。只运输选定
    终性与积性质，不断言指数结构。 *)

Definition RealizationCat : Cat := InducedCat (Ty B) O.

(** The specified unit object is terminal in the ambient Gluing. *)

(** 指定单位对象在环境粘合中为终。 *)

Definition realization_gluing_unit_terminal : @is_terminal G (O ty_unit)
  := terminal_iso (@terminal_universal G gluing_terminal)
      (iso_symm (RealizationGluingUnitM; realization_gluing_unit_iso)).

(** The specified product cone is transported from the chosen ambient
    product. The inverse equation is solved by the general iso equation. *)

(** 指定积锥从选定环境积运输而来，逆方程由一般同构方程求解。 *)

Program Definition realization_gluing_product_universal (A U : Ty B)
  : @is_product G (O A) (O U) (O (ty_prod A U))
      (π1 ∘ RealizationGluingProductM A U) (π2 ∘ RealizationGluingProductM A U)
  := product_apex_iso (@product_universal G gluing_products (O A) (O U))
      (iso_symm (RealizationGluingProductM A U; realization_gluing_product_iso A U))
      _ _ _ _.
Next Obligation.
  apply (snd (iso_move_r
    (iso_symm (RealizationGluingProductM A U; realization_gluing_product_iso A U))
    _ _)). reflexivity.
Qed.
Next Obligation.
  apply (snd (iso_move_r
    (iso_symm (RealizationGluingProductM A U; realization_gluing_product_iso A U))
    _ _)). reflexivity.
Qed.

(** Restrict the ambient terminal mediator to the selected object indices. *)

(** 将环境终中介限制到选定对象索引。 *)

Program Definition RealizationCat_HasTerminal : HasTerminal RealizationCat
  :=
  {|Term := ty_unit
  ; terminal_universal X := realization_gluing_unit_terminal (O X)
  |}.

(** Restrict the ambient product mediator without changing its maps or
    requiring an equality of the chosen universal-property witnesses. *)

(** 不改变映射地限制环境积中介，不要求选定泛性质见证相等。 *)

Program Definition RealizationCat_HasProduct : HasProduct RealizationCat
  :=
  {|Prod := ty_prod
  ; π1 A U := π1 ∘ RealizationGluingProductM A U
  ; π2 A U := π2 ∘ RealizationGluingProductM A U
  ; product_universal A U Z := realization_gluing_product_universal A U (O Z)
  |}.

(** Assemble one induced category with its own chosen finite products. *)

(** 将同一个诱导范畴与其自身选定有限积装配。 *)

Definition RealizationCartCat : CartCat
  := MakeCartCat RealizationCat RealizationCat_HasTerminal RealizationCat_HasProduct.

(** The original identity-on-Hom inclusion preserves the transported
    terminal and product cones explicitly; importing enables no choice. *)

(** 原 Hom 上恒等嵌入显式保持运输后的终锥与积锥；导入不启用选择。 *)

Program Definition RealizationInclusion_IsCartF
  : @IsCartF _ _ RealizationCat_HasTerminal RealizationCat_HasProduct
      (InducedInclusionF (Ty B) O)
  :=
  {|IsCartF_preservesTerminal :=
      {|fct_terminal := realization_gluing_unit_terminal|}
  ; IsCartF_preservesProduct :=
      {|fct_product := realization_gluing_product_universal|}
  |}.

End RealizationCartesian.
