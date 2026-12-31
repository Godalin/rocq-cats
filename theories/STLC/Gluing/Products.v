From Cats Require Export
  STLC.Gluing.Core.
From Cats Require Import
  Cat.Core
  Cat.Natural
  Cat.Diagram.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Product.Transport
  Cat.Functor.FiniteProducts.
From Cats.Set.Category Require Import
  Core
  Lift
  Product
  Terminal.
From Cats Require Import
  STLC.NbE.LogicalRelation.

(** * Finite Products of the Specified Realization Family

    Compare the existing witness-preserving relation diagrams themselves
    with pointwise terminal and product diagrams. Only stored values are
    compared; the original realization evidence remains present. This is
    not an exponential-closure theorem. *)

(** * 指定实现关系族的有限积

    将现有保留见证的关系图式本身与点态终图式及积图式比较。只比较所存的值，
    原实现证据仍然保留；这里不证明指数封闭性。 *)

Local Open Scope stlc_ty_scope.
Local Open Scope stlc_tm_scope.

(** Compose an inverse equation with an abstract observer before
    specializing to the concrete relation comparisons. *)

(** 在特化到具体关系比较之前，先将抽象观察映射与互逆方程复合。 *)

Local Lemma observer_inverse {C : Cat} {X Y Z : C}
    (f : Hom X Y) (g : Hom Y X) (h : Hom Y Z) (H : f ∘ g ≈ id)
  : (h ∘ f) ∘ g ≈ h.
Proof. rewrite comp_assoc, H, comp_id_r. reflexivity. Qed.

(** ** Original Evidence and Ambient Bounds

    Retain the original independent semantic and equation bounds. The
    common ambient bounds accommodate values and relation evidence without
    identifying their witness fields or lowering their universes. *)

(** ** 原证据与环境界限

    保留原先独立的语义与等式界限。共同环境界限容纳值与关系证据，不识别
    见证字段，也不降低其宇宙。 *)

Section RealizationProducts.
Universes b r s l e u p.
Constraint b <= e.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
(** Bind the old evaluation arrow once and read its actual relation
    endpoint. Its independently chosen internal bounds and law data are
    shared by every map below; no reconstructed-record equality is needed. *)

(** 绑定一次原求值箭头并读取其实际关系端点。以下映射共享其独立选定的内部
    界限与定律数据，无须重建记录相等。 *)

Let target {X Y : Ob P} (_ : @Hom P X Y) : Ob P := Y.
Let evaluation (A : Ty B) : @Hom P _ _
  := OpenEvaluationGlueN@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _} A.
Let R (A : Ty B) : Ob P := target (evaluation A).

(** Decompose both values and retain the two stored realization witnesses. *)

(** 分解两边的值，并保留两个已存实现见证。 *)

Program Definition RealizationProductN (A U : Ty B)
  : R (ty_prod A U) ⇒ PointwiseProductF (R A) (R U)
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
            ((({|lower := tm_fst (lower (fst z.1))|},
                {|lower := fst (lower (snd z.1))|}); fst z.2),
             (({|lower := tm_snd (lower (fst z.1))|},
                {|lower := snd (lower (snd z.1))|}); snd z.2))
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros [[[t] [[a u]]] h] [[[t'] [[a' u']]] h'] [[ht] [[ha hu]]]. split; split; refine {|lower := _|}.
  - exact (tm_eq_fst ht).
  - exact ha.
  - exact (tm_eq_snd ht).
  - exact hu.
Qed.
Next Obligation.
  intros [[[t] [[a u]]] h]. split; split; refine {|lower := _|}; reflexivity.
Qed.

(** Assemble the two syntactic and semantic values. Realization is
    transported along the original product beta equations, with its
    supplied evidence retained as computational input. *)

(** 组合两个语法及语义值。沿原积 β 方程运输实现关系，并将给定证据保留为
    计算输入。 *)

Program Definition RealizationProductInvN (A U : Ty B)
  : PointwiseProductF (R A) (R U) ⇒ R (ty_prod A U)
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func z :=
            (({|lower := tm_pair (lower (fst (fst z).1))
                  (lower (fst (snd z).1))|},
              {|lower := (lower (snd (fst z).1), lower (snd (snd z).1))|}); _)
        |}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  split.
  - exact (realizes_tm_eq A Γ _ _ _
      (tm_eq_sym (tm_eq_product_β1 _ _)) (fst z).2).
  - exact (realizes_tm_eq U Γ _ _ _
      (tm_eq_sym (tm_eq_product_β2 _ _)) (snd z).2).
Defined.
Next Obligation.
  intros [a v] [a' v'] H.
  destruct a as [[[t] [av]] h], a' as [[[t'] [av']] h'],
    v as [[[w] [uv]] k], v' as [[[w'] [uv']] k'].
  destruct H as [[[ht] [ha]] [[hu] [hb]]].
  split; refine {|lower := _|}.
  - exact (tm_eq_pair ht hu).
  - split; assumption.
Qed.
Next Obligation.
  intros [a v]. split; refine {|lower := _|}; reflexivity.
Qed.

(** Reassembling one related pair uses product eta on syntax and the
    original two semantic components. Membership witnesses are ignored
    only by specified equality, not removed from the carrier. *)

(** 重组一个相关配对时，语法使用积 η，语义使用原两分量。指定相等忽略
    隶属见证，但载体不删除这些见证。 *)

Lemma realization_product_inv_l (A U : Ty B)
  : (RealizationProductInvN A U ∘Nv RealizationProductN A U) ≈N IdN.
Proof.
  intros Γ [[[t] [[a u]]] h]. split; refine {|lower := _|}.
  - exact (tm_eq_product_η t).
  - split; reflexivity.
Qed.

(** Decomposing an assembled pair uses the two syntax beta equations. *)

(** 分解已组合的配对使用两条语法 β 方程。 *)

Lemma realization_product_inv_r (A U : Ty B)
  : (RealizationProductN A U ∘Nv RealizationProductInvN A U) ≈N IdN.
Proof.
  intros Γ [a v]. destruct a as [[[t] [av]] h], v as [[[w] [uv]] k].
  split; split; refine {|lower := _|}.
  - exact (tm_eq_product_β1 t w).
  - reflexivity.
  - exact (tm_eq_product_β2 t w).
  - reflexivity.
Qed.

(** The specified relation family itself is naturally isomorphic to the
    pointwise product; its inverse retains the supplied relation evidence. *)

(** 指定关系族本身自然同构于点态积；其逆保留给定关系证据。 *)

Definition realization_product_iso (A U : Ty B)
  : R (ty_prod A U) ≅N PointwiseProductF (R A) (R U)
  := (RealizationProductN A U;
      λ Γ, (RealizationProductInvN A U Γ;
        (realization_product_inv_l A U Γ, realization_product_inv_r A U Γ))).

(** The pointwise terminal map forgets both values and membership. *)

(** 点态终映射忘却两个值及隶属。 *)

Definition RealizationUnitN : R ty_unit ⇒ ConstF (W^op) UnitS
  := PointwiseTerminalN (W^op) SetCat (R ty_unit).

(** The inverse chooses the actual unit term, semantic unit and its
    original unit realization witness. *)

(** 逆选择实际单位项、语义单位及其原有单位实现见证。 *)

Program Definition RealizationUnitInvN : ConstF (W^op) UnitS ⇒ R ty_unit
  := MakeNat
    {|nt Γ := MakeFunS_resp
        {|resp_func _ := (({|lower := tm_unit|}, {|lower := tt|}); tt)|}
    |}
    {|nat_naturality := _|}.
Next Obligation.
  intros x y H. split; refine {|lower := _|}.
  - apply tm_eq_refl.
  - exact tt.
Qed.
Next Obligation.
  intros x. split; refine {|lower := _|}.
  - apply tm_eq_refl.
  - exact tt.
Qed.

(** Unit eta identifies the syntax component, while semantic unit equality
    compares its unique observation without identifying law records. *)

(** 单位 η 识别语法分量；语义单位相等比较唯一观察，而不识别定律记录。 *)

Lemma realization_unit_inv_l
  : (RealizationUnitInvN ∘Nv RealizationUnitN) ≈N IdN.
Proof.
  intros Γ [[[t] [v]] h]. split; refine {|lower := _|}.
  - symmetry. exact (tm_eq_unit_η t).
  - exact tt.
Qed.

(** The other composite is the pointwise unit identity. *)

(** 另一个复合是点态单位恒等。 *)

Lemma realization_unit_inv_r
  : (RealizationUnitN ∘Nv RealizationUnitInvN) ≈N IdN.
Proof. intros Γ x. exact tt. Qed.

(** The specified unit relation is the terminal diagram up to natural
    isomorphism, with transparent chosen inverse data. *)

(** 指定单位关系在自然同构意义下是终图式，并具有透明的选定逆数据。 *)

Definition realization_unit_iso : R ty_unit ≅N ConstF (W^op) UnitS
  := (RealizationUnitN;
      λ Γ, (RealizationUnitInvN Γ;
        (realization_unit_inv_l Γ, realization_unit_inv_r Γ))).

(** Transport the existing pointwise product property along the inverse
    comparison. This gives the specified family its actual product cone,
    without a second proof of the product universal property. *)

(** 沿逆比较运输已有点态积性质，给出指定族的实际积锥，不另证积泛性质。 *)

Definition realization_product_universal (A U : Ty B)
  : @is_product P (R A) (R U) (R (ty_prod A U))
      (PointwiseFstN (W^op) SetCat (R A) (R U) ∘Nv RealizationProductN A U)
      (PointwiseSndN (W^op) SetCat (R A) (R U) ∘Nv RealizationProductN A U)
  := product_apex_iso
      (pointwise_product_universal (W^op) SetCat (R A) (R U))
      (RealizationProductInvN A U;
        (RealizationProductN A U;
          (realization_product_inv_r A U, realization_product_inv_l A U))) _ _
      (observer_inverse (C := P) (RealizationProductN A U) (RealizationProductInvN A U)
        (PointwiseFstN (W^op) SetCat (R A) (R U)) (realization_product_inv_r A U))
      (observer_inverse (C := P) (RealizationProductN A U) (RealizationProductInvN A U)
        (PointwiseSndN (W^op) SetCat (R A) (R U)) (realization_product_inv_r A U)).

(** Transport the existing pointwise terminal property to the specified
    unit relation, retaining its explicit chosen unit term and witness. *)

(** 将已有点态终性运输到指定单位关系，保留显式选定单位项及其见证。 *)

Definition realization_unit_terminal : @is_terminal P (R ty_unit)
  := terminal_iso (pointwise_terminal_universal (W^op) SetCat)
      (RealizationUnitInvN;
        (RealizationUnitN; (realization_unit_inv_r, realization_unit_inv_l))).

(** Splitting the old fundamental-lemma lift agrees with evaluating
    both term projections. This uses only the original evaluation clauses,
    and compares values without equating realization witnesses. *)

(** 分解旧基本引理的提升，与分别求值项的两个投影相符。这里只用原求值
    条款，并只比较值，不令实现见证相等。 *)

Lemma realization_product_evaluation (A U : Ty B) (Γ : Ctx B)
    (t : Tm Γ (ty_prod A U))
  : RealizationProductN A U Γ (evaluation (ty_prod A U) Γ {|lower := t|}) ≈S
      (evaluation A Γ {|lower := tm_fst t|},
       evaluation U Γ {|lower := tm_snd t|}).
Proof. split; split; refine {|lower := _|}; reflexivity. Qed.

(** Pairing two old evaluation lifts agrees with the old lift of the
    paired term. No normalization or new realization induction is used. *)

(** 配对两个原求值提升，与配对项的原提升相符。不使用正规化或新的实现
    关系归纳。 *)

Lemma realization_pair_evaluation (A U : Ty B) (Γ : Ctx B)
    (t : Tm Γ A) (v : Tm Γ U)
  : RealizationProductInvN A U Γ
      (evaluation A Γ {|lower := t|}, evaluation U Γ {|lower := v|}) ≈S
      evaluation (ty_prod A U) Γ {|lower := tm_pair t v|}.
Proof. split; refine {|lower := _|}; [reflexivity | split; reflexivity]. Qed.

(** Every old unit evaluation lift agrees with the chosen terminal point;
    syntax uses unit eta and its semantic value has its unique observation. *)

(** 每个原单位求值提升均与选定终点相等；语法使用单位 η，而语义值只有其
    唯一观察。 *)

Lemma realization_unit_evaluation (Γ : Ctx B) (t : Tm Γ ty_unit)
  : evaluation ty_unit Γ {|lower := t|} ≈S RealizationUnitInvN Γ tt.
Proof.
  split; refine {|lower := _|}.
  - exact (tm_eq_unit_η t).
  - exact tt.
Qed.

End RealizationProducts.
