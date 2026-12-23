From Cats.Set.Vertex Require Export Functor.
From Cats.Set.Category Require Export Product.
From Cats Require Import
  Cat.Core
  Cat.Functor.Product
  Cat.Product.Core.
From Cats.Set.Category Require Import Isomorphism.

(** * Products of Vertex Presentations

    Labels, arrows and specified transport are paired componentwise.
    The diagram correspondence works for every source category, before
    specializing to ordinal diagrams and the vertex nerve. *)

(** * 顶点呈现的积

    标签、箭头和指定运输逐分量配对。图式对应适用于任意源范畴，然后才特化
    到序数图式及顶点 nerve。 *)

(** The product presentation uses the given transports in each factor. *)

(** 积呈现在每个因子中使用给定的运输。 *)

Program Definition VtxProductObjF
    {X : SetC} {Y : SetC} {C : Cat} {D : Cat}
    (T : Fct (EqGpd X) C) (U : Fct (EqGpd Y) D)
  : Fct (EqGpd (X ×S Y)) (C ×C D)
  := PairF (T ∘F EqGpdF (MakeFunS_resp {|resp_func := fst|} : (X ×S Y) →r X))
      (U ∘F EqGpdF (MakeFunS_resp {|resp_func := snd|} : (X ×S Y) →r Y)).
Next Obligation. intros [x y] [x' y'] [p q]. exact p. Defined.
Next Obligation. intros [x y] [x' y'] [p q]. exact q. Defined.

(** ** Splitting and Pairing Product Diagrams

    Fix presentations [T] and [U] into [C] and [D]. Construct the projection
    and pairing functors for their product presentation and compare diagram
    setoids by an isomorphism. *)

(** ** 积图式的分拆与配对

    固定取值于 [C]、[D] 的呈现 [T]、[U]，为积呈现构造投影与配对函子，并以同构比较图式广集。 *)

Section Product.
Context {X : SetC} {Y : SetC} {C : Cat} {D : Cat}
    (T : Fct (EqGpd X) C) (U : Fct (EqGpd Y) D).

(** Projection preserves labels and their specified transports. *)

(** 投影保持标签及其指定运输。 *)

Program Definition VtxFstF
  : VtxProductObjF T U →ᵥ T
  := MakeVtxFct (π1F (VtxCat T) (VtxCat U) ∘F
      InducedProductF X Y T U)
    {|vertex_fct_ob_proper := _
    ; vertex_fct_transport := _
    |}.
Next Obligation. intros [x y] [x' y'] [p q]. exact p. Defined.
Next Obligation. apply vertex_transport_witness_independent. Defined.

(** The second projection likewise preserves transport. *)

(** 第二投影同样保持运输。 *)

Program Definition VtxSndF
  : VtxProductObjF T U →ᵥ U
  := MakeVtxFct (π2F (VtxCat T) (VtxCat U) ∘F
      InducedProductF X Y T U)
    {|vertex_fct_ob_proper := _
    ; vertex_fct_transport := _
    |}.
Next Obligation. intros [x y] [x' y'] [p q]. exact q. Defined.
Next Obligation. apply vertex_transport_witness_independent. Defined.

(** Pair compatible presentation maps by pairing their underlying functors. *)

(** 通过配对底层函子，配对同源呈现映射。 *)

Program Definition VtxPairF {Z : SetC} {E : Cat}
    {V : Fct (EqGpd Z) E} (F : V →ᵥ T) (G : V →ᵥ U)
  : V →ᵥ VtxProductObjF T U
  := MakeVtxFct (InducedProductInvF X Y T U ∘F PairF F G)
    {|vertex_fct_ob_proper := _
    ; vertex_fct_transport := _
    |}.
Next Obligation.
  intros x y p. split.
  - exact (vertex_fct_ob_proper (VtxFct_isVtxFct F) x y p).
  - exact (vertex_fct_ob_proper (VtxFct_isVtxFct G) x y p).
Defined.
Next Obligation. split; apply vertex_fct_transport_witness. Defined.

(** Split a labelled diagram by respectful postcomposition with projections. *)

(** 通过与投影作保相等后复合，拆分带标签图式。 *)

Program Definition vertex_diagram_product_split_resp (J : Cat)
  : VtxDiagramS (VtxProductObjF T U) J →r
      (VtxDiagramS T J ×S VtxDiagramS U J)
  := MakeFunS_resp
    {|resp_func F := (vertex_diagram_postcomp_resp VtxFstF F,
        vertex_diagram_postcomp_resp VtxSndF F)
    |}.
Next Obligation.
  intros F G H. split.
  - exact (func_proper (vertex_diagram_postcomp_resp VtxFstF) F G H).
  - exact (func_proper (vertex_diagram_postcomp_resp VtxSndF) F G H).
Defined.

(** Pair arbitrary labelled diagrams, with paired equality witnesses. *)

(** 配对任意带标签图式，并配对其相等见证。 *)

Program Definition vertex_diagram_product_pair_resp (J : Cat)
  : (VtxDiagramS T J ×S VtxDiagramS U J) →r
      VtxDiagramS (VtxProductObjF T U) J
  := MakeFunS_resp
    {|resp_func FG := InducedProductInvF X Y T U ∘F PairF (fst FG) (snd FG)
    |}.
Next Obligation.
  intros [F G] [F' G'] [[e H] [d K]].
  exists (λ i, (e i, d i)). intros i j f.
  split; [exact (H i j f) | exact (K i j f)].
Defined.

(** Native diagram splitting and pairing are mutually inverse in labelled
    equality. No equality of functions or functor laws is needed. *)

(** 原生图式的拆分及配对在带标签相等下互逆，无需函数或函子定律的相等。 *)

Definition vertex_diagram_product_iso (J : Cat)
  : VtxDiagramS (VtxProductObjF T U) J ≅[SetCat]
      (VtxDiagramS T J ×S VtxDiagramS U J).
Proof.
  exists (vertex_diagram_product_split_resp J),
    (vertex_diagram_product_pair_resp J). split.
  - intros F.
    assert (e : ∀ i, ((fst (F i), snd (F i)) : X ×S Y) ≈S F i).
    { intros i. destruct (F i). split; reflexivity. }
    pose (e1 := λ i, vertex_fct_ob_proper
      (VtxFct_isVtxFct VtxFstF) _ _ (e i)).
    pose (e2 := λ i, vertex_fct_ob_proper
      (VtxFct_isVtxFct VtxSndF) _ _ (e i)).
    exists e. intros i j f. split.
    + change (T⟦e1 j⟧Ob ∘ fst (fmap F f) ≈
        fst (fmap F f) ∘ T⟦e1 i⟧Ob).
      rewrite !vertex_transport_id. transitivity (fst (fmap F f)).
      * exact (@comp_id_l C _ _ (fst (fmap F f))).
      * symmetry. exact (@comp_id_r C _ _ (fst (fmap F f))).
    + change (U⟦e2 j⟧Ob ∘ snd (fmap F f) ≈
        snd (fmap F f) ∘ U⟦e2 i⟧Ob).
      rewrite !vertex_transport_id. transitivity (snd (fmap F f)).
      * exact (@comp_id_l D _ _ (snd (fmap F f))).
      * symmetry. exact (@comp_id_r D _ _ (snd (fmap F f))).
  - intros [F G]. split.
    + exists (λ i, reflexivity (F i : X)). intros i j f.
      rewrite !vertex_transport_id, comp_id_l, comp_id_r. reflexivity.
    + exists (λ i, reflexivity (G i : Y)). intros i j f.
      rewrite !vertex_transport_id, comp_id_l, comp_id_r. reflexivity.
Defined.

(** Pairing preserves prescribed comparisons in both presentation maps. *)

(** 配对保持两个呈现映射的指定比较。 *)

Global Instance vertex_pair_proper {Z : SetC} {E : Cat}
    {V : Fct (EqGpd Z) E}
  : Proper (VtxFctEq ==> VtxFctEq ==> VtxFctEq)
      (VtxPairF (V := V)).
Proof.
  intros F F' H G G' K.
  exact (func_proper
    (vertex_diagram_product_pair_resp (VtxCat V))
    ((F : Fct (VtxCat V) (VtxCat T)),
     (G : Fct (VtxCat V) (VtxCat U)))
    ((F' : Fct (VtxCat V) (VtxCat T)),
     (G' : Fct (VtxCat V) (VtxCat U))) (H, K)).
Defined.

End Product.

(** Independent presentation maps act on both factors. *)

(** 独立呈现映射作用于两个因子。 *)

Definition VtxProductF
    {X : SetC} {Y : SetC} {X' : SetC} {Y' : SetC}
    {C : Cat} {D : Cat} {C' : Cat} {D' : Cat}
    {T : Fct (EqGpd X) C} {U : Fct (EqGpd Y) D}
    {T' : Fct (EqGpd X') C'} {U' : Fct (EqGpd Y') D'}
    (F : T →ᵥ T') (G : U →ᵥ U')
  : VtxProductObjF T U →ᵥ VtxProductObjF T' U'
  := VtxPairF T' U' (F ∘Fᵥ VtxFstF T U) (G ∘Fᵥ VtxSndF T U).

(** Independent products preserve comparison of both factors. *)

(** 独立积保持两个因子的比较。 *)

Global Instance vertex_product_proper
    {X : SetC} {Y : SetC} {X' : SetC} {Y' : SetC}
    {C : Cat} {D : Cat} {C' : Cat} {D' : Cat}
    {T : Fct (EqGpd X) C} {U : Fct (EqGpd Y) D}
    {T' : Fct (EqGpd X') C'} {U' : Fct (EqGpd Y') D'}
  : Proper (VtxFctEq ==> VtxFctEq ==> VtxFctEq)
      (@VtxProductF X Y X' Y' C D C' D' T U T' U').
Proof.
  intros F F' H G G' K. apply vertex_pair_proper;
    apply vertex_comp_proper; try reflexivity; assumption.
Defined.
