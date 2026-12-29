From Cats.Cat Require Import
  Core
  Functor.Core
  Natural
  Isomorphism
  CCC.Core
  CCC.Functor
  Terminal
  Product.Core
  Exponential.Core
  Presheaf.Core
  Presheaf.Kripke
  Presheaf.Exponential.
From Cats.Set.Category Require Import
  Core
  Product
  Terminal
  Hom.

#[local]
Open Scope ob_scope.
#[local]
Open Scope hom_scope.

(** * Cartesian Closed Yoneda Embedding

    Pair generalized elements pointwise. At a function
    object the inverse probes a family at the two
    projections from a product. *)

(** * 笛卡尔闭的 Yoneda 嵌入

    广义元素逐点配对。在函数对象处，逆映射以积的两个
    投影探测函数族。 *)

Section Representables.
Universes o b l.
Context (C : CCC@{o b b l l}).
Let P := Psh_CCC@{o b b l b _ _ _ _ _} C.
Let Y : Fct C P := @Embedding C.

#[program]
Definition Embedding_PreservesTerminal
  : PreservesTerminal Y
  := {|fct_terminal F :=
    (MakeNat
      {|nt Z := MakeFunS_resp {|resp_func _ := !|}|}
      {|nat_naturality := _|}; _)|}.
Next Obligation. intros x y h. reflexivity. Qed.
Next Obligation. intro x. symmetry. apply term_comp_l. Qed.
Next Obligation.
  split; [trivial | intros f _ Z z]. apply term_η.
Qed.

#[program]
Definition Embedding_PreservesProduct
  : PreservesProduct Y
  := {|fct_product X U F f g :=
    (MakeNat
      {|nt Z := MakeFunS_resp
        {|resp_func z := ⟨f Z z, g Z z⟩|}|}
      {|nat_naturality := _|}; _)|}.
Next Obligation.
  intros x y h. apply product_pair_proper; now apply func_proper.
Qed.
Next Obligation.
  intro z. cbn. rewrite product_comp_r.
  apply product_pair_proper.
  - exact (nat_naturality f f0 z).
  - exact (nat_naturality g f0 z).
Qed.
Next Obligation.
  split.
  - split; intros Z z; [apply product_β1 | apply product_β2].
  - intros h [p q] Z z.
    apply product_pair_unique. split; [apply p | apply q].
Qed.

#[program]
Definition representable_curry (X U Z : C)
  : Hom[SetCat] (KripkeFunctionS (Y X) (Y U) Z)
      (Y (U ^ X) Z)
  := MakeFunS_resp
    {|resp_func k := ƛ (k (Z × X)%ob π1 π2)|}.
Next Obligation. intros k j h. apply exp_curry_proper. apply h. Qed.

#[program]
Definition Embedding_IsCCCF
  : @IsCCCF C P Y
  :=
  {|IsCCCF_preservesTerminal := Embedding_PreservesTerminal
  ; IsCCCF_preservesProduct := Embedding_PreservesProduct
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  apply nat_iso_is_iso. intro Z.
  exists (representable_curry X Y0 Z).
  split.
  - intro h. etransitivity; [|apply (exp_η h)].
    apply exp_curry_proper. unfold uncurry.
    rewrite cross_η, comp_id_l. reflexivity.
  - intros k W f a.
    pose (h := k (@Prod C _ Z X) π1 π2).
    transitivity (h ∘ ⟨f,a⟩).
    + etransitivity; [|apply comp_proper;
        [apply (exp_β h) | reflexivity]].
      unfold uncurry. rewrite comp_assoc, cross_η,
        product_comp_r, !comp_assoc, product_β1,
        product_β2, comp_id_l. reflexivity.
    + unfold h. etransitivity.
      * exact (@kripke_naturality C (Y X) (Y Y0) Z
          k k _ _ π1 ⟨f,a⟩ π2).
      * apply kripke_apply_proper.
        -- apply product_β1.
        -- apply product_β2.
Defined.

Definition EmbeddingCCCF
  : CCCFct C P
  := CCCFctOfIsCCCF Y Embedding_IsCCCF.

End Representables.

(** ** Reconstructing an Arrow

    For any functor naturally isomorphic to the Yoneda
    embedding, evaluate the image of an arrow at the
    transported identity and return along the comparison. *)

(** ** 重构箭头

    对任意自然同构于 Yoneda 嵌入的函子，在搬运后的恒等
    态射处求值箭头的像，再沿比较返回。 *)

Section Reconstruction.
Context {D : Cat} {J : Fct D (Psh D)}
    (a : J ≅N @Embedding D).

Definition yoneda_readback {X U : D} (f : Hom X U)
  : Hom X U
  := a.1 U X (fmap J f X ((a.2 X).1 X id)).

Lemma yoneda_readback_sound {X U : D} (f : Hom X U)
  : yoneda_readback f ≈ f.
Proof.
  etransitivity.
  - exact (nat_naturality a.1 f X ((a.2 X).1 X id)).
  - etransitivity; [|apply comp_id_r].
    apply comp_proper; [reflexivity |].
    exact (snd (a.2 X).2 X id).
Qed.

End Reconstruction.
