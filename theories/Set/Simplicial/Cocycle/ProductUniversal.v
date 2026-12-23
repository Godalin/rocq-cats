From Cats.Set.Simplicial Require Export Cocycle.Product.
From Cats Require Import
  Cat.Functor.FiniteProducts
  Cat.Product.Transport
  Cat.Isomorphism.
From Cats.Set.Category Require Import Product.

(** * The Full Product Property of Cocycle Models

    Transport the existing pointwise product through the selected natural
    isomorphism. This retains its mediator and does not reprove uniqueness. *)

(** * Cocycle 模型的完整积性质

    沿选定自然同构运输已有点态积，保留其中介而不重新证明唯一性。 *)

(** ** The Actual Product Cone

    Fix two independent coefficient monoids and ambient sizes. The cone
    uses the original coefficient projections and is not a global choice. *)

(** ** 实际积锥

    固定两个独立系数幺半群及环境大小。锥使用原系数投影，不设为全局选择。 *)

Section ProductCone.
Universes u p.
Context (M N : Monoid).
Let X : Fct (Δ^op) SetCat@{u p _ _} := Z²(M).
Let Y : Fct (Δ^op) SetCat@{u p _ _} := Z²(N).
Let P : Fct (Δ^op) SetCat@{u p _ _} := Z²(CocycleProductMonoid M N).
Let p1 : P ⇒ X := CocycleCoefficientN (CocycleProductFstF M N).
Let p2 : P ⇒ Y := CocycleCoefficientN (CocycleProductSndF M N).

(** The candidate product UP transports the selected pointwise mediator. *)

(** 候选积泛性质运输选定点态中介。 *)

Definition cocycle_model_product_universal
  : @is_product (FctCat (Δ^op) SetCat@{u p _ _}) X Y P p1 p2.
Proof.
  pose (i := @iso_symm (FctCat (Δ^op) SetCat@{u p _ _}) _ _
    (CocycleProductSplitN M N;
      nat_iso_is_iso (CocycleProductSplitN M N) (cocycle_product_split_is_iso M N))).
  refine (product_apex_iso
    (pointwise_product_universal (Δ^op) SetCat X Y) i p1 p2 _ _).
  - intros n [c d]. refine {|lower := _|}. apply two_cocycle_pair_β1.
  - intros n [c d]. refine {|lower := _|}. apply two_cocycle_pair_β2.
Defined.

(** The mediator keeps both actual incoming maps from any simplicial source. *)

(** 对任意单纯源，中介保留两个实际输入映射。 *)

Definition CocycleModelPairN {A : Fct (Δ^op) SetCat@{u p _ _}}
    (f : A ⇒ X) (g : A ⇒ Y) : A ⇒ P
  := (cocycle_model_product_universal A f g).1.

(** First projection of the transported pairing. *)

(** 运输配对的第一投影。 *)

Lemma cocycle_model_pair_β1 {A : Fct (Δ^op) SetCat@{u p _ _}} (f : A ⇒ X) (g : A ⇒ Y)
  : (p1 ∘Nv CocycleModelPairN f g) ≈N f.
Proof. exact (fst (this (cocycle_model_product_universal A f g).2)). Qed.

(** Second projection of the transported pairing. *)

(** 运输配对的第二投影。 *)

Lemma cocycle_model_pair_β2 {A : Fct (Δ^op) SetCat@{u p _ _}} (f : A ⇒ X) (g : A ⇒ Y)
  : (p2 ∘Nv CocycleModelPairN f g) ≈N g.
Proof. exact (snd (this (cocycle_model_product_universal A f g).2)). Qed.

(** The two projected maps reconstruct any actual incoming transformation. *)

(** 两个投影映射重构任意实际输入变换。 *)

Lemma cocycle_model_pair_η {A : Fct (Δ^op) SetCat@{u p _ _}} (h : A ⇒ P)
  : CocycleModelPairN (p1 ∘Nv h) (p2 ∘Nv h) ≈N h.
Proof.
  symmetry. apply (that (cocycle_model_product_universal A (p1 ∘Nv h) (p2 ∘Nv h)).2).
  split; reflexivity.
Qed.

(** The original coefficient projections jointly detect natural equality. *)

(** 原系数投影共同检测自然相等。 *)

Lemma cocycle_model_product_ext {A : Fct (Δ^op) SetCat@{u p _ _}} (f g : A ⇒ P)
    (H1 : (p1 ∘Nv f) ≈N (p1 ∘Nv g)) (H2 : (p2 ∘Nv f) ≈N (p2 ∘Nv g))
  : f ≈N g.
Proof. exact (product_cone_ext cocycle_model_product_universal H1 H2). Qed.

(** Pairing commutes with arbitrary precomposition of the source. *)

(** 配对与源的任意预复合交换。 *)

Lemma cocycle_model_pair_pre {A B : Fct (Δ^op) SetCat@{u p _ _}}
    (f : A ⇒ X) (g : A ⇒ Y) (k : B ⇒ A)
  : (CocycleModelPairN f g ∘Nv k) ≈N CocycleModelPairN (f ∘Nv k) (g ∘Nv k).
Proof.
  apply (cocycle_model_product_ext _ _).
  - transitivity (f ∘Nv k).
    + intros n c. exact (cocycle_model_pair_β1 f g n (k n c)).
    + symmetry. apply cocycle_model_pair_β1.
  - transitivity (g ∘Nv k).
    + intros n c. exact (cocycle_model_pair_β2 f g n (k n c)).
    + symmetry. apply cocycle_model_pair_β2.
Qed.

(** Respectfulness follows from the two projection laws, without new fields. *)

(** 保相等性由两个投影律导出，不添加新字段。 *)

#[export] Instance cocycle_model_pair_proper {A : Fct (Δ^op) SetCat@{u p _ _}}
  : Proper (NatEq ==> NatEq ==> NatEq) (@CocycleModelPairN A).
Proof.
  intros f f' H g g' K. apply (cocycle_model_product_ext _ _).
  - transitivity f; [apply cocycle_model_pair_β1 |].
    transitivity f'; [exact H | symmetry; apply cocycle_model_pair_β1].
  - transitivity g; [apply cocycle_model_pair_β2 |].
    transitivity g'; [exact K | symmetry; apply cocycle_model_pair_β2].
Qed.

End ProductCone.
