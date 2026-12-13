From Cats Require Export
  Cat.Functor.Product.
From Cats Require Import
  Cat.Core
  Cat.Natural.

(** * Bifunctors *)

(** * 双函子 *)

(** ** Uncurrying a Functor-Valued Functor

    Each arrow in the first variable acts by a natural transformation.
    Its naturality makes the two variable actions commute. *)

(** ** 函子值函子的去柯里化

    第一个变量中的每个态射都给出自然变换，其自然性保证两个变量的作用交换。 *)

Program Definition UncurryF {A B C : Cat}
    (F : Fct A (FctCat B C))
  : Fct (A ×C B) C
  := MakeFct
    {|fobj p := F (fst p) (snd p)
    ; fmap X Y f :=
      fmap (F (fst Y)) (snd f) ∘ (fmap F (fst f)) (snd X)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros [u v] [u' v'] [Hu Hv]. cbn in *.
  apply comp_proper.
  - apply fmap_proper. exact Hv.
  - exact (fmap_proper (IsFct := isFct F) u u' Hu (snd X)).
Qed.
Next Obligation.
  destruct X as [a b]. cbn.
  rewrite (fmap_id (IsFct := isFct F) (X := a) b). cbn.
  rewrite fmap_id, comp_id_r. reflexivity.
Qed.
Next Obligation.
  destruct X as [a b], Y as [a' b'], Z as [a'' b''],
    f as [u' v'], g as [u v].
  cbn.
  rewrite (fmap_comp (IsFct := isFct F) u' u b). cbn.
  rewrite (fmap_comp (IsFct := isFct (F a'')) v' v).
  repeat rewrite comp_assoc.
  rewrite <- (comp_assoc (fmap (F a'') v) (fmap F u' b) (fmap F u b)).
  rewrite <- (nat_naturality (fmap F u') v).
  repeat rewrite comp_assoc. reflexivity.
Qed.

Notation "F '^uncF'" := (UncurryF F)
  (at level 1)
  : cat_scope.

(** Uncurry a natural transformation between functor-valued functors. *)

(** 对函子值函子之间的自然变换去柯里化。 *)

Program Definition UncurryN {A B C : Cat}
    {F G : Fct A (FctCat B C)} (α : F ⇒ G)
  : F^uncF ⇒ G^uncF
  := MakeNat {|nt p := α (fst p) (snd p)|} {|nat_naturality := _|}.
Next Obligation.
  destruct X as [a b], Y as [a' b'], f as [u v]. cbn.
  pose proof (nat_naturality α u b) as Hu. cbn in Hu.
  change (α a' b' ∘ (fmap (F a') v ∘ fmap F u b)
    ≈ (fmap (G a') v ∘ fmap G u b) ∘ α a b).
  transitivity (fmap (G a') v ∘ (α a' b ∘ fmap F u b)).
  - rewrite <- (comp_assoc (fmap (G a') v) (α a' b) (fmap F u b)),
      <- (comp_assoc (α a' b') (fmap (F a') v) (fmap F u b)).
    apply comp_r. exact (nat_naturality (α a') v).
  - transitivity (fmap (G a') v ∘ (fmap G u b ∘ α a b)).
    + apply comp_l. exact Hu.
    + symmetry. apply comp_assoc.
Qed.

Notation "α '^uncN'" := (UncurryN α)
  (at level 1)
  : cat_scope.

(** Uncurrying preserves componentwise equality. *)

(** 去柯里化保持分量相等。 *)

Global Instance UncurryN_proper {A B C : Cat}
    {F G : Fct A (FctCat B C)}
  : Proper (NatEq ==> NatEq) (@UncurryN A B C F G).
Proof. intros α β H [a b]. exact (H a b). Qed.

(** A natural isomorphism uncurries to a natural isomorphism. *)

(** 自然同构经去柯里化后仍为自然同构。 *)

Global Instance UncurryF_proper {A B C : Cat}
  : Proper (NatIso ==> NatIso) (@UncurryF A B C).
Proof.
  intros F G [α Hα]. exists (α^uncN). intros [a b].
  exact (is_iso_nat_iso (α a) (Hα a) b).
Defined.

(** ** Opposites of Product Domains *)

(** ** 积定义域的反范畴 *)

(** The identity on pairs compares a product of opposites with the opposite
    product. It does not identify category records or their law witnesses. *)

(** 对象对上的恒等将反范畴的积比较到积的反范畴，不要求范畴记录或定律见证相等。 *)

Program Definition ProductOpF (C D : Cat)
  : Fct ((C^op) ×C (D^op)) ((C ×C D)^op)
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. split; reflexivity. Qed.
Next Obligation. split; reflexivity. Qed.

(** ** Mixed Variance

    Fix an index category [C] and a codomain [D] for both reversals. *)

(** ** 混合变元

    固定指标范畴 [C] 和值域 [D]，考察双函子的两种反转。 *)

Section MixedVariance.

Context {C D : Cat}.

(** *** Taking Opposites

    Reverse a mixed-variance bifunctor in both its domain and codomain.
    The indexing category becomes [C^op]; object pairs are not exchanged. *)

(** *** 取反

    同时反转混合变元双函子的定义域和值域。指标范畴变为 [C^op]，不交换对象对。 *)

Definition BifctOpF (F : Fct ((C^op) ×C C) D)
  : Fct (((C^op)^op) ×C (C^op)) (D^op)
  := F^opF ∘F ProductOpF (C^op) C.

(** Taking opposites reverses ordinary natural transformations of these
    bifunctors. This is whiskering of the existing opposite transformation. *)

(** 取反反转这些双函子间的普通自然变换，直接使用已有反自然变换的须化。 *)

Definition bifct_op_nt
    {F G : Fct ((C^op) ×C C) D} (α : F ⇒ G)
  : BifctOpF G ⇒ BifctOpF F
  := α^opN ∘Nr ProductOpF (C^op) C.

(** The opposite transformation respects componentwise equality. *)

(** 反自然变换保持分量相等。 *)

Global Instance bifct_op_nt_proper
    {F G : Fct ((C^op) ×C C) D}
  : Proper (NatEq ==> NatEq) (@bifct_op_nt F G).
Proof. intros α β H [X Y]. exact (H (X, Y)). Qed.

(** Identity transformations remain identities after reversing variance. *)

(** 反转变元后恒等自然变换仍为恒等。 *)

Lemma bifct_op_nt_id {F : Fct ((C^op) ×C C) D}
  : bifct_op_nt (IdN (F := F)) ≈N IdN.
Proof. intros [X Y]. reflexivity. Qed.

(** Reversing variance reverses vertical composition. *)

(** 反转变元反转垂直复合。 *)

Lemma bifct_op_nt_comp
    {F G K : Fct ((C^op) ×C C) D} (β : G ⇒ K) (α : F ⇒ G)
  : bifct_op_nt (β ∘Nv α)
    ≈N (bifct_op_nt α ∘Nv bifct_op_nt β).
Proof. intros [X Y]. reflexivity. Qed.

(** Taking opposites retains the component inverses of a natural isomorphism. *)

(** 取反保留自然同构的分量逆。 *)

Definition bifct_op_nt_NatIso
    {F G : Fct ((C^op) ×C C) D} (α : F ⇒ G) (Hα : α ⦂ F ≅N G)
  : bifct_op_nt α ⦂ BifctOpF G ≅N BifctOpF F.
Proof. intros [X Y]. exact (nat_op_iso α Hα (X, Y)). Defined.

(** *** Reversing the Index

    Exchange the two coordinates while viewing the index category as its
    opposite. The codomain stays unchanged: this differs from [BifctOpF],
    which reverses both domain and codomain without exchanging coordinates. *)

(** *** 反转指标

    将指标范畴视作反范畴并交换两个坐标，值域保持不变。这不同于同时反转定义域
    和值域而不交换坐标的 [BifctOpF]。 *)

(** Use the existing pairing and projection functors to exchange coordinates. *)

(** 使用已有配对及投影函子交换坐标。 *)

Let swap :=
  PairF (π2F ((C^op)^op) (C^op))
    (FromDoubleOpF ∘F π1F ((C^op)^op) (C^op)).

(** Precompose with the coordinate swap to keep the codomain [D]. *)

(** 与交换坐标的函子预复合，保持值域 [D] 不变。 *)

Definition BifctIndexOpF (F : Fct ((C^op) ×C C) D)
  : Fct (((C^op)^op) ×C (C^op)) D
  := F ∘F swap.

(** Reindex a comparison without reversing its direction or its components. *)

(** 重设比较的指标，不反转其方向或分量。 *)

Definition bifct_index_op_nt
    {F G : Fct ((C^op) ×C C) D} (α : F ⇒ G)
  : BifctIndexOpF F ⇒ BifctIndexOpF G
  := α ∘Nr swap.

(** Reindexing respects the original specified component equality. *)

(** 重设指标保持原来指定的分量相等。 *)

Global Instance bifct_index_op_nt_proper
    {F G : Fct ((C^op) ×C C) D}
  : Proper (NatEq ==> NatEq) (@bifct_index_op_nt F G).
Proof. intros α β H [X Y]. exact (H (Y, X)). Qed.

(** Identity comparisons keep their components. *)

(** 恒等比较保留其分量。 *)

Lemma bifct_index_op_nt_id {F : Fct ((C^op) ×C C) D}
  : bifct_index_op_nt (IdN (F := F)) ≈N IdN.
Proof. intros [X Y]. reflexivity. Qed.

(** Vertical composition keeps its order because the codomain is unchanged. *)

(** 值域保持不变，因此竖直复合保留次序。 *)

Lemma bifct_index_op_nt_comp
    {F G K : Fct ((C^op) ×C C) D} (β : G ⇒ K) (α : F ⇒ G)
  : bifct_index_op_nt (β ∘Nv α)
    ≈N (bifct_index_op_nt β ∘Nv bifct_index_op_nt α).
Proof. intros [X Y]. reflexivity. Qed.

(** The existing right-whiskering theorem retains each computed inverse. *)

(** 已有右须化定理保留每个计算得到的逆。 *)

Definition bifct_index_op_nt_NatIso
    {F G : Fct ((C^op) ×C C) D} (α : F ⇒ G) (Hα : α ⦂ F ≅N G)
  : bifct_index_op_nt α ⦂ BifctIndexOpF F ≅N BifctIndexOpF G
  := nat_whisker_r_iso α swap Hα.

End MixedVariance.
