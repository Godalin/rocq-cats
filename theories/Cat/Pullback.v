From Cats Require Import
  Cat.Core
  Cat.Morphism
  Cat.Terminal
  Cat.Product.Core.



(** * Pullbacks *)

(** * 拉回 *)

(** A commuting square with a unique mediator for each commuting cone. *)

(** 对每个交换锥具有唯一中介的候选交换方形。 *)

Definition is_pullback {C : Cat} {X Y Z : C} (f : Hom X Z) (g : Hom Y Z)
  := λ P : C, λ p1 : Hom P X, λ p2 : Hom P Y,
    f ∘ p1 ≈ g ∘ p2 ∧
      ∀ Q, ∀ q1 : Hom Q X, ∀ q2 : Hom Q Y, f ∘ q1 ≈ g ∘ q2
      → ∃ h, is_unique (λ h, p1 ∘ h ≈ q1 ∧ p2 ∘ h ≈ q2) h.

(** Chosen pullbacks for cospans, with both projections and universality.
    The category is fixed data; this mixin stores the selected pullbacks. *)

(** 为余跨度选择拉回、两个投影与泛性质。
    范畴是固定数据；此混入保存选定的拉回。 *)

Minks.Mixin HasPullback (C : Cat)
  :=
  { Pb {X Y Z : C} : Hom X Z → Hom Y Z → C
  ; pb1 {X Y Z : C} (f : Hom X Z) (g : Hom Y Z) : Hom (Pb f g) X
  ; pb2 {X Y Z : C} (f : Hom X Z) (g : Hom Y Z) : Hom (Pb f g) Y
  ; pullback_universal {X Y Z : C} {f : Hom X Z} {g : Hom Y Z}
    : is_pullback f g (Pb f g) (pb1 f g) (pb2 f g)
  }.

(** Fix a cospan and its chosen pullback. The universal property gives a
    mediator and its two projection equations. *)

(** 固定余跨度及其选定拉回，由泛性质得到中介及其两个投影方程。 *)

Section ChosenPullback.
Context {C : Cat} `{HPb : !HasPullback C}.
Context {X Y Z : C} {f : Hom X Z} {g : Hom Y Z}.

(** The universal mediator into a selected pullback. *)

(** 指向选定拉回的泛中介。 *)

Definition pb {P : C}
    (p1 : Hom P X) (p2 : Hom P Y) (HP : f ∘ p1 ≈ g ∘ p2)
  : Hom P (Pb f g)
  := (snd (pullback_universal (f := f) (g := g)) P p1 p2 HP).1.

(** The selected pullback square commutes. *)

(** 选定拉回方形交换。 *)

Theorem pullback_comm
  : f ∘ pb1 f g ≈ g ∘ pb2 f g.
Proof. exact (fst (pullback_universal (f := f) (g := g))). Qed.

(** The pullback mediator is unique with its prescribed projections. *)

(** 拉回中介在给定两个投影下唯一。 *)

Theorem pullback_mediator_unique
    {P : C} {p1 : Hom P X} {p2 : Hom P Y} (HP : f ∘ p1 ≈ g ∘ p2)
  : is_unique (λ h, pb1 f g ∘ h ≈ p1 ∧ pb2 f g ∘ h ≈ p2)
      (pb p1 p2 HP).
Proof. exact (snd (pullback_universal (f := f) (g := g)) P p1 p2 HP).2. Qed.

End ChosenPullback.

Notation "X '×[' f ',' g ']' Y" := (@Pb _ _ X Y _ f g)
  (at level 52, no associativity,
    format "X '×[' f ',' g ] Y")
  : ob_scope.

Notation "'Pb[' f ',' g ']'" := (@Pb _ _ _ _ _ f g)
  (at level 0, format "Pb[ f , g ]")
  : ob_scope.

Notation "X '×[' f '→' Z '←' g ']' Y" := (@Pb _ _ X Y Z f g)
  (at level 52, no associativity,
    format "X  '×[' f  '→'  Z  '←'  g ]  Y")
  : ob_scope.

Notation "#pb1" := (pb1 _ _)
  (at level 0)
  : hom_scope.
Notation "#pb2" := (pb2 _ _)
  (at level 0)
  : hom_scope.

Notation "'pb1[' f ',' g ']'" := (pb1 f g)
  (at level 0, format "pb1[ f , g ]")
  : hom_scope.
Notation "'pb2[' f ',' g ']'" := (pb2 f g)
  (at level 0, format "pb2[ f , g ]")
  : hom_scope.

Hint Resolve pullback_comm : cat.

(** Transport a candidate pullback square along the specified equality of
    its four arrows. The mediator is retained; equality witnesses need not
    be identified. No globally chosen pullbacks are required. *)

(** 沿四条边的指定相等传递候选拉回方形，保留原中介；不要求相等见证本身
    相等，也不要求全局选定拉回。 *)

Definition pullback_congr {C : Cat} {X Y Z P : C}
    {f f' : Hom X Z} {g g' : Hom Y Z}
    {p1 p1' : Hom P X} {p2 p2' : Hom P Y}
    (Hf : f ≈ f') (Hg : g ≈ g')
    (H1 : p1 ≈ p1') (H2 : p2 ≈ p2')
    (HP : is_pullback f g P p1 p2)
  : is_pullback f' g' P p1' p2'.
Proof.
  destruct HP as [Hcomm Hu]. split.
  - rewrite <- Hf, <- Hg, <- H1, <- H2. exact Hcomm.
  - intros Q q1 q2 Hq.
    assert (Hq' : f ∘ q1 ≈ g ∘ q2).
    { rewrite Hf, Hg. exact Hq. }
    destruct (Hu Q q1 q2 Hq') as [h [[Hh1 Hh2] Hunique]].
    exists h. refine {|this := _
                     ; that := _
                     |}.
    + split; [rewrite <- H1 | rewrite <- H2]; assumption.
    + intros k [Hk1 Hk2]. apply Hunique.
      split; [rewrite H1 | rewrite H2]; assumption.
Defined.

(** Exchange the legs of a candidate square, retaining its vertex and the
    original mediator for the exchanged input cone. Projection witnesses are
    exchanged, not regenerated. This definition is transparent because clients
    may compute the mediator from its Type-valued commutativity witness. *)

(** 交换候选方形的两条边，保留顶点及交换输入锥后的原中介。投影见证只交换，
    不重新生成。此定义透明，因为客户端可通过 Type 值交换律见证计算中介。 *)

Definition pullback_swap {C : Cat} {X Y Z P : C}
    {f : Hom X Z} {g : Hom Y Z} {p1 : Hom P X} {p2 : Hom P Y}
    (HP : is_pullback f g P p1 p2)
  : is_pullback g f P p2 p1.
Proof.
  split; [exact (symmetry (fst HP)) |].
  intros Q q2 q1 H.
  pose (u := snd HP Q q1 q2 (symmetry H)).
  exists u.1. refine {|this := (snd (this u.2), fst (this u.2))
                    ; that := _|}.
  intros k [Hk2 Hk1]. exact (that u.2 k (Hk1, Hk2)).
Defined.

(** Two arrows into a pullback agree when both projections agree. *)

(** 指向拉回的两条态射在两个投影下都相等时，它们相等。 *)

Theorem pullback_hom_ext {C : Cat} {X Y Z P Q : C}
    {f : Hom X Z} {g : Hom Y Z} {p1 : Hom P X} {p2 : Hom P Y}
    (HP : is_pullback f g P p1 p2) (u v : Hom Q P)
    (H1 : p1 ∘ u ≈ p1 ∘ v) (H2 : p2 ∘ u ≈ p2 ∘ v)
  : u ≈ v.
Proof.
  assert (Hv : f ∘ (p1 ∘ v) ≈ g ∘ (p2 ∘ v)).
  { rewrite <- !comp_assoc, (fst HP). reflexivity. }
  destruct (snd HP Q (p1 ∘ v) (p2 ∘ v) Hv) as [w [_ Hw]].
  transitivity w.
  - apply Hw. split; assumption.
  - symmetry. apply Hw. split; reflexivity.
Qed.



(** ** Uniqueness of Pullback Objects

    Work in an arbitrary category [C]. Two pullback squares for the same
    cospan determine isomorphic vertices using only their universal
    properties. *)

(** ** 拉回对象的唯一性

    在任意范畴 [C] 中，仅用泛性质证明同一余跨度的两个拉回方形具有同构顶点。 *)

Section Pullback.
Context {C : Cat}.

(** Two pullbacks of the same cospan are isomorphic. *)

(** 同一余跨度的两个拉回同构。 *)

Theorem pullback_unique {X Y Z : C}
    {f : Hom X Z} {g : Hom Y Z}
    {P : C} {p1 : Hom P X} {p2 : Hom P Y}
    {Q : C} {q1 : Hom Q X} {q2 : Hom Q Y}
  : is_pullback f g P p1 p2 → is_pullback f g Q q1 q2
  → P ≅ Q.
Proof.
  intros [HP HP'] [HQ HQ'].
  destruct (HP' Q q1 q2 HQ) as [h1 [[Hh11 Hh12] Hh1_unique]].
  destruct (HQ' P p1 p2 HP) as [h2 [[Hh21 Hh22] Hh2_unique]].
  exists h2, h1; split; simpl.
  - destruct (HP' P p1 p2 HP) as [hPu [_ HPu]].
    assert (HPuEq1 : id ≈ hPu).
    { apply HPu; split; rewrite comp_id_r; reflexivity. }
    assert (HPuEq2 : h1 ∘ h2 ≈ hPu).
    { apply HPu; split; rewrite <-comp_assoc.
      - rewrite Hh11, Hh21. cato.
      - rewrite Hh12, Hh22. cato. }
    rewrite HPuEq1. cato.
  - destruct (HQ' Q q1 q2 HQ) as [hQu [_ HQu]].
    assert (HQuEq1 : id ≈ hQu).
    { apply HQu; split; rewrite comp_id_r; reflexivity. }
    assert (HQuEq2 : h2 ∘ h1 ≈ hQu).
    { apply HQu; split; rewrite <-comp_assoc.
      - rewrite Hh21, Hh11. cato.
      - rewrite Hh22, Hh12. cato. }
    rewrite HQuEq1. cato.
Defined.

End Pullback.

(** Transfer the universal property along an isomorphism of the pullback
    vertex. *)

(** 沿拉回顶点的同构传递泛性质。 *)

Definition pullback_iso {C : Cat} {X Y Z : C}
    {f : Hom X Z} {g : Hom Y Z}
    {P Q : C} {p1 : Hom P X} {p2 : Hom P Y}
    {q1 : Hom Q X} {q2 : Hom Q Y} (i : Hom Q P)
    (Hi : is_iso i)
    (H1 : p1 ∘ i ≈ q1) (H2 : p2 ∘ i ≈ q2)
    (HP : is_pullback f g P p1 p2)
  : is_pullback f g Q q1 q2.
Proof.
  destruct Hi as [ii [Hii Hi]]. destruct HP as [Hcomm Hu]. split.
  - rewrite <- H1, <- H2, <- !comp_assoc, Hcomm. reflexivity.
  - intros R r1 r2 Hr. destruct (Hu R r1 r2 Hr) as [h [[Hh1 Hh2] Hh_unique]].
    exists (ii ∘ h). split.
    + split.
      * rewrite <- H1, comp_assoc, <- (comp_assoc i), Hi, comp_id_l. exact Hh1.
      * rewrite <- H2, comp_assoc, <- (comp_assoc i), Hi, comp_id_l. exact Hh2.
    + intros k [Hk1 Hk2]. transitivity (ii ∘ (i ∘ k)).
      * symmetry. rewrite <- comp_assoc, Hii, comp_id_l. reflexivity.
      * apply comp_l. apply Hh_unique. split;
          rewrite <- comp_assoc; [rewrite H1 | rewrite H2]; assumption.
Defined.

(** Change one base object along an isomorphism, keeping the pullback vertex.
    The first projection is composed with the specified isomorphism. Cone
    transport uses transparent laws so mediators may inspect Type witnesses. *)

(** 沿同构改变一个基底对象并保留拉回顶点，第一个投影与给定同构复合。
    锥的运输使用透明定律，使中介可读取 Type 值见证。 *)

Definition pullback_base_iso {C : Cat} {X X' Y Z P : C}
    {f : Hom X Z} {g : Hom Y Z} {h : Hom X' Z}
    {p1 : Hom P X'} {p2 : Hom P Y}
    (i : Hom X' X) (Hi : is_iso i) (H : h ≈ f ∘ i)
    (HP : is_pullback h g P p1 p2)
  : is_pullback f g P (i ∘ p1) p2.
Proof.
  destruct Hi as [ii [Hii Hi]]. destruct HP as [Hcomm Hu]. split.
  - rewrite <- comp_assoc, <- H. exact Hcomm.
  - intros Q q1 q2 Hq.
    assert (Hcone : h ∘ (ii ∘ q1) ≈ g ∘ q2).
    { transitivity ((f ∘ i) ∘ (ii ∘ q1)).
      - apply comp_proper; [exact H | reflexivity].
      - transitivity (f ∘ (i ∘ (ii ∘ q1))); [apply comp_assoc |].
        transitivity (f ∘ ((i ∘ ii) ∘ q1)).
        + apply comp_proper; [reflexivity | symmetry; apply comp_assoc].
        + transitivity (f ∘ (id ∘ q1)).
          * apply comp_proper; [reflexivity |].
            apply comp_proper; [exact Hi | reflexivity].
          * transitivity (f ∘ q1).
            -- apply comp_proper; [reflexivity | apply comp_id_l].
            -- exact Hq. }
    destruct (Hu Q (ii ∘ q1) q2 Hcone) as [k [[Hk1 Hk2] Hku]].
    exists k. refine {|this := _
                     ; that := _
                     |}.
    + split.
      * rewrite comp_assoc, Hk1, <- comp_assoc, Hi, comp_id_l. reflexivity.
      * exact Hk2.
    + intros l [Hl1 Hl2]. apply Hku. split.
      * transitivity (ii ∘ ((i ∘ p1) ∘ l)).
        -- rewrite <- !comp_assoc, Hii, comp_id_l. reflexivity.
        -- rewrite Hl1. reflexivity.
      * exact Hl2.
Defined.

(** Postcompose both cospan legs with a monomorphism. Cancellation recovers
    the original cone equation, so the vertex and mediator are retained.
    Invertibility of the outgoing boundary is not required. *)

(** 将余跨度两边后合成同一单态射。消去性恢复原锥方程，故保留顶点及中介；
    不要求出边界可逆。 *)

Definition pullback_postcompose_mono {C : Cat}
    {X Y Z Z' P : C} {f : Hom X Z} {g : Hom Y Z}
    {p1 : Hom P X} {p2 : Hom P Y}
    (i : Hom Z Z') (Hi : is_mono i)
    (HP : is_pullback f g P p1 p2)
  : is_pullback (i ∘ f) (i ∘ g) P p1 p2.
Proof.
  split.
  - rewrite !comp_assoc, (fst HP). reflexivity.
  - intros Q q1 q2 Hq. apply (snd HP Q q1 q2).
    apply Hi. transitivity ((i ∘ f) ∘ q1).
    + symmetry. apply comp_assoc.
    + transitivity ((i ∘ g) ∘ q2); [exact Hq | apply comp_assoc].
Defined.

(** Change the base row of a pullback across a commuting boundary square.
    Its source boundary is invertible; its target boundary need only be
    monic. The pullback vertex and its second projection stay fixed. *)

(** 沿交换边界方形改变拉回的基底一行。源边界可逆，目标边界仅需为单态射；
    拉回顶点及第二投影保持不变。 *)

Definition pullback_base_boundary {C : Cat}
    {X X' Y Z Z' P : C}
    {f : Hom X Z} {f' : Hom X' Z'} {g : Hom Y Z}
    {p1 : Hom P X} {p2 : Hom P Y}
    (i : Hom X X') (Hi : is_iso i)
    (j : Hom Z Z') (Hj : is_mono j)
    (H : j ∘ f ≈ f' ∘ i)
    (HP : is_pullback f g P p1 p2)
  : is_pullback f' (j ∘ g) P (i ∘ p1) p2
  := pullback_base_iso i Hi H
    (pullback_postcompose_mono j Hj HP).



(** ** Laws of a Chosen Pullback Mediator

    Assume chosen pullbacks in [C] and fix a commuting cone over [f], [g].
    Derive the two projection equations, uniqueness and respectfulness of its
    mediator. *)

(** ** 选定拉回中介的定律

    假定 [C] 具有选定拉回，并固定 [f]、[g] 上的交换锥，导出中介的两个投影方程、唯一性及保相等性。 *)

Section Pullback.
Context {C : Cat} `{H : !HasPullback C}.
Context {X Y Z : C} {f : Hom X Z} {g : Hom Y Z}.

Context {P : C} {p1 : Hom P X} {p2 : Hom P Y}.
Context (HP : f ∘ p1 ≈ g ∘ p2).

(** The first projection of the pullback mediator is the prescribed arrow. *)

(** 拉回中介的第一投影是给定箭头。 *)

Theorem pb_β1
  : pb1 f g ∘ pb p1 p2 HP ≈ p1.
Proof. apply pullback_mediator_unique. Qed.

(** The second projection of the pullback mediator is the prescribed arrow. *)

(** 拉回中介的第二投影是给定箭头。 *)

Theorem pb_β2
  : pb2 f g ∘ pb p1 p2 HP ≈ p2.
Proof. apply pullback_mediator_unique. Qed.

(** A map into a pullback is recovered from its two projections. *)

(** 指向拉回的映射由两个投影恢复。 *)

Theorem pb_η h
  : pb1 f g ∘ h ≈ p1 ∧ pb2 f g ∘ h ≈ p2 → h ≈ pb p1 p2 HP.
Proof. apply pullback_mediator_unique. Qed.

(** Respectfulness follows from uniqueness, including independence of the
    commutativity witness. No equality between witnesses is required. *)

(** 相容性由唯一性导出，包含对交换性见证的独立性；不要求见证本身相等。 *)

Theorem pb_proper {q1 : Hom P X} {q2 : Hom P Y}
    (HQ : f ∘ q1 ≈ g ∘ q2)
  : p1 ≈ q1 → p2 ≈ q2 → pb p1 p2 HP ≈ pb q1 q2 HQ.
Proof.
  intros H1 H2. apply (pullback_mediator_unique HQ). split.
  - rewrite pb_β1. exact H1.
  - rewrite pb_β2. exact H2.
Qed.

(** Changing equality witnesses leaves the resulting action equal. *)

(** 改变相等见证后，所得作用仍然相等。 *)

Corollary pb_witness_independent (HQ : f ∘ p1 ≈ g ∘ p2)
  : pb p1 p2 HP ≈ pb p1 p2 HQ.
Proof. apply pb_proper; reflexivity. Qed.

End Pullback.

Hint Resolve pullback_universal : cat.
Hint Resolve pb_β1 : cat.
Hint Resolve pb_β2 : cat.

Hint Rewrite @pb_β1 : cat.
Hint Rewrite @pb_β2 : cat.



(** ** Pullback Properties *)

(** ** 拉回的性质 *)

Section Pullback.
Context {C : Cat}.
Context {X Y Z W : C} {f : Hom X Z} {g : Hom Y Z} {h : Hom W X}.

(** Pullback alone [id]. *)

(** 沿恒等态射 [id] 拉回。 *)

Theorem pullback_id
  : is_pullback id g _ g id.
Proof. split. carw. intros Q q1 q2 H1. exists q2. split.
  split. rewrite <- H1. carw. carw.
  intros y. intros [H2 H3]. rewrite <- H3. carw.
Defined.

(** Pasting two pullback squares along their common edge. *)

(** 沿公共边粘合两个拉回方形。 *)

Theorem pullback_comp {P Q : C}
    {p1 : Hom P X} {p2 : Hom P Y} {q1 : Hom Q W} {q2 : Hom Q P}
  : is_pullback f g P p1 p2
  → is_pullback h p1 Q q1 q2
  → is_pullback (f ∘ h) g Q q1 (p2 ∘ q2).
Proof.
  intros [HP HPu] [HQ HQu]. split.
  - rewrite comp_assoc, HQ.
    rewrite <- comp_assoc, HP, comp_assoc. reflexivity.
  - intros R r1 r2 Hr.
    assert (Hr' : f ∘ (h ∘ r1) ≈ g ∘ r2).
    { rewrite <- comp_assoc. exact Hr. }
    destruct (HPu R (h ∘ r1) r2 Hr') as [u [[Hu1 Hu2] Hu_unique]].
    assert (Hcone : h ∘ r1 ≈ p1 ∘ u) by (symmetry; exact Hu1).
    destruct (HQu R r1 u Hcone) as [v [[Hv1 Hv2] Hv_unique]].
    exists v. split.
    + split. exact Hv1.
      rewrite comp_assoc, Hv2. exact Hu2.
    + intros i [Hi1 Hi2].
      apply Hv_unique. split. exact Hi1.
      apply Hu_unique. split.
      * rewrite <- comp_assoc, <- HQ.
        rewrite comp_assoc, Hi1. reflexivity.
      * rewrite <- comp_assoc. exact Hi2.
Defined.

Context `{H : !HasPullback C}.

(** Compare an iterated chosen pullback with the pullback of the composite. *)

(** 将迭代选定拉回与复合映射的拉回比较。 *)

Theorem pullback_comp_iso
  : W ×[h, pb1 f g] (X ×[f,g] Y) ≅ W ×[f ∘ h, g] Y.
Proof. eapply pullback_unique.
  - eapply pullback_comp; apply pullback_universal.
  - apply pullback_universal.
Qed.

End Pullback.



(** ** Products from Pullbacks over a Terminal Object

    Fix objects [X], [Y] in a category with a chosen terminal object and
    pullbacks. Pull back their terminal arrows to obtain the binary product
    property. *)

(** ** 由终对象上的拉回获得积

    在具有选定终对象及拉回的范畴中固定 [X]、[Y]，拉回两者的终箭头，获得二元积泛性质。 *)

Section Product.
Context {C : Cat}.
Context `{HT : !HasTerminal C} `{HPb : !HasPullback C}.
Context {X Y : C}.

(** If a category has a terminal object and all pullbacks, it has all product
    objects. *)

(** 具有终对象和所有拉回的范畴具有所有二元积。 *)

Theorem pullback_product
  : is_product X Y (X ×[!,!] Y) (pb1 ! !) (pb2 ! !).
Proof. intros Z p q.
  assert (Hpq : ! ∘ p ≈ ! ∘ q).
  { repeat rewrite term_comp_l. reflexivity. }
  exists (pb p q Hpq). split.
  - split; [apply pb_β1 | apply pb_β2].
  - intros h Hh. apply pb_η. exact Hh.
Defined.

Context `{HP : !HasProduct C}.

(** Then it is isomorphic to the product object. *)

(** 该对象因而同构于选定积。 *)

Theorem pullback_product_iso
  : (X ×[!,!] Y) ≅ X × Y.
Proof. eapply product_unique.
  apply pullback_product. cato.
Qed.

End Product.
