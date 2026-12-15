From Cats Require Export
  Cat.Core
  Cat.Functor.Core.
From Cats Require Import
  Cat.Isomorphism.

(** * Separately Functorial Tensor Contexts

    A binoidal category has one tensor on objects and two actions on
    arrows, each functorial with the other object fixed. Their two
    execution orders need not agree. Units, associators and symmetry
    belong to stronger interfaces. *)

(** * 分别具有函子性的张量上下文

    双侧张量范畴在对象上具有一个张量，在态射上具有两种作用；固定另一对象时，
    每种作用分别具有函子性。两种执行次序不必相等。单位元、结合子及对称性
    属于更强的接口。 *)

(** Reserve tensor and action syntax for the field-local interpretations. *)

(** 为字段内的局部解释预留张量与作用语法。 *)

Declare Scope monoidal_scope.
Delimit Scope monoidal_scope with monoidal.
Reserved Infix "⊗"
  (at level 41, right associativity).
Reserved Infix "⊲"
  (at level 40, left associativity).
Reserved Notation "f '⊳' Z"
  (at level 40, left associativity).
Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** Choose one object tensor and its two separately functorial actions on
    the named category. Both law groups refer to these exact maps. *)

(** 在具名范畴上选择唯一对象张量及其分别具有函子性的两种作用；两组定律均
    引用恰好这些映射。 *)

Minks.Mixin HasBinoidal (C : Cat)
  :=
  { tensor : C → C → C
    where "X '⊗' Y" := (tensor X Y)
      : ob_scope

  (** Each action uses the same chosen tensor on objects. *)

  (** 每种作用使用同一选定对象张量。 *)

  ; tensor_l {X Y : C} (Z : C) (f : Hom X Y)
    : Hom (Z ⊗ X) (Z ⊗ Y)
    where "Z '⊲' f" := (tensor_l Z f)
      : monoidal_scope

  ; tensor_r {X Y : C} (Z : C) (f : Hom X Y)
    : Hom (X ⊗ Z) (Y ⊗ Z)
    where "f '⊳' Z" := (tensor_r Z f)
      : monoidal_scope

  (** Fixed left and right contexts use the reusable functor-law interface. *)

  (** 固定的左右上下文使用可复用的函子律接口。 *)

  ; isBinoidalL (Z : C)
    :: IsFct (tensor Z) (λ X Y, @tensor_l X Y Z)

  ; isBinoidalR (Z : C)
    :: IsFct (λ X, X ⊗ Z) (λ X Y, @tensor_r X Y Z)
  }.

Arguments tensor {_ _} _ _.
Arguments tensor_l {_ _ _ _} _ _.
Arguments tensor_r {_ _ _ _} _ _.

Infix "⊗" := tensor
  (at level 41, right associativity)
  : ob_scope.
Infix "⊲" := tensor_l
  (at level 40, left associativity)
  : monoidal_scope.
Notation "f '⊳' Z" := (tensor_r Z f)
  (at level 40, left associativity)
  : monoidal_scope.

(** A complete binoidal category stores its category once and selects one
    extension. Its inherited instance reads that same stored choice. *)

(** 完整双侧张量范畴只保存一次底层范畴，并选择一份扩展；继承实例读取同一
    保存的选择。 *)

Minks.Struct BinoidalCat
  extends Cat
  with  hasBinoidal as hasBinoidal : HasBinoidal.

(** ** Laws of the Chosen Actions

    Fix the named category and its chosen tensor actions. Expose the
    subject-specific laws from the two supplied functor-law groups. *)

(** ** 选定作用的定律

    固定具名范畴及其选定张量作用，从两份给定函子律组提供按数学主题命名的定律。 *)

Section TensorActions.
Context {C : Cat} `{BC : !HasBinoidal C}.

(** Each context action respects hom equality. *)

(** 每种上下文作用均保持 Hom 相等。 *)

Global Instance tensor_l_proper {X Y : C} (Z : C)
  : Proper (HomEq ==> HomEq) (@tensor_l C BC X Y Z).
Proof. exact fmap_proper. Qed.

(** The right-context action has the same respectfulness interface. *)

(** 右上下文作用具有同样的保相等接口。 *)

Global Instance tensor_r_proper {X Y : C} (Z : C)
  : Proper (HomEq ==> HomEq) (@tensor_r C BC X Y Z).
Proof. exact fmap_proper. Qed.

(** Left context preserves identities. *)

(** 左上下文保持恒等。 *)

Lemma tensor_l_id (Z X : C)
  : Z ⊲ id[X] ≈ id.
Proof. exact fmap_id. Qed.

(** Right context preserves identities. *)

(** 右上下文保持恒等。 *)

Lemma tensor_r_id (Z X : C)
  : id[X] ⊳ Z ≈ id.
Proof. exact (fmap_id (X := X)). Qed.

(** Left context preserves composition. *)

(** 左上下文保持复合。 *)

Lemma tensor_l_comp {X Y W : C} (Z : C)
    (g : Hom Y W) (f : Hom X Y)
  : Z ⊲ (g ∘ f) ≈ (Z ⊲ g) ∘ (Z ⊲ f).
Proof. exact (fmap_comp g f). Qed.

(** Right context preserves composition. *)

(** 右上下文保持复合。 *)

Lemma tensor_r_comp {X Y W : C} (Z : C)
    (g : Hom Y W) (f : Hom X Y)
  : (g ∘ f) ⊳ Z ≈ (g ⊳ Z) ∘ (f ⊳ Z).
Proof. exact (fmap_comp g f). Qed.

(** ** Fixed-Context Functors

    Fix a binoidal structure on the named category. Bundle left and right
    context actions as functors and derive their identity and composition laws. *)

(** ** 固定上下文函子

    固定具名范畴上的双侧张量结构，将左右上下文作用打包为函子，并导出恒等与复合定律。 *)

(** Tensor with a fixed object on the left. Its object map is derived
    from the same selected tensor, not stored as another choice. *)

(** 在左侧张量一个固定对象。对象映射从同一选定张量导出，不另作选择。 *)

Definition TensorAtLF (Z : C)
  : Fct C C
  := MakeFct (tensor Z)
    (λ X Y, @tensor_l C BC X Y Z) (isBinoidalL Z).

(** Tensor with a fixed object on the right. *)

(** 在右侧张量一个固定对象。 *)

Definition TensorAtRF (Z : C)
  : Fct C C
  := MakeFct (λ X, X ⊗ Z)
    (λ X Y, @tensor_r C BC X Y Z) (isBinoidalR Z).

(** Each context functor preserves transported identities. *)

(** 每个上下文函子保持运输后的恒等态射。 *)

Lemma tensor_l_eq_to_hom (Z : C) {X Y : C} (p : X = Y)
  : Z ⊲ eq_to_hom p ≈ eq_to_hom (f_equal (λ Q, Z ⊗ Q) p).
Proof. exact (fmap_eq_to_hom (TensorAtLF Z) p). Qed.

(** The same statement holds for a context on the right. *)

(** 对右侧上下文有同样的结论。 *)

Lemma tensor_r_eq_to_hom (Z : C) {X Y : C} (p : X = Y)
  : eq_to_hom p ⊳ Z ≈ eq_to_hom (f_equal (λ Q, Q ⊗ Z) p).
Proof. exact (fmap_eq_to_hom (TensorAtRF Z) p). Qed.

(** Run the left factor before the right factor on separate inputs. *)

(** 在分开的输入上先运行左因子，再运行右因子。 *)

Definition tensor_sequence {X Y Z W : C}
    (f : Hom X Y) (g : Hom Z W)
  : Hom (X ⊗ Z) (Y ⊗ W)
  := (Y ⊲ g) ∘ (f ⊳ Z).

(** Ordered sequencing respects both computation equalities. *)

(** 有序组合保持两个计算相等。 *)

Global Instance tensor_sequence_proper {X Y Z W : C}
  : Proper (HomEq ==> HomEq ==> HomEq) (@tensor_sequence X Y Z W).
Proof.
  intros f f' Hf g g' Hg. unfold tensor_sequence.
  rewrite Hf, Hg. reflexivity.
Qed.

(** ** Sequencing with Identities

    For fixed separate actions, tensoring with an identity recovers an
    action. Tensoring two identities gives an identity. *)

(** ** 与恒等态射的组合

    固定分别作用后，与恒等态射张量得到相应的作用。两个恒等态射的张量
    仍为恒等态射。 *)

(** Tensoring identities uses only the two separate functor laws. *)

(** 张量两个恒等态射只需两条分别函子律。 *)

Lemma tensor_sequence_id (X Y : C)
  : tensor_sequence id[X] id[Y] ≈ id[X ⊗ Y].
Proof.
  unfold tensor_sequence.
  rewrite tensor_l_id, tensor_r_id. apply comp_id_l.
Qed.

(** Tensoring with a left identity recovers the left context action. *)

(** 在左侧张量恒等态射恢复左上下文作用。 *)

Lemma tensor_sequence_left {X Y : C} (Z : C)
    (f : Hom X Y)
  : tensor_sequence id[Z] f ≈ Z ⊲ f.
Proof.
  unfold tensor_sequence. rewrite tensor_r_id.
  apply comp_id_r.
Qed.

(** Tensoring with a right identity recovers the right context action. *)

(** 在右侧张量恒等态射恢复右上下文作用。 *)

Lemma tensor_sequence_right {X Y : C} (Z : C)
    (f : Hom X Y)
  : tensor_sequence f id[Z] ≈ f ⊳ Z.
Proof.
  unfold tensor_sequence. rewrite tensor_l_id.
  apply comp_id_l.
Qed.

End TensorActions.

Notation "'(' Z '⊗-)'" := (TensorAtLF Z)
  (at level 0, format "( Z  ⊗-)")
  : monoidal_scope.
Notation "'(-⊗' Z ')'" := (TensorAtRF Z)
  (at level 0, format "(-⊗  Z )")
  : monoidal_scope.

(** ** Central Arrows

    A central arrow may exchange execution order with any other arrow
    on either side of the tensor. This is extra evidence for a specified
    arrow, not an interchange law for arbitrary computations. *)

(** ** 中心态射

    中心态射可在张量的任意一侧与另一任意态射交换执行次序。这是指定态射的
    额外证据，不是任意计算之间的交换律。 *)

Section CentralLaws.
Context {C : Cat} `{BC : !HasBinoidal C}.

Definition is_central
    {X Y : C} (f : Hom X Y)
  := ∀ Z W (g : Hom Z W),
    (f ⊳ W) ∘ (X ⊲ g) ≈ (Y ⊲ g) ∘ (f ⊳ Z) ∧
    (W ⊲ f) ∘ (g ⊳ X) ≈ (g ⊳ Y) ∘ (Z ⊲ f).

(** Centrality is invariant under specified hom equality. *)

(** 中心性在指定 Hom 相等下不变。 *)

Definition central_equiv {X Y : C} {f g : Hom X Y}
    (H : f ≈ g) (Hf : is_central f)
  : is_central g.
Proof.
  intros Z W h. destruct (Hf Z W h) as [H1 H2].
  split; rewrite <- H; assumption.
Qed.

(** The same transport gives respectfulness in both directions. *)

(** 同一运输给出双向保相等性。 *)

Global Instance is_central_proper {X Y : C}
  : Proper (HomEq ==> iffT) (@is_central X Y).
Proof.
  intros f g H. split; intros Hf.
  - exact (central_equiv H Hf).
  - symmetry in H. exact (central_equiv H Hf).
Qed.

(** Identities commute with every computation in either position. *)

(** 恒等态射在两个位置都与任意计算交换。 *)

Definition central_id (X : C)
  : is_central (id[X]).
Proof.
  intros Z W g. split;
    rewrite ?tensor_l_id, ?tensor_r_id,
      comp_id_l, comp_id_r; reflexivity.
Qed.

(** An identity transported along native object equality remains central.
    Equality elimination introduces no uniqueness assumption on paths. *)

(** 沿对象原生相等运输的恒等仍为中心态射；相等消去不引入路径唯一性假设。 *)

Definition eq_to_hom_central {X Y : C} (p : X = Y)
  : is_central (eq_to_hom p).
Proof. destruct p. apply central_id. Qed.

(** Composing central arrows retains both exchange witnesses. *)

(** 复合中心态射保留两种交换见证。 *)

Definition central_comp {X Y U : C}
    (g : Hom Y U) (f : Hom X Y)
    (Hg : is_central g) (Hf : is_central f)
  : is_central (g ∘ f).
Proof.
  intros Z W h. destruct (Hg Z W h) as [Hg1 Hg2].
  destruct (Hf Z W h) as [Hf1 Hf2]. split.
  - rewrite !tensor_r_comp, comp_assoc, Hf1,
      <- comp_assoc, Hg1, comp_assoc. reflexivity.
  - rewrite !tensor_l_comp, comp_assoc, Hf2,
      <- comp_assoc, Hg2, comp_assoc. reflexivity.
Qed.

(** The inverse of a central isomorphism is central. Each exchange square
    is inverted using functoriality of the corresponding context action. *)

(** 中心同构的逆仍为中心态射。借助相应上下文作用的函子性，分别反转两个
    交换方块。 *)

Definition central_inv {X Y : C} (i : X ≅ Y)
    (Hi : is_central i.1)
  : is_central i.2.1.
Proof.
  intros Z W g. destruct (Hi Z W g) as [H1 H2]. split.
  - exact (iso_square_inv
      (i.1 ⊳ Z; fct_is_iso (-⊗ Z) i.1 i.2)
      (i.1 ⊳ W; fct_is_iso (-⊗ W) i.1 i.2)
      (X ⊲ g) (Y ⊲ g) H1).
  - exact (iso_square_inv
      (Z ⊲ i.1; fct_is_iso (Z ⊗-) i.1 i.2)
      (W ⊲ i.1; fct_is_iso (W ⊗-) i.1 i.2)
      (g ⊳ X) (g ⊳ Y) H2).
Qed.

(** Centrality equates the two execution orders with the central arrow
    in the first tensor position. *)

(** 当中心态射位于张量第一位置时，中心性给出两种执行次序相等。 *)

Lemma central_sequence {X Y Z W : C}
    (f : Hom X Y) (g : Hom Z W) (Hf : is_central f)
  : tensor_sequence f g ≈ (f ⊳ W) ∘ (X ⊲ g).
Proof. symmetry. exact (fst (Hf Z W g)). Qed.

(** Centrality of the other factor also suffices to exchange the order. *)

(** 另一因子的中心性也足以交换执行次序。 *)

Lemma central_sequence_r {X Y Z W : C}
    (f : Hom X Y) (g : Hom Z W) (Hg : is_central g)
  : tensor_sequence f g ≈ (f ⊳ W) ∘ (X ⊲ g).
Proof. exact (snd (Hg X Y f)). Qed.

(** Changing the fixed context along an equality is natural in an arbitrary
    computation, by centrality of the transported identity. *)

(** 沿相等改变固定上下文时，对任意计算自然；这来自运输恒等的中心性。 *)

Lemma tensor_context_eq {Z W : C} (p : Z = W)
    {X Y : C} (f : Hom X Y)
  : eq_to_hom (f_equal (λ Q, Q ⊗ Y) p) ∘ (Z ⊲ f) ≈
      (W ⊲ f) ∘ eq_to_hom (f_equal (λ Q, Q ⊗ X) p).
Proof.
  pose proof (fst (eq_to_hom_central p X Y f)) as H.
  rewrite !tensor_r_eq_to_hom in H. exact H.
Qed.

(** Ordered tensoring preserves composition when the later left arrow
    exchanges with the earlier right arrow. Only that crossing matters. *)

(** 后执行的左态射可与先执行的右态射交换时，有序张量保持复合；不需其他
    中心性条件。 *)

Lemma central_sequence_comp
    {X X' X'' Y Y' Y'' : C}
    (f' : Hom X' X'') (f : Hom X X')
    (g' : Hom Y' Y'') (g : Hom Y Y')
    (Hf' : is_central f')
  : tensor_sequence (f' ∘ f) (g' ∘ g)
    ≈ tensor_sequence f' g' ∘ tensor_sequence f g.
Proof.
  unfold tensor_sequence.
  rewrite tensor_l_comp, tensor_r_comp, !comp_assoc.
  rewrite <- (comp_assoc (X'' ⊲ g) (f' ⊳ Y) (f ⊳ Y)),
    <- (fst (Hf' Y Y' g)), comp_assoc. reflexivity.
Qed.

End CentralLaws.
