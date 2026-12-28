From Cats.Logic.Modal Require Export Semantics.

#[local]
Open Scope modal_scope.

(** * Components of Modal Frames

    Each property constrains the same accessibility relation.
    In particular S4 combines T and K4, while S5 combines T
    and K5. The relative interfaces fix the underlying frame. *)

(** * 模态框架的组件

    每个性质都约束同一个可达关系。S4 组合 T 与 K4，
    S5 组合 T 与 K5。相对接口固定底层框架。 *)

Minks.Mixin IsReflFrame (W : SetC)
  extends HasAccess W
  :=
  { access_refl : Reflexive (@access W _)
  }.

Minks.Mixin IsTransFrame (W : SetC)
  extends HasAccess W
  :=
  { access_trans : Transitive (@access W _)
  }.

Minks.Mixin IsSerialFrame (W : SetC)
  extends HasAccess W
  :=
  { access_serial : ∀ x : W, ∃ y, access x y
  }.

Minks.Mixin IsSymFrame (W : SetC)
  extends HasAccess W
  :=
  { access_sym : Symmetric (@access W _)
  }.

Minks.Mixin IsEuclideanFrame (W : SetC)
  extends HasAccess W
  :=
  { access_euclidean : ∀ x y z : W,
      access x y → access x z → access y z
  }.

Minks.Struct TFrame
  extends KripkeFrame
  with  isReflFrame : IsReflFrame.

Minks.Struct K4Frame
  extends KripkeFrame
  with  isTransFrame : IsTransFrame.

Minks.Struct KDFrame
  extends KripkeFrame
  with  isSerialFrame : IsSerialFrame.

Minks.Struct KBFrame
  extends KripkeFrame
  with  isSymFrame : IsSymFrame.

Minks.Struct K5Frame
  extends KripkeFrame
  with  isEuclideanFrame : IsEuclideanFrame.

Minks.Struct S4Frame
  extends TFrame, K4Frame
  exports IsS4Frame [KripkeFrame].

Minks.Struct S5Frame
  extends TFrame, K5Frame
  exports IsS5Frame [KripkeFrame].

(** ** Frame Correspondence

    A singleton system asks for just its generating scheme.
    For T and 4 the successors of a world form a respectful
    test valuation. No decidability is needed. *)

(** ** 框架对应

    对单模式系统，只需检验其生成模式。对于 T 与 4，
    一个世界的后继集给出保相等的测试赋值，无须判定性。 *)

Section Correspondence.
Context (F : KripkeFrame).

Definition singleton_frame (A : ModalFormula nat)
  : IsModalFrame (Here A) F ↔ frame_valid F A.
Proof.
  split.
  - intros [h]. exact (h A here).
  - intro h. constructor. intros B i. destruct i. exact h.
Defined.

Definition SuccessorValuation (x : F)
  : HasValuation nat F
  := {|holds _ := @access F _ x
      ; holds_proper _ := access_proper x x (reflexivity x)
      |}.

Definition t_correspondence
  : IsReflFrame F ↔ IsModalFrame T F.
Proof.
  split.
  - intros [r]. apply (snd (singleton_frame TSchema)).
    exact (λ v, fst (box_reflexive F) r (@holds nat F v O)).
  - intros [h]. constructor. intro x.
    exact (h TSchema here (SuccessorValuation x) x (λ _ i, i)).
Defined.

Definition four_correspondence
  : IsTransFrame F ↔ IsModalFrame K4 F.
Proof.
  split.
  - intros [t]. apply (snd (singleton_frame FourSchema)).
    exact (λ v, fst (box_transitive F) t (@holds nat F v O)).
  - intros [h]. constructor. intros x y z i j.
    exact (h FourSchema here (SuccessorValuation x) x
      (λ _ a, a) y i z j).
Defined.

Definition s4_correspondence
  : IsS4Frame F ↔ IsModalFrame S4 F.
Proof.
  split.
  - intros [r t]. apply (snd (union_frame T K4 F)).
    exact (fst t_correspondence r, fst four_correspondence t).
  - intro h. destruct (fst (union_frame T K4 F) h) as [r t].
    constructor.
    + exact (snd t_correspondence r).
    + exact (snd four_correspondence t).
Defined.

End Correspondence.

(** ** Possibility and Accessibility

    The classical abbreviation for possibility gives a
    double negation. Seriality, symmetry and the Euclidean
    law imply their schemes constructively. The converses
    below make the required decisions explicit. *)

(** ** 可能与可达性

    可能的经典缩写给出双重否定。序列性、对称性和欧几里得性
    都能构造性地推出对应模式。下列逆向证明显式要求所需的判定。 *)

Section Possibility.
Context (F : KripkeFrame).

#[global]
Instance KD_IsModalFrame `{h : !IsSerialFrame F}
  : IsModalFrame KD F.
Proof.
  apply (snd (singleton_frame F DSchema)).
  intros v x p n. destruct (@access_serial F _ h x) as [y i].
  exact (n y i (p y i)).
Defined.

#[global]
Instance KB_IsModalFrame `{h : !IsSymFrame F}
  : IsModalFrame KB F.
Proof.
  apply (snd (singleton_frame F BSchema)).
  intros v x p y i n. exact (n x (@access_sym F _ h x y i) p).
Defined.

#[global]
Instance K5_IsModalFrame `{h : !IsEuclideanFrame F}
  : IsModalFrame K5 F.
Proof.
  apply (snd (singleton_frame F FiveSchema)).
  intros v x p y i n. apply p. intros z j.
  exact (n z (@access_euclidean F _ h x y z i j)).
Defined.

Definition d_correspondence
    (d : ∀ x : F, Decision (∃ y, access x y))
  : IsSerialFrame F ↔ IsModalFrame KD F.
Proof.
  split; [exact @KD_IsModalFrame|]. intros [h]. constructor.
  intro x. destruct (d x) as [e|n]; [exact e|].
  destruct (h DSchema here (SuccessorValuation F x) x
    (λ _ i, i) (λ y i _, n (y; i))).
Defined.

Definition NonSuccessorValuation (x : F)
  : HasValuation nat F.
Proof.
  refine {|holds (_ : nat) (y : F) := ¬ access x y
          ; holds_proper := _
          |}.
  intros _ y z e.
  pose proof (holds_proper (HasValuation := SuccessorValuation F x)
    O y z e) as t.
  split; intros n i; [exact (n (snd t i))|exact (n (fst t i))].
Defined.

Context `{!HasAccessDecision F}.

Definition b_correspondence
  : IsSymFrame F ↔ IsModalFrame KB F.
Proof.
  split; [exact @KB_IsModalFrame|]. intros [h]. constructor.
  intros x y i. destruct (access_decision y x) as [e|n].
  - exact e.
  - destruct (h BSchema here (NonSuccessorValuation y)
      x n y i (λ _ a b, b a)).
Defined.

Definition five_correspondence
  : IsEuclideanFrame F ↔ IsModalFrame K5 F.
Proof.
  split; [exact @K5_IsModalFrame|]. intros [h]. constructor.
  intros x y z i j. destruct (access_decision y z) as [e|n].
  - exact e.
  - destruct (h FiveSchema here (NonSuccessorValuation y)
      x (λ f, f z j n) y i (λ _ a b, b a)).
Defined.

Definition s5_correspondence
  : IsS5Frame F ↔ IsModalFrame S5 F.
Proof.
  split.
  - intros [r e]. apply (snd (union_frame T K5 F)).
    exact (fst (t_correspondence F) r, @K5_IsModalFrame e).
  - intro h. destruct (fst (union_frame T K5 F) h) as [r e].
    constructor.
    + exact (snd (t_correspondence F) r).
    + exact (snd five_correspondence e).
Defined.

End Possibility.

(** ** From Components to Validity

    Only the direction from frame laws to validity participates
    in instance search. A union uses the two proofs on the same
    fixed frame. The converse remains an explicit theorem. *)

(** ** 从组件到有效性

    实例搜索只从框架定律推导有效性。并集复用同一框架上的
    两份证明。反向推导保留为显式定理。 *)

Section Validity.
Context (F : KripkeFrame).

#[global]
Instance K_IsModalFrame
  : IsModalFrame K F.
Proof. constructor. intros A []. Defined.

#[global]
Instance T_IsModalFrame `{h : !IsReflFrame F}
  : IsModalFrame T F
  := fst (t_correspondence F) h.

#[global]
Instance K4_IsModalFrame `{h : !IsTransFrame F}
  : IsModalFrame K4 F
  := fst (four_correspondence F) h.

#[global]
Instance modal_union_IsModalFrame (s t : ModalSystem)
    `{a : !IsModalFrame s F} `{b : !IsModalFrame t F}
  : IsModalFrame (modal_union s t) F
  := snd (union_frame s t F) (a, b).

End Validity.

(** ** S4 and Preorders

    Reuse the accessibility relation as the order. Respect
    for world equality and reflexivity together show that
    equivalent worlds are comparable in both directions. *)

(** ** S4 与预序

    直接以可达关系为序。由它对世界相等的尊重和自反性，
    等价的世界在两个方向上均可比较。 *)

Definition S4Preorder (F : S4Frame)
  : Preorder.
Proof.
  refine (MakePreorder F {|leq := @access F _|} _).
  constructor; [|exact (@access_trans F _ _)].
  intros x y e. exact (fst (access_proper x x (reflexivity x) x y e)
    (access_refl x)).
Defined.

Definition S4ModelFrame {V : Type} (M : KripkeModel V)
    `{h : !IsModalFrame S4 M}
  : S4Frame
  := S4FrameOfIsS4Frame M (snd (s4_correspondence M) h).

Definition PreorderFrame_IsModalFrame (P : Preorder)
  : IsModalFrame S4 (PreorderFrame P).
Proof.
  apply (fst (s4_correspondence (PreorderFrame P))).
  constructor; constructor.
  - exact (λ x, reflexivity (x : P)).
  - exact (@leq_trans P _ _).
Defined.
