From Cats.Order Require Export Frame.
From Cats.Order Require Import Filter.
From Cats.Topology Require Export Category Specialization.

#[local]
Open Scope order_scope.

(** * The Frame of Open Sets

    Pack a predicate with its openness witness. The frame
    compares predicates by entailment and keeps the chosen
    membership universe as the size of its joins. *)

(** * 开集框架

    将谓词与开放性见证打包。框架按蕴含比较谓词，
    以指定的隶属宇宙作为并的指标宇宙。 *)

Minks.Mixin IsOpen@{u e m o} (X : TopSpace@{u e m o})
    (U : X → Type@{m})
  :=
  { openness : is_open X U
  }.

Minks.Struct OpenSet@{u e m o} (X : TopSpace@{u e m o})
  over  openMember : (X → Type@{m})
  with  isOpen : IsOpen [X, openMember].

#[global]
Instance open_member_proper {X : TopSpace} (U : OpenSet X)
  : Proper ([≈S] ==> iffT) (OpenSet_openMember X U)
  := open_respects openness.

Definition OpenFrame@{u e m o +} (X : TopSpace@{u e m o})
  : Frame@{_ _ _ m}
  := FrameOfPredicates (OpenSet_openMember X)
    (λ I F, MakeOpenSet X (λ x, ∃ i, F i x)
      {|openness := open_union (λ i, F i) (λ i, openness)|})
    (λ _ _ _, reflexivity _)
    (λ U V, MakeOpenSet X (λ x, U x ∧ V x)
      {|openness := open_inter openness openness|})
    (λ _ _ _, reflexivity _)
    (MakeOpenSet X (λ _, unit) {|openness := open_full|})
    (λ _, tt).

(** The opens containing a point form a filter, without
    requiring a least open neighborhood. *)

(** 包含一个点的开集构成滤子，无须该点有最小开邻域。 *)

Definition OpenPointFilter@{u e m o +}
    {X : TopSpace@{u e m o}} (x : X)
  : OrderFilter@{_ _ _ m} (OpenFrame X).
Proof.
  unshelve refine (FilterOfMeet
    (MakeUpperSet (OpenFrame X) (λ U, U x)
      {|upper_closed := _|}) _ _).
  - intros U W i p. exact (i x p).
  - exists (⊤ : OpenFrame X). exact tt.
  - intros U W a b. exact (a, b).
Defined.

(** ** Inverse Image

    A continuous map pulls opens back by precomposition.
    It preserves the full predicate, binary intersections
    and small unions by computation. *)

(** ** 逆像

    连续映射通过预复合拉回开集。
    保持全集、二元交与小指标族的并都可直接计算。 *)

Section InverseImage.
Context {X Y : TopSpace} (f : ContMap X Y).

#[program]
Definition open_preimage_resp
  : OpenFrame Y →r OpenFrame X
  := MakeFunS_resp
    {|resp_func U := MakeOpenSet X (λ x, U (f x))
        {|openness := open_preimage (f := f) openness|}
    ; resp_proper := _
    |}.
Next Obligation.
  intros U V [h k]. exact (λ x, h (f x), λ x, k (f x)).
Qed.

#[global]
Instance open_preimage_resp_IsFrameMap
  : IsFrameMap (OpenFrame Y) (OpenFrame X) open_preimage_resp.
Proof. constructor; intros; split; exact (λ _ h, h). Qed.

Definition OpenPreimage
  : FrameMap (OpenFrame Y) (OpenFrame X)
  := open_preimage_resp.

End InverseImage.

(** ** Alexandrov Opens

    The two frames use different records for their elements.
    Both directions retain the predicate and its membership
    witnesses. No size comparison between order witnesses
    and membership witnesses is needed. *)

(** ** Alexandrov 开集

    两个框架用不同的记录表示元素。两个方向都保留谓词及其
    隶属见证，无须比较序关系见证与隶属见证的宇宙大小。 *)

Section AlexandrovOpens.
Universes u e r m o a b.
Context (P : Preorder@{u e r}).
Let X := AlexSpace@{u e r m o} P.
Let U : Frame@{a b b m} := UpperSetFrame P.
Let O : Frame@{a b b m} := OpenFrame X.

Let as_open (V : UpperSet@{u e r m} P)
  : OpenSet X.
Proof.
  refine (MakeOpenSet X V _). constructor. exact upper_closed.
Defined.

Let as_upper (V : OpenSet X)
  : UpperSet@{u e r m} P.
Proof.
  refine (MakeUpperSet P V _). constructor. exact openness.
Defined.

#[program]
Definition UpperToOpen
  : FrameMap U O
  := MakeFrameMap
    (MakeFunS_resp {|resp_func := as_open; resp_proper := _|}) _.
Next Obligation. intros V W h. exact h. Qed.
Next Obligation.
  constructor; intros; split; exact (λ _ h, h).
Qed.

#[program]
Definition OpenToUpper
  : FrameMap O U
  := MakeFrameMap
    (MakeFunS_resp {|resp_func := as_upper; resp_proper := _|}) _.
Next Obligation. intros V W h. exact h. Qed.
Next Obligation.
  constructor; intros; split; exact (λ _ h, h).
Qed.

Definition alex_open_iso
  : O ≅[FrameCat] U.
Proof.
  exists OpenToUpper, UpperToOpen.
  split; intro V; split; exact (λ _ h, h).
Defined.

End AlexandrovOpens.
