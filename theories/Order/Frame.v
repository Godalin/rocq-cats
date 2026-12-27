From Cats.Order Require Export Complete.
From Cats.Order Require Import Predicate Semilattice.
From Cats Require Export Cat.Restricted.
From Cats.Set.Category Require Import Core.

#[local]
Open Scope order_scope.

(** * Frames

    A frame has finite meets and joins of small families.
    Meeting with a fixed element preserves these joins.
    The index universe need not contain the frame itself. *)

(** * 框架

    框架具有有限交与小指标族的并。与固定元素取交保持这些并。
    指标宇宙不必容纳框架自身。 *)

Minks.Mixin IsFrame@{u e r i} (S : SetC@{u e})
  extends HasMeet@{u e r} S, HasAJoin@{u e r i} S
  :=
  { meet_ajoin_distr (x : S) {I : Type@{i}} (f : I → S)
    : x ⊓ ajoin f ≈S ajoin (λ j, x ⊓ f j)
  }.

Minks.Struct Frame@{u e r i}
  extends MeetSemilattice@{u e r}, CompleteJoinSemilattice@{u e r i}
  with  hasTop : HasTop,
        isFrame : IsFrame.

(** Binary and empty joins already come from the family joins.
    The Boolean instance of distributivity supplies the finite
    lattice law. *)

(** 二元并与空并由族的并给出。
    以布尔类型作指标的分配律给出有限格的分配律。 *)

#[program]
Definition FrameToBoundedDistributiveLattice@{u e r i +}
    (P : Frame@{u e r i})
  : BoundedDistributiveLattice
  := BoundedDistributiveLatticeOfBoundedLattice
    (BoundedLatticeOfLatticeWithTop
      (LatticeWithTopOfLattice
        (LatticeOfMeetSemilattice P HasJoinOfAJoin) _)
      HasBottomOfAJoin) {|meet_join_distr := _|}.
Next Obligation.
  transitivity (ajoin (λ b : bool, x ⊓ (if b then y else z))).
  - exact (meet_ajoin_distr x (λ b : bool, if b then y else z)).
  - apply ajoin_proper. intros [|]; reflexivity.
Qed.

(** ** Frame Homomorphisms

    Preserve the greatest element, binary meets and small joins.
    The two frames share the index universe. *)

(** ** 框架同态

    同态保持最大元、二元交与小指标族的并。
    两个框架共用指标宇宙。 *)

Minks.Mixin IsFrameMap@{i +}
    (P : Frame@{_ _ _ i}) (Q : Frame@{_ _ _ i}) (f : P →r Q)
  :=
  { map_top : f ⊤ ≈S ⊤
  ; map_frame_meet (x y : P) : f (x ⊓ y) ≈S f x ⊓ f y
  ; map_ajoin {I : Type@{i}} (a : I → P)
    : f (ajoin a) ≈S ajoin (λ j, f (a j))
  }.

Arguments map_top {_ _ _ _}.
Arguments map_frame_meet {_ _ _ _} _ _.
Arguments map_ajoin {_ _ _ _ _} _.

Minks.Struct FrameMap@{i +}
    (P : Frame@{_ _ _ i}) (Q : Frame@{_ _ _ i})
  over  frameFunction : FunS_resp P Q
  with  isFrameMap : IsFrameMap [P, Q, frameFunction].

Arguments MakeFrameMap {_ _} & _ _.

(** A frame map is monotone because it preserves binary meets. *)

(** 框架同态保持二元交，因而单调。 *)

Lemma frame_map_monotone {P Q : Frame} (f : FrameMap P Q)
  : is_monotone P Q f.
Proof.
  intros x y h. apply (snd (leq_iff_meet Q _ _)).
  transitivity (f (y ⊓ x)).
  - symmetry. apply (map_frame_meet (f := f)).
  - apply (func_proper f). exact (fst (leq_iff_meet P x y) h).
Qed.

(** Preservation depends only on the pointwise values of the map. *)

(** 保持运算的性质只依赖映射的逐点取值。 *)

Lemma frame_map_ext {P Q : Frame} {f g : P →r Q}
    (E : f ≈S g) (h : IsFrameMap P Q f)
  : IsFrameMap P Q g.
Proof.
  constructor.
  - rewrite <- (E ⊤). exact (map_top (f := f)).
  - intros x y. rewrite <- (E (x ⊓ y)), <- (E x), <- (E y).
    exact (map_frame_meet (f := f) x y).
  - intros I a. rewrite <- (E (ajoin a)), (map_ajoin (f := f)).
    apply ajoin_proper. intro j. apply E.
Qed.

#[global]
Instance IsFrameMap_proper (P Q : Frame)
  : Proper (carrier_equiv (P →S Q) ==> iffT) (IsFrameMap P Q).
Proof.
  intros f g E. split; apply frame_map_ext.
  - exact E.
  - symmetry. exact E.
Qed.

#[global]
Instance id_resp_IsFrameMap (P : Frame)
  : IsFrameMap P P id_resp.
Proof. constructor; intros; reflexivity. Qed.

#[global]
Instance comp_resp_IsFrameMap {P Q R : Frame}
    (g : Q →r R) (f : P →r Q)
    `{!IsFrameMap Q R g} `{!IsFrameMap P Q f}
  : IsFrameMap P R (g ∘r f).
Proof.
  constructor.
  - transitivity (g ⊤).
    + apply (func_proper g). apply (map_top (f := f)).
    + apply (map_top (f := g)).
  - intros x y. transitivity (g (f x ⊓ f y)).
    + apply (func_proper g). apply (map_frame_meet (f := f)).
    + apply (map_frame_meet (f := g)).
  - intros I a. transitivity (g (ajoin (λ j, f (a j)))).
    + apply (func_proper g). apply (map_ajoin (f := f)).
    + apply (map_ajoin (f := g)).
Qed.

(** ** The Category of Frames

    Equality compares the underlying maps pointwise.
    Composition and identities are those of setoids. *)

(** ** 框架范畴

    态射相等逐点比较底层映射。复合与恒等映射沿用广集的构造。 *)

#[program]
Definition FrameRestriction@{u e r i +}
  : HomRestriction SetCat (Frame@{u e r i}) FrameToSetC
  :=
  {|arrow := FrameMap
  ; underlying := FrameMapToFunS_resp
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition FrameCat@{u e r i +}
  : Cat
  := RestrictedCat (FrameRestriction@{u e r i _ _ _ _}).

Definition FrameForgetF
  : Fct FrameCat SetCat
  := RestrictedInclusionF FrameRestriction.

#[global]
Instance frame_map_proper (P Q : Frame)
  : Proper (@HomEq FrameCat P Q ==> [≈S])
      (FrameMapToFunS_resp P Q)
  := fmap_proper (IsFct := isFct FrameForgetF).

(** ** Frames of Predicates

    Order a family of predicates by entailment. A representative
    carries its own evidence of belonging to the family. Equality
    ignores this evidence. Both opens and upper sets use this
    presentation. *)

(** ** 谓词构成的框架

    按蕴含排序一族谓词。代表元携带谓词属于该族的见证，
    相等忽略这些见证。开集与上闭集都使用这一表示。 *)

Section PredicateFamilies.
Universes m i.
Context {X A : Type} (member : A → X → Type@{m}).

Definition PredicateFamilyPoset
  : Poset.
Proof.
  refine (@PosetOfRelation A (λ U V, entails X (member U)
    (member V)) _).
  split.
  - exact (λ _ x u, u).
  - exact (λ _ _ _ f g x u, g x (f x u)).
Defined.

Context (union : ∀ I : Type@{i}, (I → A) → A)
  (in_union : ∀ I F x,
    member (union I F) x ↔ ∃ j, member (F j) x).

Definition PredicateFamilyPoset_HasAJoin
  : HasAJoin@{_ _ _ i} PredicateFamilyPoset.
Proof.
  refine (AJoinOfUniversal (S := PredicateFamilyPoset) union _).
  intros I F. split.
  - intros j x u. apply (snd (in_union I F x)). exists j. exact u.
  - intros V h x u. destruct (fst (in_union I F x) u) as [j v].
    exact (h j x v).
Defined.

Context (inter : A → A → A)
  (in_inter : ∀ U V x, member (inter U V) x ↔
    member U x ∧ member V x).

Definition PredicateFamilyPoset_HasMeet
  : HasMeet PredicateFamilyPoset.
Proof.
  refine {|meet := inter; meet_universal := _|}.
  intros U V. split.
  - split; intros x h.
    + exact (fst (fst (in_inter U V x) h)).
    + exact (snd (fst (in_inter U V x) h)).
  - intros W f g x w. exact (snd (in_inter U V x) (f x w, g x w)).
Defined.

(** Distributivity moves a membership witness across the
    dependent pair without changing the selected index. *)

(** 分配律将隶属见证移入或移出依赖对，保持选定指标不变。 *)

Definition FrameOfPredicates (full : A)
    (in_full : ∀ x, member full x)
  : Frame@{_ _ _ i}.
Proof.
  refine (FrameOfMeetSemilattice
    (MeetSemilatticeOfPoset PredicateFamilyPoset
      PredicateFamilyPoset_HasMeet)
    PredicateFamilyPoset_HasAJoin
    {|top := full; leq_top := _|}
    {|meet_ajoin_distr := _|}).
  { exact (λ _ x _, in_full x). }
  intros U I F. pose (G := λ j, inter U (F j)).
  split; intros x w.
  - destruct (fst (in_inter U (union I F) x) w) as [u v].
    destruct (fst (in_union I F x) v) as [j f].
    apply (snd (in_union I G x)). exists j.
    exact (snd (in_inter U (F j) x) (u, f)).
  - destruct (fst (in_union I G x) w) as [j v].
    destruct (fst (in_inter U (F j) x) v) as [u f].
    apply (snd (in_inter U (union I F) x)). split.
    + exact u.
    + apply (snd (in_union I F x)). exists j. exact f.
Defined.

End PredicateFamilies.
