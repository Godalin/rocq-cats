From Cats.Topology Require Export Locale.

#[local]
Open Scope order_scope.

(** * Points and Sobriety

    Truth values are small types ordered by entailment.
    Interpret them as predicates on a singleton. A point
    preserves the same small joins as its frame. *)

(** * 点与清醒性

    真值是按蕴含排序的小类型，可视为单点集上的谓词。
    点保持框架中指定大小的并。 *)

Definition TruthFrame@{m +}
  : Frame@{_ _ _ m}
  := FrameOfPredicates (λ (A : Type@{m}) (_ : unit), A)
    (λ I F, ∃ i, F i) (λ _ _ _, reflexivity _)
    (λ A B, A ∧ B) (λ _ _ _, reflexivity _)
    unit (λ _, tt).

Definition FramePoint@{m +} (L : Frame@{_ _ _ m})
  := FrameMap L (TruthFrame@{m _ _ _}).

#[program]
Definition evaluation (X : TopSpace) (x : X)
  : FramePoint (OpenFrame X)
  := MakeFrameMap
    (MakeFunS_resp {|resp_func U := U x; resp_proper := _|}) _.
Next Obligation.
  intros U V [h k]. exact (λ _, h x, λ _, k x).
Qed.
Next Obligation.
  constructor; intros; split; exact (λ _ p, p).
Qed.

Definition is_sober (X : TopSpace)
  := ∀ p : FramePoint (OpenFrame X), ∃ x : X,
    is_unique (λ y, ∀ U : OpenSet X, p U ↔ U y) x.

Lemma sober_t0 {X : TopSpace} (h : is_sober X) : is_t0 X.
Proof.
  intros x y e. destruct (h (evaluation X x)) as [z [_ k]].
  transitivity z.
  - apply k. intro U. reflexivity.
  - symmetry. apply k. intro U. exact (e U openness).
Qed.

(** ** A Constructive Sierpiński Space

    An open is monotone under entailment. At a truth value [P]
    its witness either already holds at false or supplies [P].
    This presentation classifies arbitrary small opens without
    assuming decidability. *)

(** ** 构造性的 Sierpiński 空间

    开集对蕴含单调。若它含真值 [P]，则可给出它含假的见证，
    或给出 [P] 的见证。这样能分类任意小开集，无须假定可判定性。 *)

Section Classifier.
Universes m.
Let T := TruthFrame@{m _ _ _}.

Definition SierpinskiTopology
  : HasTopology@{_ _ m _} T.
Proof.
  refine
    {|is_open V := (∀ P Q : T, (P → Q) → V P → V Q)
        ∧ (∀ P : T, V P → (V Empty_set + P)%type)
    ; open_ext := _
    ; open_transport := _
    ; open_full := _
    ; open_inter := _
    ; open_union := _
    |}.
  - intros V W E [a b]. split.
    + intros P Q f v. exact (fst (E Q) (a P Q f (snd (E P) v))).
    + intros P v. destruct (b P (snd (E P) v)) as [k|p].
      * left. exact (fst (E _) k).
      * right. exact p.
  - intros V [a _] P Q e. exact (a P Q (fst e tt)).
  - split; intros; [exact tt | left; exact tt].
  - intros U V [a b] [c d]. split.
    + intros P Q f [u v]. exact (a P Q f u, c P Q f v).
    + intros P [u v]. destruct (b P u) as [w|p]; [|right; exact p].
      destruct (d P v) as [z|p];
        [left; exact (w, z)|right; exact p].
  - intros I V h. split.
    + intros P Q f [i v]. exists i. exact (fst (h i) P Q f v).
    + intros P [i v]. destruct (snd (h i) P v) as [w|p].
      * left. exists i. exact w.
      * right. exact p.
Defined.

Definition Sierpinski
  : TopSpace
  := MakeTopSpace T SierpinskiTopology.

Definition generic_open
  : OpenSet Sierpinski.
Proof.
  refine (MakeOpenSet Sierpinski (λ P, P) _).
  constructor. split; [exact (λ _ _ f, f) | exact (λ _ p, inr p)].
Defined.

Lemma Sierpinski_t0 : is_t0 Sierpinski.
Proof.
  intros P Q h. destruct (h generic_open openness) as [a b].
  exact (λ _, a, λ _, b).
Qed.

Definition generator_family (U : OpenSet Sierpinski)
    (i : (U Empty_set + U unit)%type)
  : OpenFrame Sierpinski
  := match i with inl _ => ⊤ | inr _ => generic_open end.

Lemma sierpinski_union (U : OpenSet Sierpinski)
  : carrier_equiv (OpenFrame Sierpinski) U
      (ajoin (S := OpenFrame Sierpinski) (generator_family U)).
Proof.
  destruct (@openness Sierpinski U _) as [a b]. split.
  - intros P v. destruct (b P v) as [w|z].
    + exists (inl w). exact tt.
    + exists (inr (a _ _ (λ _, tt) v)). exact z.
  - intros P [[v|v] w].
    + exact (a _ _ (λ z : Empty_set, match z with end) v).
    + exact (a _ _ (λ _, w) v).
Qed.

(** Classify an open by its membership family. The inverse
    image of the generic open computes to that family. *)

(** 以隶属族分类开集。泛开集的逆像直接计算为这个族。 *)

#[program]
Definition classify_open {X : TopSpace@{_ _ m _}} (U : OpenSet X)
  : ContMap X Sierpinski
  := MakeContMap
    (MakeFunS_resp {|resp_func := U; resp_proper := _|}) _.
Next Obligation.
  intros x y e. destruct (open_member_proper U x y e) as [a b].
  exact (λ _, a, λ _, b).
Qed.
Next Obligation.
  constructor. intros V k.
  pose (W := MakeOpenSet Sierpinski V {|openness := k|}).
  refine (open_ext _ (open_union
    (λ i x, generator_family W i (U x)) _)).
  - intro x. destruct (sierpinski_union W) as [a b].
    exact (b (U x), a (U x)).
  - intros [v|v]; [apply open_full | exact openness].
Qed.

Lemma classify_open_unique {X : TopSpace@{_ _ m _}}
    (U : OpenSet X) (f : ContMap X Sierpinski)
    (h : ∀ x, generic_open (f x) ↔ U x)
  : ∀ x, f x ≈S classify_open U x.
Proof.
  intro x. destruct (h x) as [a b]. exact (λ _, a, λ _, b).
Qed.

(** Every open is a union of copies of the whole space and
    the generic open. A frame point is therefore determined
    by its value on that generator. *)

(** 每个开集都是若干份全空间与泛开集之并。因此框架的点
    由它在泛开集上的值确定。 *)

Definition Sierpinski_sober
  : is_sober Sierpinski.
Proof.
  intro p. exists (p generic_open). split.
  - intro U. destruct (@openness Sierpinski U _) as [a b].
    pose (F := generator_family U).
    pose proof (func_proper p _ _ (sierpinski_union U)) as d.
    pose proof (map_ajoin (f := p) F) as j.
    pose proof (map_top (f := p)) as t.
    split.
    + intro w. destruct (fst j tt (fst d tt w)) as [[v|v] z].
      * exact (a _ _ (λ z : Empty_set, match z with end) v).
      * exact (a _ _ (λ _, z) v).
    + intro w. apply (snd d tt). apply (snd j tt).
      destruct (b _ w) as [v|z].
      * exists (inl v). exact (snd t tt tt).
      * exists (inr (a _ _ (λ _, tt) w)). exact z.
  - intros P h. destruct (h generic_open) as [a b].
    exact (λ _, b, λ _, a).
Defined.

End Classifier.
