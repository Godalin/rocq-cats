From Stdlib Require Import
  Arith.PeanoNat.
From Cats Require Export
  DomainTheory.Join
  Order.Category
  Cat.Restricted.
From Cats.Set.Category Require Import
  Core.

#[local]
Open Scope order_scope.

(** * Countable Increasing Chains

    A chain starts at stage zero. Its step witnesses suffice to
    compare any two stages with the stage at their sum. *)

(** * 可数递增链

    链从第零项开始。逐步递增的见证足以把任意两项与下标之和
    对应的项作比较。 *)

Definition is_omega_chain {P : SetC} `{!HasOrder P}
    (a : nat → P)
  := ∀ n, a n ≤ a (S n).

Lemma chain_le {P : Preorder} (a : nat → P)
    (h : is_omega_chain a) (j n : nat)
  : a n ≤ a (j + n)%nat.
Proof.
  induction j; [reflexivity|].
  exact (transitivity IHj (h _)).
Qed.

(** In contrast to a directed join, the index type is fixed.
    The structure makes no choice of a least element. *)

(** 与有向上确界不同，链的指标类型固定。这里不要求选定最小元。 *)

Minks.Mixin HasOmegaJoin (P : SetC)
  extends HasOrder P
  :=
  { omega_join (a : nat → P) : is_omega_chain a → P
  ; omega_join_universal (a : nat → P) (h : is_omega_chain a)
    : is_ajoin a (omega_join a h)
  }.

Arguments omega_join {_ _ _} _ _.
Arguments omega_join_universal {_ _ _} _ _.

Minks.Struct OmegaCPO@{u e r}
  extends Poset@{u e r}
  with  hasOmegaJoin : HasOmegaJoin.

Minks.Struct OmegaCPPO@{u e r}
  extends OmegaCPO@{u e r}
  with  hasBottom : HasBottom.

(** ** The Least Upper Bound

    The chosen join respects pointwise equality, even when
    the witnesses of increase differ. *)

(** ** 最小上界

    选定的上确界保持逐点相等，无须比较递增见证。 *)

Section ChainBounds.
Context {D : OmegaCPO} (a : nat → D) (h : is_omega_chain a).

Definition leq_omega_join (n : nat)
  : a n ≤ omega_join a h
  := fst (omega_join_universal a h) n.

Definition omega_join_leq (z : D)
  : (∀ n, a n ≤ z) → omega_join a h ≤ z
  := snd (omega_join_universal a h) z.

End ChainBounds.

Lemma omega_join_ext {D : OmegaCPO} (a b : nat → D)
    (h : is_omega_chain a) (k : is_omega_chain b)
    (e : ∀ n, a n ≈S b n)
  : omega_join a h ≈S omega_join b k.
Proof.
  apply leq_antisym; apply omega_join_leq; intro n.
  - rewrite (e n). apply leq_omega_join.
  - rewrite <- (e n). apply leq_omega_join.
Qed.

(** ** Continuous Maps

    Preservation says that the image of a join is a join of
    the images. This formulation also works when the image
    has a different chosen representative. *)

(** ** 连续映射

    保持上确界指上确界的像是像族的上确界。即使像族选定了
    不同的上确界代表元，这种表述也适用。 *)

Minks.Mixin IsOmegaContinuous (D E : OmegaCPO) (f : D → E)
  :=
  { omega_mono : is_monotone D E f
  ; omega_continuous (a : nat → D) (h : is_omega_chain a)
    : is_ajoin (λ n, f (a n)) (f (omega_join a h))
  }.

Arguments omega_mono {_ _ _ _} _ _ _.
Arguments omega_continuous {_ _ _ _} _ _.

Minks.Struct OmegaMap (D E : OmegaCPO)
  over  omegaFunction : (D → E)
  with  isOmegaContinuous :
          IsOmegaContinuous [D, E, omegaFunction].

Arguments MakeOmegaMap {_ _} & _ _.

#[global]
Instance omega_proper {D E : OmegaCPO} (f : OmegaMap D E)
  : Proper ([≈S] ==> [≈S]) f
  := monotone_proper (f := f) omega_mono.

Definition OmegaId (D : OmegaCPO)
  : OmegaMap D D
  := MakeOmegaMap (λ x, x)
    {|omega_mono _ _ p := p
    ; omega_continuous a h := omega_join_universal a h
    |}.

Definition OmegaComp {D E F : OmegaCPO}
    (g : OmegaMap E F) (f : OmegaMap D E)
  : OmegaMap D F.
Proof.
  refine (MakeOmegaMap (λ x, g (f x)) _). constructor.
  - intros x y p. exact (omega_mono (f := g) _ _
      (omega_mono (f := f) _ _ p)).
  - intros a h.
    pose (b := λ n, f (a n)).
    assert (k : is_omega_chain b).
    { intro n. exact (omega_mono (f := f) _ _ (h n)). }
    exact (map_ajoin (omega_mono (f := g)) b
      (omega_join_universal b k) (omega_continuous (f := g) b k)
      (omega_continuous (f := f) a h)).
Defined.

(** Restrict the monotone maps between posets. Equality of
    continuous maps is pointwise setoid equality. *)

(** 在偏序之间限制单调映射。连续映射的相等是逐点广集相等。 *)

#[program]
Definition OmegaCPORestriction
  : HomRestriction PosetCat OmegaCPO OmegaCPOToPoset
  :=
  {|arrow := OmegaMap
  ; underlying _ _ f :=
      (monotone_resp (f := f) omega_mono; omega_mono (f := f))
  ; lift_id := OmegaId
  ; lift_comp _ _ _ := OmegaComp
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition OmegaCPOCat
  : Cat
  := RestrictedCat OmegaCPORestriction.

Definition OmegaCPOForgetF
  : Fct OmegaCPOCat PosetCat
  := RestrictedInclusionF OmegaCPORestriction.

#[global]
Instance OmegaMap_proper (D E : OmegaCPO)
  : Proper (@HomEq OmegaCPOCat D E ==>
      pointwise_relation D (carrier_equiv E))
      (OmegaMap_omegaFunction D E)
  := λ _ _ e, e.

(** The underlying setoid functor retains the action on points. *)

(** 底层广集函子保留映射在点上的作用。 *)

#[program]
Definition OmegaCPOSetF
  : Fct OmegaCPOCat SetCat
  := MakeFct
    {|fobj D := D
    ; fmap _ _ f := monotone_resp (f := f) omega_mono
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g e. exact e. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
