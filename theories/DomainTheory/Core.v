From Stdlib Require Import
  Arith.PeanoNat.
From Cats.DomainTheory.Omega Require Export
  Core.

#[local]
Open Scope order_scope.

(** * Directed Completeness

    A directed family supplies a starting index and an index
    above any two given values. No order on the indices is
    required. Directed joins use the ordinary join property. *)

(** * 有向完备性

    有向族给出一个起始指标，并为任意两个值给出公共上界的指标。
    指标本身无须带序。有向上确界沿用一般的上确界泛性质。 *)

Definition is_directed {S : SetC} `{!HasOrder S}
    {I : Type} (a : I → S)
  := I ∧ (∀ i j, ∃ k, a i ≤ a k ∧ a j ≤ a k).

Minks.Mixin HasDJoin@{u e r i} (S : SetC@{u e})
  extends HasOrder@{u e r} S
  :=
  { djoin {I : Type@{i}} (a : I → S) : is_directed a → S
  ; djoin_universal {I : Type@{i}} (a : I → S) (h : is_directed a)
    : is_ajoin a (djoin a h)
  }.

Arguments djoin {_ _ _ _} _ _.
Arguments djoin_universal {_ _ _ _} _ _.

Minks.Struct DCPO@{u e r i}
  extends Poset@{u e r}
  with  hasDJoin : HasDJoin@{u e r i}.

(** A complete join semilattice needs no new choices. *)

(** 完备并半格无须作新的选择。 *)

Definition HasDJoinOfAJoin {S : SetC}
    `{!HasOrder S} `{!HasAJoin S}
  : HasDJoin S
  := {|djoin _ a _ := ajoin a
      ; djoin_universal _ a _ := ajoin_universal a
      |}.

(** ** Increasing Sequences

    Addition gives a common index for any two stages. *)

(** ** 递增序列

    两个层数之和给出它们的共同上界指标。 *)

Section Chains.
Context {P : Preorder} (a : nat → P) (h : is_omega_chain a).

Definition chain_directed
  : is_directed a.
Proof.
  split; [exact O|]. intros m n. exists (m + n)%nat. split.
  - rewrite Nat.add_comm. exact (chain_le a h n m).
  - exact (chain_le a h m n).
Defined.

End Chains.

(** ** Approximation

    Fix the size of directed joins. An approximation of [y]
    lies below one member of any directed family covering [y].
    A compact element approximates itself. *)

(** ** 逼近

    固定有向上确界的指标大小。若元素逼近 [y]，则对每个上确界
    覆盖 [y] 的有向族，它都在某一项之下。紧元素逼近自身。 *)

Section Approximation.
Universes i.
Context {D : DCPO@{_ _ _ i}}.

Definition leq_djoin {I : Type@{i}} (a : I → D)
    (h : is_directed a) (j : I)
  : a j ≤ djoin a h
  := fst (djoin_universal a h) j.

Definition djoin_leq {I : Type@{i}} (a : I → D)
    (h : is_directed a) (z : D)
  : (∀ j, a j ≤ z) → djoin a h ≤ z
  := snd (djoin_universal a h) z.

Definition way_below (x y : D)
  := ∀ (I : Type@{i}) (a : I → D) (h : is_directed a),
    y ≤ djoin a h → ∃ j, x ≤ a j.

Definition is_compact (x : D)
  := way_below x x.

Definition way_below_leq {x y : D} (h : way_below x y)
  : x ≤ y.
Proof.
  pose (a := λ _ : unit, y).
  assert (k : is_directed a).
  { split; [exact tt | intros; exists tt; split; reflexivity]. }
  exact (h unit a k (leq_djoin a k tt)).2.
Defined.

Definition way_below_mono {x y z w : D} (p : x ≤ y)
    (h : way_below y z) (q : z ≤ w)
  : way_below x w.
Proof.
  intros I a d e. destruct (h I a d (transitivity q e)) as [j v].
  exists j. exact (transitivity p v).
Defined.

#[global]
Instance way_below_proper
  : Proper ([≈S] ==> [≈S] ==> iffT) way_below.
Proof.
  intros x x' e y y' k.
  destruct (fst (poset_equiv _ _) e) as [p q].
  destruct (fst (poset_equiv _ _) k) as [a b].
  split; intro h.
  - exact (way_below_mono q h a).
  - exact (way_below_mono p h b).
Qed.

(** A join depends only on the values of the family. *)

(** 上确界只依赖族的逐项取值。 *)

Lemma djoin_ext {I : Type@{i}} (a b : I → D)
    (h : is_directed a) (k : is_directed b)
    (e : ∀ j, a j ≈S b j)
  : djoin a h ≈S djoin b k.
Proof.
  apply leq_antisym; apply djoin_leq; intro j.
  - rewrite (e j). apply leq_djoin.
  - rewrite <- (e j). apply leq_djoin.
Qed.

End Approximation.

Infix "≪" := way_below
  (at level 70, no associativity)
  : order_scope.

(** An algebraic dcpo presents each element by a small
    directed family of compact approximants. The entire type
    of compact elements may be larger than the index bound. *)

(** 代数有向完备偏序中的每个元素由一个小的紧逼近元有向族表示。
    全体紧元素的类型可以大于指标宇宙。 *)

Minks.Mixin IsAlgebraic@{u e r i +} (S : SetC@{u e})
  extends IsPoset@{u e r} S, HasDJoin@{u e r i} S
  :=
  { compact_basis (x : S)
    : ∃ I : Type@{i}, ∃ a : I → S,
      is_directed a ∧ (∀ j, is_compact (a j)) ∧ is_ajoin a x
  }.

Minks.Struct AlgebraicDCPO@{u e r i +}
  extends DCPO@{u e r i}
  with  isAlgebraic : IsAlgebraic.

(** ** Scott Continuity

    A monotone map preserves directed joins when its value at
    the join is a least upper bound of the image family. *)

(** ** Scott 连续性

    单调映射保持有向上确界，意即它在上确界处的值为像族的
    最小上界。 *)

Definition directed_image {P Q : Preorder} {f : P → Q}
    (h : is_monotone P Q f) {I : Type} {a : I → P}
    (d : is_directed a)
  : is_directed (λ i, f (a i)).
Proof.
  split; [exact (fst d) |]. intros i j.
  destruct (snd d i j) as [k [p q]]. exists k.
  exact (h _ _ p, h _ _ q).
Defined.

Minks.Mixin IsScott@{i +}
    (D : DCPO@{_ _ _ i}) (E : DCPO@{_ _ _ i}) (f : D → E)
  :=
  { scott_mono : is_monotone D E f
  ; scott_join {I : Type@{i}} (a : I → D) (h : is_directed a)
    : is_ajoin (λ j, f (a j)) (f (djoin a h))
  }.

Arguments scott_mono {_ _ _ _} _ _ _.
Arguments scott_join {_ _ _ _ _} _ _.

Minks.Struct ScottMap@{i +}
    (D : DCPO@{_ _ _ i}) (E : DCPO@{_ _ _ i})
  over  scottFunction : (D → E)
  with  isScott : IsScott [D, E, scottFunction].

Arguments MakeScottMap {_ _} & _ _.

(** Scott maps respect equality by monotonicity and antisymmetry. *)

(** Scott 映射由单调性与反对称性可知保持相等。 *)

#[global]
Instance scott_proper {D E : DCPO} (f : ScottMap D E)
  : Proper ([≈S] ==> [≈S]) f
  := monotone_proper (f := f) scott_mono.

Definition scott_resp {D E : DCPO} (f : ScottMap D E)
  : D →r E
  := MakeFunS_resp
    {|resp_func := f
    ; resp_proper := scott_proper f
    |}.

Definition ScottId (D : DCPO)
  : ScottMap D D
  := MakeScottMap (λ x, x)
    {|scott_mono _ _ p := p
    ; scott_join _ a h := djoin_universal a h
    |}.

(** A continuous map transports any presentation of the least
    upper bound. This lets composition ignore the chosen witness. *)

(** 连续映射保持最小上界的任意表示，因而复合无须依赖
    上确界见证的具体选择。 *)

Lemma scott_preserves@{i +}
    {D : DCPO@{_ _ _ i}} {E : DCPO@{_ _ _ i}}
    (f : ScottMap D E) {I : Type@{i}} (a : I → D)
    (h : is_directed a) (x : D) (k : is_ajoin a x)
  : is_ajoin (λ j, f (a j)) (f x).
Proof.
  exact (map_ajoin (scott_mono (f := f)) a
    (djoin_universal a h) (scott_join (f := f) a h) k).
Qed.

Definition ScottComp {D E F : DCPO}
    (g : ScottMap E F) (f : ScottMap D E)
  : ScottMap D F.
Proof.
  refine (MakeScottMap (λ x, g (f x)) _). constructor.
  - intros x y p. exact (scott_mono (f := g) _ _
      (scott_mono (f := f) _ _ p)).
  - intros I a h. exact (scott_preserves g (λ j, f (a j))
      (directed_image (scott_mono (f := f)) h) _
      (scott_join (f := f) a h)).
Defined.

(** Restrict monotone maps to Scott maps. Hom equality remains
    pointwise setoid equality. *)

(** 将单调映射限制到 Scott 映射。态射相等仍为逐点广集相等。 *)

#[program]
Definition DCPORestriction@{u e r i +}
  : HomRestriction PosetCat (DCPO@{u e r i}) DCPOToPoset
  :=
  {|arrow := ScottMap
  ; underlying _ _ f := (scott_resp f; scott_mono (f := f))
  ; lift_id := ScottId
  ; lift_comp _ _ _ := ScottComp
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition DCPOCat
  : Cat
  := RestrictedCat DCPORestriction.

Definition DCPOForgetF
  : Fct DCPOCat PosetCat
  := RestrictedInclusionF DCPORestriction.

#[global]
Instance ScottMap_proper (D E : DCPO)
  : Proper (@HomEq DCPOCat D E ==>
      pointwise_relation D (carrier_equiv E))
      (ScottMap_scottFunction D E)
  := λ _ _ e, e.

(** ** Forgetting Directed Completeness

    Every increasing sequence is directed. Choose its original
    directed join so the comparison computes on representatives. *)

(** ** 遗忘有向完备性

    每条递增链都是有向族。直接选用原有的有向上确界，
    因而比较在代表元上直接计算。 *)

Definition DCPO_HasOmegaJoin@{i +} (D : DCPO@{_ _ _ i})
  : HasOmegaJoin D
  := {|omega_join a h :=
          djoin (HasDJoin := DCPO_hasDJoin D) a (chain_directed a h)
      ; omega_join_universal a h :=
          djoin_universal (HasDJoin := DCPO_hasDJoin D) a
            (chain_directed a h)
      |}.

Definition DCPOToOmegaCPO@{i +} (D : DCPO@{_ _ _ i})
  : OmegaCPO
  := OmegaCPOOfPoset D (DCPO_HasOmegaJoin D).

Definition ScottMapToOmegaMap@{i +}
    {D : DCPO@{_ _ _ i}} {E : DCPO@{_ _ _ i}} (f : ScottMap D E)
  : OmegaMap (DCPOToOmegaCPO D) (DCPOToOmegaCPO E).
Proof.
  refine (MakeOmegaMap f _). constructor.
  - exact (scott_mono (f := f)).
  - intros a h. exact (scott_join (f := f) a (chain_directed a h)).
Defined.

#[program]
Definition DCPOToOmegaCPOF@{i +}
  : Fct DCPOCat OmegaCPOCat
  := MakeFct
    {|fobj (D : DCPO@{_ _ _ i}) := DCPOToOmegaCPO D
    ; fmap _ _ f := ScottMapToOmegaMap f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g e. exact e. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
