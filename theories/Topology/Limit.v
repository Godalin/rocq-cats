From Cats.Topology Require Export Lift.
From Cats.Cat Require Import
  Natural Diagram.Core Limit.Core Colimit.Core
  Product.Core Coproduct.Core Equalizer Coequalizer
  Limit.Transport Limit.Product Limit.Equalizer
  Colimit.Coproduct Colimit.Coequalizer.
From Cats.Set.Category Require Import
  Product Coproduct Equalizer Coequalizer Limit Colimit.

(** * Limits and Colimits of Spaces

    Lift any chosen underlying limit. Its projections generate
    the topology, so the setoid mediator is already continuous. *)

(** * 空间的极限与余极限

    提升任意选定的底层极限。投影生成极限拓扑，
    因此广集上的中介映射已连续。 *)

Section LiftLimits.
Context {J : Cat} (D : Fct J TopCat).
Let E := TopForgetF ∘F D.
Context `{!HasLimit SetCat E}.
Let p (i : J) : (lim E) →r D i := πlim[E] i.
Let L := InitialSpace (λ i, D i) p.

#[program]
Definition TopLimitCone
  : L ⇒Δ D
  := MakeNat {|nt i := initial_leg (λ j, D j) p i|}
    {|nat_naturality := _|}.
Next Obligation. exact (nat_naturality (πlim[E]) f). Qed.

Definition TopLimit
  : HasLimit TopCat D.
Proof.
  refine
    {|Lim := L
    ; limit_cone := TopLimitCone
    ; limit_universal := _
    |}.
  intros X μ.
  destruct (limit_universal E X (MapCone TopForgetF μ))
    as [h [b k]].
  assert (c : IsContinuous X L h).
  { apply (snd (initial_continuous (λ i, D i) p h)).
    intro i. apply (snd (IsContinuous_proper X (D i)
      (p i ∘r h) (μ i) (b i))).
    exact (ContMap_isContinuous _ _ (μ i)). }
  exists (MakeContMap h c). split.
  - exact b.
  - intros g e. exact (k (ContMapToFunS_resp _ _ g) e).
Defined.

End LiftLimits.

(** The dual construction uses the same lifting argument on
    opposite cones. The final topology tests the injections. *)

(** 对偶构造在反锥上使用同一提升论证。
    终拓扑沿各注入检验连续性。 *)

Section LiftColimits.
Context {J : Cat} (D : Fct J TopCat).
Let E := TopForgetF ∘F D.
Context `{!HasColimit SetCat E}.
Let q (i : J) : D i →r Colim E := colimit_cocone E i.
Let L := FinalSpace (λ i, D i) q.

#[program]
Definition TopColimitCocone
  : D ⇒∇ L
  := {|op_cone := MakeNat {|nt i := final_leg (λ j, D j) q i|}
        {|nat_naturality := _|}|}.
Next Obligation.
  exact (nat_naturality (op_cone (colimit_cocone E)) f).
Qed.

Definition TopColimit
  : HasColimit TopCat D.
Proof.
  refine
    {|hasOpLimit :=
      {|Lim := L
      ; limit_cone := op_cone TopColimitCocone
      ; limit_universal := _
      |}
    |}.
  intros X μ.
  destruct (colimit_universal E X
    (op_cone (MapCocone TopForgetF (D := D) {|op_cone := μ|})))
    as [h [b k]].
  assert (c : IsContinuous L X h).
  { apply (snd (final_continuous (λ i, D i) q h)).
    intro i. apply (snd (IsContinuous_proper (D i) X
      (h ∘r q i) (μ i) (b i))).
    exact (ContMap_isContinuous _ _ (μ i)). }
  exists (MakeContMap h c). split.
  - exact b.
  - intros g e. exact (k (ContMapToFunS_resp _ _ g) e).
Defined.

End LiftColimits.

(** ** Chosen Shapes

    Reuse the underlying choices for discrete pairs and parallel
    arrows, including the opposite shapes. Arbitrary diagrams
    inherit the size bounds of the setoid constructions. *)

(** ** 选定形状

    对离散二点和平行箭头及其反形状复用底层选择。
    一般图式继承相应广集构造的大小限制。 *)

Definition TopLimits {J : Cat} `{!HasLimitsOfShape SetCat J}
  : HasLimitsOfShape TopCat J
  := {|hasLimit D := TopLimit D|}.

Definition TopColimits {J : Cat} `{!HasColimitsOfShape SetCat J}
  : HasColimitsOfShape TopCat J
  :=
  {|hasOpLimits :=
    {|hasLimit D := @TransportedLimit _ (TopCat^op) _ D
        (OpUnopF D).1 (OpUnopF D).2
        (@hasOpLimit TopCat _ _ (TopColimit (D^unopF)))
    |}
  |}.

Definition TopCat_HasProduct
  : HasProduct TopCat
  := @PairLimitsProduct TopCat (@TopLimits _ ProductLimits).

Definition TopCat_HasCoproduct
  : HasCoproduct TopCat
  := @PairColimitsCoproduct TopCat
    (@TopColimits _
      (@CoproductColimits SetCat SetCat_HasCoproduct)).

Definition TopCat_HasEqualizer
  : HasEqualizer TopCat
  := @ParallelLimitsEqualizer TopCat
    (@TopLimits _ (@EqualizerLimits SetCat SetCat_HasEqualizer)).

Definition TopCat_HasCoequalizer
  : HasCoequalizer TopCat
  := @ParallelColimitsCoequalizer TopCat
    (@TopColimits _ (@CoequalizerColimits SetCat
      SetCat_HasCoequalizer)).

Definition TopCat_HasLimitsOfShape (J : Cat)
  : HasLimitsOfShape TopCat J
  := @TopLimits J (SetCat_HasLimitsOfShape J).

Definition TopCat_HasColimitsOfShape (J : Cat)
  : HasColimitsOfShape TopCat J
  := @TopColimits J (SetCat_HasColimitsOfShape J).
