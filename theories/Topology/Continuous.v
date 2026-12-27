From Cats.Topology Require Export Core.

(** * Continuous Maps

    Continuity pulls opens back along a respectful map.
    No choice of a presentation of the inverse image is needed. *)

(** * 连续映射

    连续映射是开集的原像仍为开集的保相等映射。
    原像直接由复合给出，无需另选表示。 *)

Minks.Mixin IsContinuous (X Y : TopSpace) (f : X →r Y)
  :=
  { open_preimage (U : Y → Type)
    : is_open Y U → is_open X (λ x, U (f x))
  }.

Arguments open_preimage {_ _ _ _ _} _.

Minks.Struct ContMap (X Y : TopSpace)
  over  underlyingMap : FunS_resp X Y
  with  isContinuous : IsContinuous [X, Y, underlyingMap].

Arguments MakeContMap {_ _} & _ _.

(** Pointwise equal maps have equivalent inverse images
    because open subsets respect equality in the target. *)

(** 开集尊重目标空间的相等，因此逐点相等的映射给出等价的原像。 *)

#[global]
Instance IsContinuous_proper (X Y : TopSpace)
  : Proper (carrier_equiv (X →S Y) ==> iffT) (IsContinuous X Y).
Proof.
  intros f g E. split; intros H; constructor; intros U h.
  - refine (open_ext _ (open_preimage (f := f) h)).
    intro x. apply (open_respects h). apply E.
  - refine (open_ext _ (open_preimage (f := g) h)).
    intro x. apply (open_respects h). symmetry. apply E.
Qed.

#[global]
Instance id_resp_IsContinuous (X : TopSpace)
  : IsContinuous X X id_resp.
Proof. constructor. intros U h. exact h. Qed.

#[global]
Instance comp_resp_IsContinuous {X Y Z : TopSpace}
    (g : Y →r Z) (f : X →r Y)
    `{!IsContinuous Y Z g} `{!IsContinuous X Y f}
  : IsContinuous X Z (g ∘r f).
Proof.
  constructor. intros U h.
  exact (open_preimage (f := f) (open_preimage (f := g) h)).
Qed.
