From Cats.Topology Require Export Open.

(** * Locales

    A map of locales acts on opens in the opposite direction.
    Use the opposite category of frames with its own composition. *)

(** * Locale 范畴

    Locale 映射反向作用于开集。
    直接使用框架范畴的反范畴及其复合。 *)

Definition LocaleCat@{u e r i +}
  : Cat
  := (FrameCat@{u e r i _ _ _ _ _ _})^op.

(** Sending a space to its frame of opens is covariant into
    locales. Equal continuous maps induce equal inverse images
    because membership in an open respects point equality. *)

(** 取开集框架给出到 Locale 范畴的协变函子。
    开集隶属保持点的相等，因此相等的连续映射诱导相等的逆像。 *)

#[program]
Definition OpenF@{u e m o +}
  : Fct (TopCat@{u e m o _ _ _ _ _ _}) LocaleCat
  := MakeFct
    {|fobj := OpenFrame
    ; fmap _ _ f := OpenPreimage f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g E U. split; intro x.
  - exact (fst (open_member_proper U _ _ (E x))).
  - exact (snd (open_member_proper U _ _ (E x))).
Qed.
Next Obligation. intro U. split; exact (λ _ h, h). Qed.
Next Obligation. intro U. split; exact (λ _ h, h). Qed.

(** For a T0 target, inverse images distinguish maps.
    Testing an open at a source point compares the two values
    in the specified equality of the target. *)

(** 当目标满足 T0 条件时，逆像可以区分映射。
    在源空间的每一点检验开集，即能按目标的指定相等比较两个值。 *)

Lemma OpenF_reflects_eq {X Y : TopSpace} (h : is_t0 Y)
    (f g : Hom[TopCat] X Y) (E : fmap OpenF f ≈ fmap OpenF g)
  : f ≈ g.
Proof.
  intro x. apply h. intros U k.
  destruct (E (MakeOpenSet Y U {|openness := k|})) as [p q].
  exact (p x, q x).
Qed.
