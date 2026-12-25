From Cats Require Export Cat.Enriched.Natural.
From Cats Require Import Cat.Monoidal.Coherence Cat.Isomorphism.

#[local]
Open Scope monoidal_scope.

(** * Underlying Ordinary Categories

    A point of a hom object is an arrow from the tensor unit.
    Use the inverse left unitor to supply two copies of that
    unit. The tensor need not be cartesian. *)

(** * 底层普通范畴

    Hom 对象的点是从张量单位出发的箭头。
    左单位子的逆给出两份张量单位，无需张量是笛卡尔积。 *)

Section UnitPoints.
Context {V : Cat} `{!HasMonoidal V}.

(** Splitting the unit before or after reassociation agrees. *)

(** 拆分张量单位与重新结合相容。 *)

Lemma tensor_unit_split
  : α[𝐈; 𝐈; 𝐈] ∘ (λ⁻¹[𝐈] ⊗ id[𝐈])
    ≈ id[𝐈] ⊗ λ⁻¹[𝐈].
Proof.
  apply (iso_cancel_l (tensor_unitor_l _)).
  rewrite <- comp_assoc, tensor_unitor_l_tensor,
    <- tensor_map_comp, tensor_map_unitor_l.
  rewrite (snd (tensor_unitor_l _).2.2), comp_id_l,
    tensor_map_id. symmetry. exact (fst (tensor_unitor_l _).2.2).
Qed.

Context (C : EnrichedCat V).

(** Tensor two points before applying enriched composition. *)

(** 先取两个点的张量，再应用富集复合。 *)

Definition enriched_point_comp {X Y Z : C}
    (g : Hom 𝐈 (enriched_hom Y Z)) (f : Hom 𝐈 (enriched_hom X Y))
  : Hom 𝐈 (enriched_hom X Z)
  := enriched_comp X Y Z ∘ (g ⊗ f) ∘ λ⁻¹[𝐈].

Lemma enriched_point_id_l {X Y : C} (f : Hom 𝐈 (enriched_hom X Y))
  : enriched_point_comp (enriched_id Y) f ≈ f.
Proof.
  unfold enriched_point_comp.
  rewrite <- (comp_id_r (enriched_id Y)), <- (comp_id_l f).
  rewrite tensor_map_comp, <- comp_assoc, enriched_unit_l,
    tensor_map_unitor_l, comp_assoc, (snd (tensor_unitor_l _).2.2).
  rewrite comp_id_r, comp_id_l. reflexivity.
Qed.

Lemma enriched_point_id_r {X Y : C} (f : Hom 𝐈 (enriched_hom X Y))
  : enriched_point_comp f (enriched_id X) ≈ f.
Proof.
  unfold enriched_point_comp.
  rewrite <- (comp_id_r (enriched_id X)), <- (comp_id_l f).
  rewrite tensor_map_comp, <- comp_assoc, enriched_unit_r,
    tensor_map_unitor_r, comp_assoc, <- tensor_unit_coincide,
    (snd (tensor_unitor_l _).2.2).
  rewrite comp_id_r, comp_id_l. reflexivity.
Qed.

(** Separate the three points from the two compositions.
    Naturality moves the associator to the tensor units. *)

(** 将三个点与两次复合分离，利用自然性把结合子移到张量单位上。 *)

Lemma enriched_point_assoc {W X Y Z : C}
    (h : Hom 𝐈 (enriched_hom Y Z)) (g : Hom 𝐈 (enriched_hom X Y))
    (f : Hom 𝐈 (enriched_hom W X))
  : enriched_point_comp (enriched_point_comp h g) f
    ≈ enriched_point_comp h (enriched_point_comp g f).
Proof.
  unfold enriched_point_comp.
  rewrite !comp_assoc.
  rewrite <- (comp_id_l f) at 1.
  rewrite <- (comp_id_l h) at 2.
  rewrite !tensor_map_comp.
  rewrite <- (comp_id_r f) at 1.
  rewrite <- (comp_id_r h) at 2.
  rewrite !tensor_map_comp, <- !comp_assoc, enriched_assoc.
  rewrite !comp_assoc, <- (comp_assoc α[_; _; _]),
    tensor_map_assoc, !comp_assoc, <- (comp_assoc α[_; _; _]),
    tensor_unit_split.
  reflexivity.
Qed.

(** Keep equality of points exactly as it is in the base. *)

(** 点的相等直接沿用基底中的态射相等。 *)

#[program]
Definition UnderlyingCat
  : Cat
  := MakeCat C
    {|CatHomSet X Y := HomSet 𝐈 (enriched_hom X Y)
    ; cat_id X := enriched_id X
    ; cat_comp X Y Z := @enriched_point_comp X Y Z
    ; cat_comp_proper := _
    ; cat_comp_id_r := _
    ; cat_comp_id_l := _
    ; cat_comp_assoc := _
    |}.
Next Obligation.
  intros g g' E f f' H. unfold enriched_point_comp.
  rewrite E, H. reflexivity.
Qed.
Next Obligation. apply enriched_point_id_r. Qed.
Next Obligation. apply enriched_point_id_l. Qed.
Next Obligation. apply enriched_point_assoc. Qed.

End UnitPoints.

(** An enriched functor acts on points by postcomposition. *)

(** 富集函子通过后复合作用在点上。 *)

#[program]
Definition UnderlyingF {V : Cat} `{!HasMonoidal V}
    {C D : EnrichedCat V} (F : EnrichedFct C D)
  : Fct (UnderlyingCat C) (UnderlyingCat D)
  := MakeFct
    {|fobj X := F X
    ; fmap X Y f := enriched_fmap F X Y ∘ f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g E.
  exact (comp_proper (enriched_fmap F X Y) _
    (reflexivity _) _ _ E).
Qed.
Next Obligation. apply enriched_fmap_id. Qed.
Next Obligation.
  unfold enriched_point_comp.
  rewrite <- !comp_assoc, enriched_fmap_comp, tensor_map_comp.
  rewrite !comp_assoc. reflexivity.
Qed.
(** Evaluate the enriched naturality diagram at a point. *)

(** 在一个点上计算富集自然性图表。 *)

#[program]
Definition UnderlyingN {V : Cat} `{!HasMonoidal V}
    {C D : EnrichedCat V} {F G : EnrichedFct C D}
    (t : EnrichedNat F G)
  : UnderlyingF F ⇒ UnderlyingF G
  := MakeNat {|nt X := t X|} {|nat_naturality := _|}.
Next Obligation.
  unfold enriched_point_comp.
  assert (U : λ⁻¹[𝐈] ≈ ρ⁻¹[𝐈]).
  { apply (iso_cancel_l (tensor_unitor_r _)).
    rewrite (snd (tensor_unitor_r _).2.2), <- tensor_unit_coincide.
    exact (snd (tensor_unitor_l _).2.2). }
  pose proof (comp_proper _ _ (enriched_naturality t X Y)
    _ _ (reflexivity (f : Hom 𝐈 (enriched_hom X Y)))) as E.
  rewrite !comp_assoc, tensor_unitor_l_inv_natural,
    tensor_unitor_r_inv_natural, <- U in E.
  rewrite <- (comp_id_r (t Y)), <- (comp_id_r (t X)),
    !tensor_map_comp, !comp_assoc.
  unfold tensor_map. rewrite tensor_sequence_left,
    tensor_sequence_right. exact E.
Qed.
