From Cats Require Export
  Algebra.Group.Category
  Algebra.Group.Morphism
  Algebra.Monoid.Presentation.

(** * Groups as Strict One-Object Groupoids

    The monoid presentation keeps the selected inverse at the sole
    object. Conversely the chosen groupoid inverse equips its
    endomorphism monoid with a group structure. *)

(** * 群作为严格单对象群胚

    幺半群呈现在唯一对象处沿用选定的逆。反过来，群胚给定的逆使该对象的
    自态射幺半群成为群。 *)

Definition GroupOneObjGpd (G : Group)
  : OneObjGpd
  := OneObjGpdOfOneObj (MonoidOneObj G) (MonoidOneObjCat_IsGpd G).

Definition OneObjGpdGroup (C : OneObjGpd)
  : Group
  := EndGroup C (sole C).

(** The arrow actions of the monoid comparison already preserve
    inverses. Each functor uses the original maps and their laws. *)

(** 幺半群比较的态射作用已经保持逆。两个函子均沿用原映射和函子律。 *)

Program Definition GroupOneObjGpdF
  : Fct GroupCat OneObjGpdCat
  := MakeFct
    {|fobj := GroupOneObjGpd
    ; fmap _ _ := MonoidMapF
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g E x. exact (E x). Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Program Definition OneObjGpdGroupF
  : Fct OneObjGpdCat GroupCat
  := MakeFct
    {|fobj := OneObjGpdGroup
    ; fmap _ _ := one_monoid_map
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros F G E x. exact (E x). Qed.
Next Obligation. intro x. apply sole_arrow_end. Qed.
Next Obligation. intro x. exact (@one_map_comp X Y Z f g x). Qed.

(** Both natural comparisons restrict from the underlying monoids.
    Their inverse components are the same maps and functors. *)

(** 两个自然比较都由底层幺半群的比较限制而来。
    逆分量沿用原映射和函子。 *)

Program Definition group_one_obj_roundtrip_iso
  : OneObjGpdGroupF ∘F GroupOneObjGpdF ≅N @IdF GroupCat
  := (MakeNat {|nt G := monoid_one_obj_roundtrip_iso.1 G|}
      {|nat_naturality := _|};
      λ G, monoid_one_obj_roundtrip_iso.2 G).
Next Obligation.
  exact (nat_naturality monoid_one_obj_roundtrip_iso.1 f).
Qed.

Program Definition one_obj_group_roundtrip_iso
  : GroupOneObjGpdF ∘F OneObjGpdGroupF ≅N @IdF OneObjGpdCat
  := (MakeNat {|nt C := one_obj_monoid_roundtrip_iso.1 C|}
      {|nat_naturality := _|};
      λ C, one_obj_monoid_roundtrip_iso.2 C).
Next Obligation.
  exact (nat_naturality one_obj_monoid_roundtrip_iso.1 f).
Qed.

Definition group_one_obj_equiv
  : GroupCat ≃C OneObjGpdCat
  := (GroupOneObjGpdF; (OneObjGpdGroupF;
       (group_one_obj_roundtrip_iso, one_obj_group_roundtrip_iso))).

(** The triangles are those of the monoid comparison. *)

(** 三角恒等式沿用幺半群比较的三角恒等式。 *)

Lemma group_one_obj_triangle (G : Group)
  : fmap GroupOneObjGpdF (group_one_obj_roundtrip_iso.1 G)
    ≈ one_obj_group_roundtrip_iso.1 (GroupOneObjGpdF G).
Proof. exact (monoid_one_obj_triangle G). Qed.

Lemma one_obj_group_triangle (C : OneObjGpd)
  : fmap OneObjGpdGroupF (one_obj_group_roundtrip_iso.1 C)
    ≈ group_one_obj_roundtrip_iso.1 (OneObjGpdGroupF C).
Proof. exact (one_obj_monoid_triangle C). Qed.
