From Cats Require Import
  Instance.Set.Core
  Instance.Set.Group
  Instance.Bool.Group.
From CatsTests.algebra Require Import
  GroupExtensions.

Local Open Scope monoidal_scope.
Local Open Scope algebra_scope.

(** The size of the sole object is independent of both native sizes. *)

Section Levels.
Universes u p l o.
Constraint u < p, p < o, o < l.

Definition high_equality
  : GroupObjCat (SetCat@{u p _ l}) ≃C OneObjGpdCat@{_ _ _ _ _ _ o u p}
  := group_obj_one_obj_equiv.

Definition high_carrier
  : GroupObjCat (SetCat@{p u _ l}) ≃C OneObjGpdCat@{_ _ _ _ _ _ o p u}
  := group_obj_one_obj_equiv.

End Levels.

(** The unbundled comparisons also work when the object level exceeds
    the bound used for group laws. The ambient setoid category has
    its own object bound. Only the functor homs need raising. *)

Section LargerObjects.
Universes u p l o h.
Constraint u < p, p < l, l < o, o < h.

Definition forward
  : Fct GroupCat@{_ l _ _ _ u p} OneObjGpdCat@{_ l h _ _ _ o u p}
  := GroupOneObjGpdF.

Definition backward
  : Fct OneObjGpdCat@{_ l h _ _ _ o u p} GroupCat@{_ l _ _ _ u p}
  := OneObjGpdGroupF.

Definition group_comparison
  : backward ∘F forward ≅N IdF
  := group_one_obj_roundtrip_iso.

Definition groupoid_comparison
  : forward ∘F backward ≅N IdF
  := one_obj_group_roundtrip_iso.

End LargerObjects.

(** The two parents of the groupoid share one category. *)

Example shared_category (C : OneObjGpd)
  : OneObjToCat (OneObjGpdToOneObj C) = GpdToCat (OneObjGpdToGpd C).
Proof. reflexivity. Qed.

(** The two groups share a monoid but choose distinct native inverses
    and left/right witnesses. Transport across all three presentations
    must keep those computational choices separate. *)

Definition recovered (G : Group)
  : Group
  := OneObjGpdGroup (group_obj_one_obj_equiv.1 (SetGroupObj G)).

Example selected_inverses
  : ((true : recovered FirstGroup)⁻¹, (true : recovered SecondGroup)⁻¹)
    = (false, true).
Proof. reflexivity. Qed.

Example selected_laws
  : let L := recovered FirstGroup in
    let R := recovered SecondGroup in
    ((mul_inv_l (true : L), mul_inv_r (true : L)),
     (mul_inv_l (true : R), mul_inv_r (true : R)))
    = ((false,true), (true,false)).
Proof. reflexivity. Qed.

(** The same underlying map is a homomorphism despite the different
    representatives of the inverse. The law uses the setoid equality. *)

Definition first
  := SetGroupObj FirstGroup.
Definition second
  := SetGroupObj SecondGroup.

Definition change_inverse
  : MonoidHomS first second
  := monoid_hom_id (GroupObjToMonoidObj first).

Example preserves_inv
  : change_inverse.1 ∘ inv[first] ≈ inv[second] ∘ change_inverse.1.
Proof. exact (@group_obj_hom_inv _ _ first second change_inverse). Qed.

Example different_representatives
  : (change_inverse.1 (inv[first] true),
     inv[second] (change_inverse.1 true))
    = (false,true).
Proof. reflexivity. Qed.

(** The composite equivalence computes on a nonidentity map and its
    return. The trivial homomorphism collapses the group of order two. *)

Definition two
  := SetGroupObj BoolS_Group.

Program Definition collapse
  : MonoidHomS two two
  := (MakeFunS_resp {|resp_func _ := false|}; _).
Next Obligation. split; [intros [] | intros [x y]]; reflexivity. Qed.

Definition collapsed
  := @fmap _ _ group_obj_one_obj_equiv.1 two two collapse.

Example collapse_computes : @fmap _ _ collapsed tt tt true = false.
Proof. reflexivity. Qed.

Definition presented
  := group_obj_one_obj_equiv.1 two.

Example collapse_roundtrip
  : (@fmap _ _ group_obj_one_obj_equiv.2.1
       presented presented collapsed).1 true = false.
Proof. reflexivity. Qed.
