From Cats Require Import
  Algebra.Group.Quotient
  Instance.Bool.Group.
From Cats.Set Require Import
  Constant.

#[local]
Open Scope algebra_scope.

(** The quotient and image meet in one GroupCat without requiring
    the input groups to share their carrier or equality sizes. *)

Section Sizes.
Universes u e l v p k.
Constraint u < e, e < l, l < v, v < p, p < k.
Context {G : Group@{u e l}} {H : Group@{v p k}}
  (f : MonoidMap G H) (g : MonoidMap H G).

Example forward (x : G)
  : ((GroupFirstIso f).1 (QuotientMap (KernelSubgroup f) x)).1
    = f x
  := eq_refl.

Example backward (y : H) (x : G) (E : f x ≈S y)
  : (GroupFirstIso f).2.1 (y; (x; E))
    = QuotientMap (KernelSubgroup f) x
  := eq_refl.

Example smaller_target (x : H)
  : ((GroupFirstIso g).1 (QuotientMap (KernelSubgroup g) x)).1
    = g x
  := eq_refl.

End Sizes.

(** The constant homomorphism on the xor group sends both
    representatives to false. Its inverse on the image computes
    with the supplied witness, yet respects quotient equality. *)

#[program]
Definition collapse
  : MonoidMap BoolS_Group BoolS_Group
  := MakeMonoidMap (const[BoolS_Group] (1 : BoolS_Group))
    {|map_bop := _|} {|map_unit := _|}.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

Definition chosen (x : bool)
  : GroupOfSubgroup (ImageSubgroup collapse)
  := (false; (x; eq_refl)).

Example selected (x : bool)
  : (GroupFirstIso collapse).2.1 (chosen x) = x
  := eq_refl.

Example independent
  : (GroupFirstIso collapse).2.1 (chosen true)
    ≈S (GroupFirstIso collapse).2.1 (chosen false).
Proof.
  apply (func_proper (GroupFirstIso collapse).2.1). reflexivity.
Qed.

Fail Definition native_equality
  : (GroupFirstIso collapse).2.1 (chosen true)
    = (GroupFirstIso collapse).2.1 (chosen false)
  := eq_refl.
