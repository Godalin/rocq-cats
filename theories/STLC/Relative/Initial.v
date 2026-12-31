From Cats Require Export
  STLC.Relative.Correctness
  STLC.InitialDecision.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Natural
  Cat.Functor.Core
  Cat.Equivalence.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model.

(** * Relative Normal Forms in an Initial Model *)

(** * 始模型中的相对正规形 *)

Section FreeEquality.
Universes b e l.
Context {B : Type@{b}} {M : CCCModel@{b l b b e} B}
    (h : @is_initial (CCCModelCat B) M).

Let i := initial_unique h (CtxModel_initial B).
Let F : Fct M (CtxModel B) := i.1.

(** The interpretation followed by categorical normalization
    detects equality by pointwise equality of raw trees. *)

(** 解释后再作范畴正规化，以逐点的原始树相等刻画态射相等。 *)

Definition initial_map_nf {X Y : M} (f g : Hom X Y)
  : f ≈ g ↔ SubEq (relative_nf_sub (fmap F f))
      (relative_nf_sub (fmap F g)).
Proof.
  split.
  - intro p. apply relative_nf_sub_complete.
    exact (fst (initial_map_eq h f g) p).
  - intro p. apply (snd (initial_map_eq h f g)).
    intros A x.
    refine (tm_eq_trans (relative_nf_sub_sound (fmap F f) A x) _).
    refine (tm_eq_trans (tm_eq_of_eq (p A x)) _).
    exact (tm_eq_sym (relative_nf_sub_sound (fmap F g) A x)).
Defined.

End FreeEquality.
