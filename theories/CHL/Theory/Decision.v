From Cats.CHL.Relative Require Import Agreement.
From Cats.CHL.Simple Require Import Initial.
From Cats.CHL.Theory Require Export Free.
From Cats.Set Require Import Decision.
From Cats.Cat Require Import
  Core
  Terminal
  Natural
  Functor.Core
  Equivalence.Core
  CCC.Core
  CCC.Functor
  CCC.Model.

(** * Equality in Any Initial Presentation

    A chosen initiality witness gives an interpretation
    into context syntax. Its left quasi-inverse reflects
    equality. This argument needs neither an algorithm for
    arbitrary primitive equations nor equality of objects. *)

(** * 任意始呈现中的相等

    选定的始性见证给出到上下文语法的解释。它的左拟逆
    反映相等。论证无需任意原始方程的判定算法或对象相等。 *)

Section FreeEquality.
Universes b e l.
Context {B : Type@{b}} {M : CCCModel@{b l b b e} B}
    (h : @is_initial (CCCModelCat B) M).

Let i := initial_unique h (CtxModel_initial B).
Let F : Fct M (CtxModel B) := i.1.

Definition initial_map_eq {X Y : M} (f g : Hom X Y)
  : f ≈ g ↔ SubTmEq@{b e _} (fmap F f) (fmap F g).
Proof.
  split.
  - intro p. exact (fmap_proper f g p).
  - exact (@quasi_inv_faithful M (CtxModel B)
      F i.2.1 (fst i.2.2).1 X Y f g).
Defined.

(** The interpretation followed by categorical normalization
    detects equality by pointwise equality of raw trees. *)

(** 解释后再作范畴正规化，以逐点的原始树相等刻画态射相等。 *)

Definition initial_map_nf {X Y : M} (f g : Hom X Y)
  : f ≈ g ↔ SubEq (relative_nf_sub (fmap F f))
      (relative_nf_sub (fmap F g)).
Proof.
  split.
  - intro p. apply relative_nf_sub_complete.
    exact (fst (initial_map_eq f g) p).
  - intro p. apply (snd (initial_map_eq f g)).
    intros A x.
    refine (tm_eq_trans (relative_nf_sub_sound (fmap F f) A x) _).
    rewrite (p A x). apply tm_eq_sym.
    apply relative_nf_sub_sound.
Defined.

Definition initial_map_decision
    (d : ∀ x y : B, Decision (x = y))
    {X Y : M} (f g : Hom X Y)
  : Decision (f ≈ g)
  := decision_iff (initial_map_eq f g)
    (sub_tm_eq_decision d (fmap F f) (fmap F g)).

End FreeEquality.
