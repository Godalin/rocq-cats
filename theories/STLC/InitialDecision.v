From Cats Require Export
  STLC.Model.
From Cats Require Import
  STLC.SubstitutionDecision
  Cat.Core
  Cat.Terminal
  Cat.Natural
  Cat.Functor.Core
  Cat.Equivalence.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.CCC.Model.
From Cats.Set Require Import
  Decision.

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

Definition initial_map_decision
    (d : ∀ x y : B, Decision (x = y))
    {X Y : M} (f g : Hom X Y)
  : Decision (f ≈ g)
  := decision_iff (initial_map_eq f g)
    (sub_tm_eq_decision d (fmap F f) (fmap F g)).

End FreeEquality.
