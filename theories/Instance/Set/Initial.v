From Cats.Set Require Export Empty.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Instance.Set.Core.

(** * An Initial Setoid *)

(** * 始广集 *)

(** Choose the empty setoid as the initial object. *)

(** 选择空广集作为始对象。 *)

Program Definition SetCat_HasInitial
  : HasInitial SetCat
  :=
  {|hasOpTerminal :=
      {|Term := EmptyS
      |}
  |}.
Next Obligation.
  intros X. assert (h : EmptyS →r X).
  { unshelve notypeclasses refine {|func := _
                                  |}.
    - exact (λ x, match x with end).
    - intros x. destruct x. }
  exists h.
  split. exact I. intros f _ x. destruct x.
Defined.
