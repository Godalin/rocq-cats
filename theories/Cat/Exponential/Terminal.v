From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core.

(** * Exponentials with Terminal Codomain *)

(** * 终余域的指数 *)

(** ** Candidate Universal Properties

    Fix products and a terminal codomain. An evaluation with terminal
    source is exponential; conversely its exponential property forces
    that source to be terminal. No chosen exponentials are needed. *)

(** ** 候选泛性质

    固定积与终余域。源为终对象的求值具有指数性质；反之，指数性质迫使
    该源为终对象。不需要选定指数结构。 *)

Section TerminalCodomain.
Context {C : Cat} `{HP : !HasProduct C}.
Context {X Y E : Ob C} (HY : is_terminal Y).
Context (ev : Hom (E × X) Y).

(** Terminality supplies the transpose and its uniqueness directly. *)

(** 终性直接提供转置及其唯一性。 *)

Definition terminal_exp (HE : is_terminal E) : is_exp X Y E ev.
Proof.
  intros Z f. exists (HE Z).1. split.
  - transitivity (HY ((Z × X)%ob)).1.
    + apply (HY ((Z × X)%ob)).2. exact I.
    + symmetry. apply (HY ((Z × X)%ob)).2. exact I.
  - intros k _. apply (HE Z).2. exact I.
Defined.

(** The exponential mediator into a terminal codomain is already the
    unique arrow to the candidate source. Its selected map is retained. *)

(** 到终余域的指数中介已是到候选源的唯一箭头，保留其选定映射。 *)

Definition exp_terminal_source (H : is_exp X Y E ev) : is_terminal E.
Proof.
  intros Z. destruct (H Z (HY ((Z × X)%ob)).1) as [h Hh].
  exists h. split; [exact I |]. intros k _.
  apply Hh. apply (HY ((Z × X)%ob)).2. exact I.
Defined.
End TerminalCodomain.
