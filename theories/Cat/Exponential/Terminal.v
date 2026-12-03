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

(** ** Terminal Argument

    With a terminal argument, projection evaluates an exponential whose
    representing object is the result itself. Only products are chosen;
    the supplied terminal witness determines the transpose. *)

(** ** 终输入

    输入为终对象时，投影求值的指数以结果对象本身为表示对象。只选定积，
    给定的终性见证决定转置。 *)

Section TerminalArgument.
Context {C : Cat} `{HP : !HasProduct C}.
Context {T : Ob C} (HT : is_terminal T).

(** Extend the context by its unique terminal argument, evaluate, and
    recover the original map by the product equations. *)

(** 用唯一终实参扩充上下文，再求值，通过积方程恢复原映射。 *)

Definition terminal_argument_exp (Y : Ob C) : is_exp T Y Y π1.
Proof.
  intros Z f. exists (f ∘ ⟨id, (HT Z).1⟩). split.
  - rewrite cross_η, product_β1, comp_assoc, product_comp_r, comp_id_l.
    assert (H : (HT Z).1 ∘ π1 ≈ (π2 : Hom (Z × T) T)).
    { transitivity (HT ((Z × T)%ob)).1.
      - apply (HT ((Z × T)%ob)).2. exact I.
      - symmetry. apply (HT ((Z × T)%ob)).2. exact I. }
    rewrite H.
    assert (K : (⟨π1, π2⟩ : Hom (Z × T) (Z × T)) ≈ id).
    { symmetry. apply product_pair_unique. split; cato. }
    rewrite K, comp_id_r. reflexivity.
  - intros k Hk. rewrite cross_η, product_β1 in Hk.
    rewrite <- Hk, comp_assoc, product_β1, comp_id_r. reflexivity.
Defined.
End TerminalArgument.
