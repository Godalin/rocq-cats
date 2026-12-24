From Cats Require Export
  Algebra.Semigroup.Category
  Algebra.Magma.Bounds.

(** * Empty and Singleton Semigroups

    Associativity adds no condition to the homomorphisms. *)

(** * 空半群与单点半群

    结合律不对同态增加任何条件。 *)

#[program]
Definition EmptySemigroup
  : Semigroup
  := SemigroupOfMagma EmptyMagma _.
Next Obligation. constructor. intros. exact tt. Qed.

#[program]
Definition TrivialSemigroup
  : Semigroup
  := SemigroupOfMagma TrivialMagma _.
Next Obligation. constructor. intros. exact tt. Qed.

#[global]
Instance SemigroupCat_HasInitial
  : HasInitial SemigroupCat
  :=
  {|hasOpTerminal :=
    Build_HasTerminal (SemigroupCat^op) EmptySemigroup
      (λ X, EmptyMagma_initial X)
  |}.

#[global]
Instance SemigroupCat_HasTerminal
  : HasTerminal SemigroupCat
  := Build_HasTerminal SemigroupCat TrivialSemigroup
    (λ X, TrivialMagma_terminal X).
