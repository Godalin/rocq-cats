From Cats Require Import
  Cat.Functor.Core
  Cat.Adjunction
  Instance.Set.Core
  Instance.Set.Word
  Instance.Set.Writer.

Local Open Scope algebra_scope.

(** The countable sum must not force the alphabet into Set. The
    adjunction acts by the same fold, with no choice of a new map. *)

Section LargeAlphabet.
Universe u.
Constraint Set < u.
Context (G : SetCat@{u u _ _}) (M : Monoid@{u u u}) (f : G →r M).

Example word_unit (a : G)
  : adj_unit FreeMonoidAdj G a = letter_resp G a
  := eq_refl.

Example word_unadjunct (w : FreeMonoid G)
  : (@unadjunct _ _ _ _ FreeMonoidAdj G M f).1 w
  = (extend_letters G M f).1 w
  := eq_refl.

Example writer_word (X : SetCat@{u u _ _}) (x : X) (a : G)
  : fst (free_writer_inj G X (a,x)) = letter_resp G a
  := eq_refl.

End LargeAlphabet.
