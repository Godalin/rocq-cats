From Stdlib Require Import Lists.List.
From Cats.Set Require Import Constant.
From Cats Require Import
  Algebra.Monoid.Terms
  Algebra.Monoid.Lawvere
  Cat.Functor.Core
  Cat.Adjunction
  Cat.FreeObject.Adjunction
  Cat.Natural.
From Cats.Set.Category Require Import Core.
From Cats Require Import Data.Bool.Group.
From Cats.Set.Computational Require Import
  Automaton
  Writer.

Local Open Scope algebra_scope.

(** The countable sum must not force the alphabet into Set. The
    adjunction acts by the same fold, with no choice of a new map. *)

Section LargeAlphabet.
Universe u.
Constraint Set < u.
Context (G : SetCat@{u u _ _}) (M : Monoid@{u u u}) (f : G →r M).

(** The default instance selects finite words and the singleton map. *)

Example word_object : FreeFct MonoidForgetF G = FreeMonoid G
  := eq_refl.

Example word_unit (a : G)
  : adj_unit (FreeAdj MonoidForgetF) G a = letter_resp G a
  := eq_refl.

Example word_unadjunct (w : FreeMonoid G)
  : (@unadjunct _ _ _ _ FreeMonoidAdj G M f) w
  = (extend_letters G M f) w
  := eq_refl.

Example writer_word (X : SetCat@{u u _ _}) (x : X) (a : G)
  : fst (free_writer_inj G X (a,x)) = letter_resp G a
  := eq_refl.

End LargeAlphabet.

(** The output can live above the alphabet. The action comparison
    also allows different sizes for elements and equality witnesses. *)

Section Levels.
Universes u e o p.
Constraint Set < u, u < e, e < o, o < p.
Context (A : SetC@{u u}) (Output : SetC@{o p})
  (D : Automaton A Output).

Example rewrite_run (w v : FreeMonoid A) (H : w ≈S v) (q : D)
  : run D w q ≈S run D v q.
Proof. rewrite H. reflexivity. Qed.

Context (M : Monoid@{u e e}) (C : Cat@{u o p p p}) (F : Fct B(M) C).

Example recover_action : ActionOfMapF (action_map F) ≅N F
  := action_roundtrip_iso F.

Example recover_equivariant (α : F ⇒ F)
  : EquivariantN (nat_equivariant α) ≈N α.
Proof. apply equivariant_ext. reflexivity. Qed.

End Levels.

(** Noncommuting updates distinguish the two conventions for reading
    words. Both state and observation must compute through the functors. *)

Definition one_bit
  := LastLetter (A := BoolS) false.
Definition two_bits
  := LastTwo (A := BoolS) false.
Definition bit
  := letter_resp BoolS.

Example empty_input : behavior_resp one_bit 1 = false := eq_refl.

Example read_forward
  : behavior_resp one_bit (bit false ⋅ bit true) = true
  := eq_refl.

Example read_backward
  : behavior_resp one_bit (bit true ⋅ bit false) = false
  := eq_refl.

Example shift_register
  : run two_bits (bit true ⋅ bit false) (false,true) = (true,false)
  := eq_refl.

Example project_register (w : FreeMonoid BoolS)
  : behavior_resp two_bits w ≈S behavior_resp one_bit w
  := last_two_behavior (A := BoolS) false w.

(** Compose in the theory itself. The second variable disappears
    and each occurrence of the first one produces two letters. *)

Import ListNotations.

Section WordExample.
Let x : Fin 2 := fin_first.
Let y : Fin 2 := fin_next fin_first.

Definition subst_xy
  : Hom[MonoidTheory] 2 2
  := arity_tuple WordMonad 2 (λ i, const[FinS 1]
      (match i with
       | inl _ => list_word (FinS 2) [x; y]
       | inr _ => 1
       end)).

Definition xyx
  : Hom[MonoidTheory] 2 1%nat
  := const[FinS 1] (term_word (FinS 2)
    (term_mul (term_var x) (term_mul (term_var y) (term_var x)))).

Example substitute_words
  : (xyx ∘ subst_xy) fin_first = list_word (FinS 2) [x; y; x; y]
  := eq_refl.
End WordExample.
