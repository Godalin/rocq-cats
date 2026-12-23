From Cats Require Import
  Cat.Core
  Cat.Pullback.
From Cats.Set.Category Require Import Core.
From Cats.Set Require Import Constant.

(* Both native Hom orders; the law bound stays separate. *)
Section Strict.
Universes o h e l.
Constraint Set < h.
Constraint h < e.
Constraint e < l.
Constraint l < o.
Context (C : Cat@{o h e l l}) (D : Cat@{o e h l l}).
Definition swap_high := @pullback_swap C.
Definition swap_low := @pullback_swap D.
End Strict.

(* The exact vertical outer square required by double display reindexing.
   No second public pasting interface is introduced. *)
Section Vertical.
Context {C : Cat} {X Y Z E P Q : C}
  {f : Hom X Z} {g : Hom Y Z} {h : Hom E Y}
  {p1 : Hom P X} {p2 : Hom P Y} {q1 : Hom Q P} {q2 : Hom Q E}
  (HP : is_pullback f g P p1 p2) (HQ : is_pullback p2 h Q q1 q2).
Definition vertical_consumer : is_pullback f (g ∘ h) Q (p1 ∘ q1) q2
  := pullback_swap (pullback_comp (pullback_swap HP) (pullback_swap HQ)).
Example original_commutativity : f ∘ (p1 ∘ q1) ≈ (g ∘ h) ∘ q2.
Proof. exact (fst vertical_consumer). Qed.
End Vertical.

(* Mediators inspect Type-valued cone witnesses. *)
Program Definition N : SetC := MakeSetC nat {|set_equiv _ _ := bool|}.
Next Obligation. split; red; intros; exact false. Defined.
Definition I : N →r N := id_resp.
Definition candidate : is_pullback (C := SetCat) I I N I I.
Proof.
  split; [intros x; exact true |].
  intros Q a b H.
  assert (m : Q →r N).
  { refine (MakeFunS_resp
    {|resp_func := (λ x : Q, (if H x then 17 else 29) : N); resp_proper := _|}).
    intros x y p. exact true. }
  exists m.
  refine {|this := (λ x, false, λ x, true)
          ; that := λ k K x, false|}.
Defined.
Definition cone (b : bool) : (I ∘r I) ≈f (I ∘r I) := λ x, b.
Example original_selected : (snd candidate N I I (cone true)).1 0 = 17.
Proof. reflexivity. Qed.
Example exchanged_selected : (snd (pullback_swap candidate) N I I (cone true)).1 0 = 29.
Proof. reflexivity. Qed.
Example retained_mediator (H : (I ∘r I) ≈f (I ∘r I))
  : (snd (pullback_swap candidate) N I I H).1 = (snd candidate N I I (symmetry H)).1.
Proof. reflexivity. Qed.
Example exchanged_first : fst (this (snd (pullback_swap candidate) N I I (cone true)).2) 0 = true.
Proof. reflexivity. Qed.
Example exchanged_second : snd (this (snd (pullback_swap candidate) N I I (cone true)).2) 0 = false.
Proof. reflexivity. Qed.
Example double_swap_not_native :
    (snd (pullback_swap (pullback_swap candidate)) N I I (cone true)).1 0 = 29.
Proof. reflexivity. Qed.

Section VerticalLevels.
Universes o h e l.
Constraint Set < h.
Constraint h < e.
Constraint e < l.
Constraint l < o.
Context (C : Cat@{o h e l l}) (D : Cat@{o e h l l}).
Definition vertical_high := @vertical_consumer C.
Definition vertical_low := @vertical_consumer D.
End VerticalLevels.

From Cats Require Import Cat.Functor.Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback.
Section ActualDoubleDisplay.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ : C} (σ : Hom Δ Γ) (A : Ty T Γ) (B : Ty T (Γ ▹[T] A)).
Definition actual_double_display
  : is_pullback σ (context_proj T A ∘ context_proj T B)
      (Δ ▹[T] A[σ]Ty[T] ▹[T] B[σ^+[T, A]]Ty[T])
      (context_proj T A[σ]Ty[T] ∘ context_proj T B[σ^+[T, A]]Ty[T])
      ((σ^+[T, A])^+[T, B])
  := vertical_consumer (context_lift_pullback T σ A)
      (context_lift_pullback T σ^+[T, A] B).
End ActualDoubleDisplay.

(* All projections read the supplied abstract candidate; these formulas also
   hold when its mediator and cone witnesses are opaque inputs. *)
Section Retained.
Context {C : Cat} {X Y Z P R : C}
  {f : Hom X Z} {g : Hom Y Z} {p1 : Hom P X} {p2 : Hom P Y}
  (HP : is_pullback f g P p1 p2)
  (a : Hom R Y) (b : Hom R X) (H : g ∘ a ≈ f ∘ b).
Example abstract_mediator
  : (snd (pullback_swap HP) R a b H).1 = (snd HP R b a (symmetry H)).1.
Proof. reflexivity. Qed.
Example abstract_first_law
  : fst (this (snd (pullback_swap HP) R a b H).2)
      = snd (this (snd HP R b a (symmetry H)).2).
Proof. reflexivity. Qed.
Example abstract_second_law
  : snd (this (snd (pullback_swap HP) R a b H).2)
      = fst (this (snd HP R b a (symmetry H)).2).
Proof. reflexivity. Qed.
Example abstract_uniqueness (k : Hom R P) (K1 : p2 ∘ k ≈ a) (K2 : p1 ∘ k ≈ b)
  : that (snd (pullback_swap HP) R a b H).2 k (K1, K2)
      = that (snd HP R b a (symmetry H)).2 k (K2, K1).
Proof. reflexivity. Qed.
End Retained.
Fail Definition wrong_selected
  : (snd (pullback_swap candidate) N I I (cone true)).1 0 = 17 := eq_refl.

Example vertical_selected
  : (snd (vertical_consumer candidate candidate) N I I (cone true)).1 0 = 29.
Proof. reflexivity. Qed.

Section DoubleDisplayLevels.
Universes o h e l a b c d.
Constraint Set < h.
Constraint h < e.
Constraint e < l.
Constraint l < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < o.
Context (C : Cat@{o h e l l}) (D : Cat@{o e h l l})
  (T : Fct (C^op) FamCat@{_ _ _ _ _ a c _ b d})
  (U : Fct (D^op) FamCat@{_ _ _ _ _ c a _ d b})
  (HC : HasContextExtension T) (KC : HasContextExtension U).
Definition display_high := @actual_double_display C T HC.
Definition display_low := @actual_double_display D U KC.
End DoubleDisplayLevels.
