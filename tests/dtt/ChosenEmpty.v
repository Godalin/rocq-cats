From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Initial
  DTT.Empty.

(* Both native Hom orders and both fiber equality orders remain available. *)
Section Levels.
Universes o h p l a b c d.
Constraint Set < h.
Constraint h < p.
Constraint p < l.
Constraint l < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < o.
Context (C : Cat@{o h p l l}) (D : Cat@{o p h l l}).
Context (T : Fct (C^op) FamCat@{_ _ _ _ _ a c _ b d})
  (U : Fct (D^op) FamCat@{_ _ _ _ _ c a _ d b}).
Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.

Definition candidate_conversion_high {Γ : C} {A B : Ty T Γ}
    (e : A ≈S B) (H : is_empty_type T A) := empty_type_conv T e H.
Definition candidate_conversion_low {Γ : D} {A B : Ty U Γ}
    (e : A ≈S B) (H : is_empty_type U A) := empty_type_conv U e H.
Fail Definition no_automatic_empty : HasEmptyType T := ltac:(typeclasses eauto).
Context (HE : HasEmptyType T) (KE : HasEmptyType U).
Local Existing Instance HE.
Local Existing Instance KE.
Definition selected_sub_high {Γ Δ : C} (σ : Hom Δ Γ)
  := chosen_empty_type_sub T σ.
Definition selected_sub_low {Γ Δ : D} (σ : Hom Δ Γ)
  := chosen_empty_type_sub U σ.
Definition elimination_high (Γ : C) (B : Ty T (Γ ▹[T] EmptyTy T Γ))
  := chosen_empty_elim T Γ B.
Definition elimination_low (Γ : D) (B : Ty U (Γ ▹[U] EmptyTy U Γ))
  := chosen_empty_elim U Γ B.
Definition map_high {Γ Δ : C} (σ : Hom Δ Γ) := empty_context_map T σ.
Definition map_low {Γ Δ : D} (σ : Hom Δ Γ) := empty_context_map U σ.
Definition projection_high {Γ Δ : C} (σ : Hom Δ Γ) := empty_context_map_proj T σ.
Definition projection_low {Γ Δ : D} (σ : Hom Δ Γ) := empty_context_map_proj U σ.
Definition identity_high (Γ : C) := empty_context_map_id T Γ.
Definition identity_low (Γ : D) := empty_context_map_id U Γ.
Definition composition_high {Γ Δ Θ : C} (σ : Hom Δ Γ) (τ : Hom Θ Δ)
  := empty_context_map_comp T σ τ.
Definition composition_low {Γ Δ Θ : D} (σ : Hom Δ Γ) (τ : Hom Θ Δ)
  := empty_context_map_comp U σ τ.
Definition elim_sub_high {Γ Δ : C} (σ : Hom Δ Γ)
    (B : Ty T (Γ ▹[T] EmptyTy T Γ)) := chosen_empty_elim_sub T σ B.
Definition elim_sub_low {Γ Δ : D} (σ : Hom Δ Γ)
    (B : Ty U (Γ ▹[U] EmptyTy U Γ)) := chosen_empty_elim_sub U σ B.
Definition rewrite_high {Γ Δ : C} (σ τ : Hom Δ Γ) (H : σ ≈ τ)
  : empty_context_map T σ ≈ empty_context_map T τ.
Proof. rewrite H. reflexivity. Qed.
Definition rewrite_low {Γ Δ : D} (σ τ : Hom Δ Γ) (H : σ ≈ τ)
  : empty_context_map U σ ≈ empty_context_map U τ.
Proof. rewrite H. reflexivity. Qed.
Definition functor_high : Fct C C := EmptyContextF T.
Definition functor_low : Fct D D := EmptyContextF U.
End Levels.
