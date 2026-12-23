From Cats Require Import
  Cat.Core
  Cat.Section
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Extension
  DTT.Context.Section
  DTT.Sigma.

(* Independent Hom and equality orders, with independently ordered fibers. *)
Section Levels.
Universes o h p l a b c d v q.
Constraint Set < h.
Constraint h < p.
Constraint p < l.
Constraint l < a.
Constraint a < b.
Constraint b < c.
Constraint c < d.
Constraint d < v.
Constraint v < q.
Constraint q < o.
Context (C : Cat@{o h p l l}) (D : Cat@{o p h l l}).
Context (T : Fct (C^op) FamCat@{_ _ _ _ _ a c _ b d})
  (U : Fct (D^op) FamCat@{_ _ _ _ _ c a _ d b}).
Context (HC : HasContextExtension T) (KC : HasContextExtension U).
Local Existing Instance HC.
Local Existing Instance KC.
Context {Γ : C} {A S : Ty T Γ} {B : Ty T (Γ ▹[T] A)}
  (HS : is_sigma_type T A S B).
Context {Ξ : D} {X Z : Ty U Ξ} {Y : Ty U (Ξ ▹[U] X)}
  (KS : is_sigma_type U X Z Y).
Definition inverse_high := sigma_inverse_base T HS.
Definition inverse_low := sigma_inverse_base U KS.
Definition universal_high {Δ : C} (h : Hom Δ (Γ ▹[T] A))
    (b : Tm T Δ B[h]Ty[T]) := sigma_pair_universal T HS h b.
Definition universal_low {Δ : D} (h : Hom Δ (Ξ ▹[U] X))
    (b : Tm U Δ Y[h]Ty[U]) := sigma_pair_universal U KS h b.
Definition base_high {Δ : C} (h : Hom Δ (Γ ▹[T] A))
    (b : Tm T Δ B[h]Ty[T]) := sigma_pair_arrow_base T HS h b.
Definition base_low {Δ : D} (h : Hom Δ (Ξ ▹[U] X))
    (b : Tm U Δ Y[h]Ty[U]) := sigma_pair_arrow_base U KS h b.
Definition sub_high {Δ Θ : C} (h : Hom Δ (Γ ▹[T] A))
    (b : Tm T Δ B[h]Ty[T]) (τ : Hom Θ Δ) := sigma_pair_arrow_sub T HS h b τ.
Definition sub_low {Δ Θ : D} (h : Hom Δ (Ξ ▹[U] X))
    (b : Tm U Δ Y[h]Ty[U]) (τ : Hom Θ Δ) := sigma_pair_arrow_sub U KS h b τ.
Definition iso_high
  : LiftS@{_ _ v q} (Tm T Γ S) ≅[SetCat]
      LiftS@{_ _ v q} Sec(context_proj T A ∘ context_proj T B)
  := sigma_term_iso T HS.
Definition iso_low
  : LiftS@{_ _ q v} (Tm U Ξ Z) ≅[SetCat]
      LiftS@{_ _ q v} Sec(context_proj U X ∘ context_proj U Y)
  := sigma_term_iso U KS.
Definition eta_high (t : Tm T Γ S) := sigma_η T HS t.
Definition eta_low (t : Tm U Ξ Z) := sigma_η U KS t.
Definition beta_high (s : Sec(context_proj T A ∘ context_proj T B))
  := sigma_β T HS s.
Definition beta_low (s : Sec(context_proj U X ∘ context_proj U Y))
  := sigma_β U KS s.
Definition first_high (t : Tm T Γ S) := sigma_fst T HS t.
Definition first_low (t : Tm U Ξ Z) := sigma_fst U KS t.
Definition second_high (t : Tm T Γ S) := sigma_snd T HS t.
Definition second_low (t : Tm U Ξ Z) := sigma_snd U KS t.
Definition beta_first_high (a : Tm T Γ A)
    (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T]) := sigma_fst_β T HS a b.
Definition beta_first_low (a : Tm U Ξ X)
    (b : Tm U Ξ Y[(a^Sec[U, X]).1]Ty[U]) := sigma_fst_β U KS a b.
Definition coordinates_high (a : Tm T Γ A)
    (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T]) := sigma_coordinates_β T HS a b.
Definition coordinates_low (a : Tm U Ξ X)
    (b : Tm U Ξ Y[(a^Sec[U, X]).1]Ty[U]) := sigma_coordinates_β U KS a b.
Definition beta_second_high (a : Tm T Γ A)
    (b : Tm T Γ B[(a^Sec[T, A]).1]Ty[T]) := sigma_snd_β T HS a b.
Definition beta_second_low (a : Tm U Ξ X)
    (b : Tm U Ξ Y[(a^Sec[U, X]).1]Ty[U]) := sigma_snd_β U KS a b.
Definition pair_eta_high (t : Tm T Γ S) := sigma_pair_η T HS t.
Definition pair_eta_low (t : Tm U Ξ Z) := sigma_pair_η U KS t.
Definition reconstruct_high (t : Tm T Γ S) := sigma_reconstruct T HS t.
Definition reconstruct_low (t : Tm U Ξ Z) := sigma_reconstruct U KS t.
Example split_rewrite (t u : Tm T Γ S) (H : t ≈S u)
  : sigma_split_resp T HS t ≈S sigma_split_resp T HS u.
Proof. rewrite H. reflexivity. Qed.
Example join_rewrite (s t : Sec(context_proj U X ∘ context_proj U Y)) (H : s ≈S t)
  : sigma_join_resp U KS s ≈S sigma_join_resp U KS t.
Proof. rewrite H. reflexivity. Qed.
Example pair_rewrite (a : Tm T Γ A)
    (b c : Tm T Γ B[(a^Sec[T, A]).1]Ty[T]) (H : b ≈S c)
  : sigma_pair T HS a b ≈S sigma_pair T HS a c.
Proof. rewrite H. reflexivity. Qed.
Example fst_rewrite (t u : Tm T Γ S) (H : t ≈S u)
  : sigma_fst T HS t ≈S sigma_fst T HS u.
Proof. rewrite H. reflexivity. Qed.
End Levels.
