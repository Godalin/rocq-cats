From Cats.Logic.IPC Require Import Completeness Finite.
From Cats.Logic.Kripke Require Import Category.
From Cats.Data.Bool Require Import Group Order.

#[local]
Open Scope kripke_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.
#[local]
Open Scope list_scope.

(** The canonical model returns actual derivation trees. *)

Example reflect_truth
  : completeness (V := unit) (Γ := nil) (A := ⊤ᵢ)
      (λ H v, leq_top (⊤ : H)) = truth_i
  := eq_refl.

(** Two identical assumptions still have distinct positions. *)

Section Positions.
Context {V : Type} (A : Formula V) (d e : ⊢ᵢ A).

Definition choose (B : Formula V) (p : Hyp (A :: A :: nil) B)
  : ⊢ᵢ B.
Proof.
  destruct p as [h|[h|[]]]; destruct h; [exact d|exact e].
Defined.

Example first_position
  : substitute (Γ := A :: A :: nil) choose newest = d
  := eq_refl.

Example second_position
  : substitute (Γ := A :: A :: nil) choose (weaken newest) = e
  := eq_refl.

End Positions.

(** Large atom types and independent semantics universes. *)

Section Levels.
Universes u e r m o a.
Constraint Set < u, u < e, e < r, r < m, m < o, o < a.
Context {V : Type@{a}} {Γ : list (Formula V)} {A : Formula V}
  (d : Γ ⊢ᵢ A) (H : HeytingAlgebra@{u e r}) (v : V → H).

Example small_model
  : satisfies v Γ A
  := soundness v d.

Context (P : Preorder@{u e r})
  (w : V → UpperSet@{u e r m} P) (x : P).

Example many_atoms (h : ∀ B, Hyp Γ B → kripke w B x)
  : kripke w A x
  := kripke_deriv w d x h.

Example world_rewrite (y : P) (e : x ≈S y) (p : kripke w A y)
  : kripke w A x.
Proof. rewrite e. exact p. Qed.

Example small_atoms (v : V → UpperSet@{u e r Set} P)
    (p : ⊢ᵢ A)
  : kripke v A x
  := kripke_sound v p x.

Example large_opens
  : HasBasis (AlexSpace@{u e r m o} P)
  := AlexSpace_HasBasis P.

Example small_edges (R : P → P → Type@{Set})
    (h : Proper ([≈S] ==> [≈S] ==> iffT) R)
  : KripkeFrameCat
  := MakeKripkeFrame P {|access := R; access_proper := h|}.

End Levels.

Example bounded_rewrite {K L : KripkeFrame}
    (f g : BoundedMorphism K L) (e : @HomEq KripkeFrameCat K L f g)
    (x : K)
  : f x ≈S g x.
Proof. rewrite e. reflexivity. Qed.

(** The cover lists false before true. *)

#[local]
Instance bool_cover
  : HasFiniteCover BoolS.
Proof.
  refine
    {|finite_count := 2
    ; finite_enum := @MakeFunS_resp (FinS 2) BoolS
      {|resp_func i := Nat.eqb (@fin_rank 2 i) 1
      ; resp_proper := _
      |}
    ; finite_cover := _
    |}.
  intros [|].
  - exists (fin_next fin_first). reflexivity.
  - exists fin_first. reflexivity.
Defined.

(** A single edge goes from false to true. Neither endpoint
    has a self-loop. A failed box reports the other world. *)

Definition one_step
  : KripkeFrame
  := MakeKripkeFrame BoolS
    {|access (x y : BoolS) :=
        if x then Empty_set else if y then unit else Empty_set
    ; access_proper := _
    |}.

Definition step_dec (x y : one_step)
  : Decision (access x y).
Proof.
  destruct x, y; try (left; exact tt); right; intros [].
Defined.

Definition nowhere (_ : one_step)
  : Type
  := Empty_set.

Definition counterexample (x : one_step)
  := @box_or_counterexample one_step bool_cover step_dec nowhere
    (λ _ _ _, reflexivity Empty_set) (λ _, inr (λ p, p)) x.

Example first_bad_successor
  : match counterexample false with
    | inl _ => false
    | inr w => w.1
    end = true
  := eq_refl.

Example no_successors
  : match counterexample true with
    | inl _ => true
    | inr _ => false
    end = true
  := eq_refl.

(** A valuation may lose truth along an edge. The converse
    diamond from true should find its predecessor, false. *)

Definition falling
  : KripkeModel unit
  := KripkeModelOfKripkeFrame unit one_step
    {|holds _ (x : BoolS) := if x then Empty_set else unit
    ; holds_proper := _
    |}.

Example no_persistence
  : ¬ is_upper (@access falling _) (@holds unit falling _ tt).
Proof. intro h. exact (h false true tt tt). Qed.

Definition back_dec (x y : ConverseFrame falling)
  : Decision (access x y)
  := step_dec y x.

Example predecessor
  : match diamond_decision back_dec (@holds unit falling _ tt)
      (λ y, step_dec y true) true with
    | inl w => w.1
    | inr _ => true
    end = false
  := eq_refl.

(** On the reflexive chain, the single atom first holds at
    true. Reduction must inspect the successor for negation. *)

Definition chain_dec (x y : BoolPoset)
  : Decision (x ≤ y).
Proof.
  destruct x, y; try (left; exact tt). right. intros [].
Defined.

Definition chain_val (_ : unit)
  : UpperSet BoolPoset
  := PrincipalUpper (P := BoolPoset) true.

Definition check_chain (A : Formula unit) (x : BoolPoset)
  := match kripke_decision chain_dec chain_val
      (λ _ y, chain_dec true y) A x with
     | inl _ => true
     | inr _ => false
     end.

Example excluded_middle_at_root
  : check_chain (atom tt ∨ᵢ ¬ᵢ atom tt) false = false
  := eq_refl.

Example excluded_middle_at_leaf
  : check_chain (atom tt ∨ᵢ ¬ᵢ atom tt) true = true
  := eq_refl.

Example double_negation_at_root
  : check_chain (¬ᵢ ¬ᵢ atom tt) false = true
  := eq_refl.

(** Searching the entire chain must return its root. *)

Example counterexample_world
  : match kripke_check chain_dec chain_val
      (λ _ y, chain_dec true y) (atom tt ∨ᵢ ¬ᵢ atom tt) with
    | inl _ => true
    | inr c => c.1
    end = false
  := eq_refl.
