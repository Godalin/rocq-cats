From Cats.Logic.IPC Require Import Disjunction.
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
#[local]
Open Scope logic_scope.

(** The canonical model returns actual derivation trees. *)

Example reflect_truth
  : completeness (V := unit) (Γ := nil) (A := ⊤ᵢ)
      (λ H v, leq_top (⊤ : H)) = truth_i
  := eq_refl.

Example reflect_filter_truth
  : heyting_complete (V := unit) nil ⊤ᵢ
      (heyting_sound nil ⊤ᵢ truth_i) = truth_i
  := eq_refl.

(** Both translations must compose at a common universe.
    Fixing the point filter at Set would prevent this. *)

Section Comparison.
Universe a.
Constraint Set < a.
Context {V : Type@{a}}.
Let C := SemanticsCat (Formula V).
Let K : C := KripkeSemantics V.
Let T : C := TopSemantics V.
Let H : C := HeytingSemantics V.
Let f : Hom[C] K T := KripkeToTop V.
Let g : Hom[C] T H := TopToHeyting V.

Example reverse_composite
  : consequence H ⊑ₗ consequence K
  := fmap (ConsequenceF (Formula V)) (X := H) (Y := K) (g ∘ f).

End Comparison.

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

(* Structural rules must preserve occurrence choices by reduction. *)

Let one : (A :: nil) ⊢ᵢ A := newest.
Let older : (A :: A :: nil) ⊢ᵢ A := weaken one.

Example swap_positions
  : substitute choose (exchange older) = d
  := eq_refl.

Example contract_positions
  : contract older = one
  := eq_refl.

Example cut_first_position
  : cut_head d one = d
  := eq_refl.

Example cut_separate_positions
  : cut_append one older = older
  := eq_refl.

End Positions.

(* Renaming alone must not authorize cutting. The sort of
   evidence may lie strictly above the sort of formulas. *)

Section Structural.
Universes b p.
Constraint Set < b, b < p.
Context {F : Type@{b}} (D : Consequence@{b p} F)
  `{!HasHypothesis D} `{!HasRenaming D}
  {Γ Δ : list F} {A B : F} (d : D Γ A) (q : D (A :: Δ) B).

Fail Definition premature_cut
  : D (Γ ++ Δ) B
  := cut_append d q.

Context `{!HasSubstitution D}.

Example two_contexts
  : D (Γ ++ Δ) B
  := cut_append d q.

End Structural.

(* Semantic renaming is obtained from substitution. *)

Section SemanticPositions.
Context {F : Type} (S : Semantics F) (A : F).

Let second : (A :: A :: nil) ⊨[S] A := weaken newest.

Example semantic_position (m : S) (h : models_all S m (A :: A :: nil))
  : second m h = h A (inr (inl here))
  := eq_refl.

End SemanticPositions.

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

(** Membership of atoms may be smaller than accessibility,
    even when translating through all three semantics. *)

Example translated_small_atoms (v : V → UpperSet@{u e r Set} P)
  : HeytingSemantics V
  := TopToHeyting V (KripkeToTop V (WorldToKripke v x)).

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

(** The root satisfies double negation but not the atom.
    Translating the actual witness retains the failing point. *)

Definition check_dne
  := kripke_sequent_check chain_dec chain_val
    (λ _ y, chain_dec true y) ((¬ᵢ ¬ᵢ atom tt) :: nil) (atom tt).

Example dne_root
  : match check_dne with
    | inl _ => true
    | inr c => c.1
    end = false
  := eq_refl.

Example dne_countermodel
  : ∃ m, is_countermodel (HeytingSemantics unit) m
      ((¬ᵢ ¬ᵢ atom tt) :: nil) (atom tt).
Proof.
  assert (found :
    match check_dne with inl _ => Empty_set | inr _ => unit end).
  { exact tt. }
  destruct check_dne as [h|[x c]].
  - destruct found.
  - eexists. exact (translate_countermodel (TopToHeyting unit)
      (translate_countermodel (KripkeToTop unit)
        (translate_countermodel (WorldToKripke chain_val) c))).
Defined.

(** All comparisons should work for large atom types. The
    decision concerns only syntax, not arbitrary models. *)

Section Completeness.
Universe a.
Constraint Set < a.
Context {V : Type@{a}} (d : ∀ x y : V, Decision (x = y)).
Let E := ConsequencePoset (Formula V).

Example finite_and_all
  : (consequence (FiniteKripkeSemantics V) : E) ≈S
    consequence (KripkeSemantics V)
  := adequate_equiv finite_kripke_sound (finite_kripke_complete d)
    kripke_semantics_sound (kripke_complete d).

Example worlds_and_spaces
  : (consequence (KripkeSemantics V) : E) ≈S
    consequence (TopSemantics V)
  := adequate_equiv kripke_semantics_sound (kripke_complete d)
    topological_sound (topological_complete d).

Example spaces_and_algebras
  : (consequence (TopSemantics V) : E) ≈S
    consequence (HeytingSemantics V)
  := adequate_equiv topological_sound (topological_complete d)
    heyting_sound heyting_complete.

End Completeness.

(** Execute both branches. Recheck the generated valuation
    without using the truth lemma or the refutation witness. *)

Section Search.
Let p := atom true.
Let q := atom false.

Definition atom_eq (x y : bool)
  : Decision (x = y).
Proof. apply decision_of_sumbool. decide equality. Defined.

Definition found_proof (A : Formula bool)
  := match proof_or_countermodel atom_eq nil A with
     | inl _ => true
     | inr _ => false
     end.

Definition rechecked (Γ : list (Formula bool)) (A : Formula bool)
  := match proof_or_countermodel atom_eq Γ A with
     | inl _ => false
     | inr c =>
         match label_check atom_eq c.1 Γ A with
         | inl _ => false
         | inr _ => true
         end
     end.

Example disjunction_elimination
  : found_proof ((p ∨ᵢ q) ⇒ᵢ (q ∨ᵢ p)) = true.
Proof. vm_compute. reflexivity. Qed.

Example apply_implication
  : found_proof (((p ⇒ᵢ q) ∧ᵢ p) ⇒ᵢ q) = true.
Proof. vm_compute. reflexivity. Qed.

Example refute_dne
  : rechecked ((¬ᵢ ¬ᵢ p) :: nil) p = true.
Proof. vm_compute. reflexivity. Qed.

(** Neither implication holds at the root. Witnesses for
    the two failures must be incomparable. *)

Example refute_linearity
  : rechecked nil ((p ⇒ᵢ q) ∨ᵢ (q ⇒ᵢ p)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Extract an actual right proof when the first alternative
    has a countermodel. *)

Example select_disjunct
  : match disjunction_property atom_eq
      (A := p) (B := ⊤ᵢ) (or_r truth_i) with
    | inl _ => false
    | inr _ => true
    end = true.
Proof. vm_compute. reflexivity. Qed.

End Search.
