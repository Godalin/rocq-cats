From Cats Require Import
  Cat.Core Cat.Morphism Cat.Pullback
  Topos.Core Topos.Sub Topos.Conjunction Topos.PredicateOrder
  Topos.Exists Topos.ImageStability Topos.PredicateDescent.

(** The kernel vertex is supplied independently of the chosen pullbacks. *)

Section Kernel.
Context (C : Topos) {A B K : C} {e : Hom A B} {u v : Hom K A}
  (H : is_pullback e e K u v) (E : is_epi e)
  (q r : Hom A Ω) (Q : q ∘ u ≈ q ∘ v) (R : r ∘ u ≈ r ∘ v).

Definition retained_factors := predicate_descent_factors H q Q.

Example retained_intro
  : snd retained_factors = predicate_exists_intro e q := eq_refl.

Example descend_beta : (∃Ω[e] q) ∘ e ≈ q.
Proof. exact (predicate_descent_beta H q Q). Qed.

Example descend_unique (s : Hom B Ω) (S : s ∘ e ≈ q)
  : s ≈ ∃Ω[e] q.
Proof. exact (predicate_descent_unique H E q Q s S). Qed.

Example descend_meet
  : ∃Ω[e] (q ∧Ω r) ≈ (∃Ω[e] q) ∧Ω (∃Ω[e] r).
Proof. exact (predicate_descent_conjunction H E q r Q R). Qed.

Example descend_rewrite {Z : C} (a b : Hom Z A) (F : a ≈ b)
  : ((∃Ω[e] q) ∘ e) ∘ a ≈ q ∘ b.
Proof. rewrite (predicate_descent_beta H q Q), F. reflexivity. Qed.
End Kernel.

(** Pullback-stable epis give actual existential retractions. *)

Example base_changed_retraction (C : Topos) {A B Z P : C}
    {e : Hom A B} {k : Hom Z B} {u : Hom P A} {v : Hom P Z}
    (H : is_pullback e k P u v) (E : is_epi e) (q : Hom Z Ω)
  : ∃Ω[v] (q ∘ v) ≈ q.
Proof. exact (exists_epi_substitution v (topos_pullback_epi H E) q). Qed.

(** Any predicate on a monomorphism's domain is invariant: no epi premise. *)

Example mono_domain_recovery (C : Topos) {A B K : C} (m : A ↣ B)
    {u v : Hom K A} (H : is_pullback m m K u v) (q : Hom A Ω)
  : (∃Ω[m] q) ∘ m ≈ q.
Proof.
  apply (predicate_descent_beta H).
  assert (F : u ≈ v) by (apply (@mor_mono C A B m K); exact (fst H)).
  rewrite F. reflexivity.
Qed.
