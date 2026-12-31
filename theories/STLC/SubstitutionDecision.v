From Cats Require Export
  STLC.Normalization.

#[local]
Open Scope stlc_var_scope.

(** * Equality of Simultaneous Substitutions

    Compare the long forms at every variable position. *)

(** * 同时代换的相等

    在每个变量位置比较长正规形。 *)

Section Decisions.
Universes b e.
Context {B : Type@{b}} {Γ : Ctx B}.

Definition sub_tm_eq_nf {Δ : Ctx B} (σ τ : Sub Γ Δ)
  : SubTmEq@{b e _} σ τ ↔ ∀ X x, nf (σ X x) = nf (τ X x)
  := (λ h X x, nf_tm_eq (h X x),
      λ h X x, nf_eq_tm_eq _ _ (h X x)).

Context (d : ∀ x y : B, Decision (x = y)).

Definition sub_tm_eq_decision {Δ : Ctx B}
  : ∀ σ τ : Sub Γ Δ, Decision (SubTmEq@{b e _} σ τ).
Proof.
  induction Δ as [|Δ i X]; intros σ τ.
  - left. intros U x. destruct x.
  - destruct (tm_eq_decision d (σ X 𝟘) (τ X 𝟘))
      as [u|n].
    + destruct (i (λ U x, σ U (↑v x)) (λ U x, τ U (↑v x)))
        as [v|n].
      * left. intros U x. destruct x as [x|x].
        -- exact (v U x).
        -- destruct x. exact u.
      * right. exact (λ h, n (λ U x, h U (↑v x))).
    + right. exact (λ h, n (h X 𝟘)).
Defined.

End Decisions.
