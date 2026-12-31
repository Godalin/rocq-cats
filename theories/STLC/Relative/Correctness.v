From Cats Require Export
  STLC.Relative.Gluing.
From Cats Require Import
  STLC.Normal.Core
  Cat.Core
  Cat.CCC.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Presheaf.Core
  Cat.Presheaf.Kripke
  Cat.Presheaf.Exponential.
From Cats.Set Require Import
  Category.Core
  Category.Hom.

#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_sub_scope.
#[local]
Open Scope stlc_ctx_scope.
#[local]
Open Scope stlc_var_scope.
#[local]
Open Scope stlc_ren_scope.

(** * Correctness of the Relative Computation

    Evaluate an open term in a generalized element of any
    parameter presheaf. The binder reindexes that element
    along a renaming and pairs it with a related argument. *)

(** * 相对计算的正确性

    在任意参数预层的广义元素处求值开放项。在绑定处，
    沿重命名重索引该元素，再与相关参数配对。 *)

Section Fundamental.
Universes b e.
Context {B : Type@{b}}.
Let W := RawCtxCat B : Cat@{b b b b b}.
Let C := Psh_CCC@{b b b b b _ _ _ _ _} W.
Let R (A : Ty B) : C := RawTmPsh A.
Let I (x : B) := R (ty_base x).
Let H : HasRawConnectives (C := C) R := RawConnectives B.
#[local]
Existing Instance H.

Let GluedAt := @Glued@{b e _ _ _ _ _ _ _ _ _} B.

Definition GluedEnv {Γ Δ} {Z : C}
    (σ : Sub Δ Γ) (ρ : Env I Z Γ) (z : Z Δ)
  := ∀ A x, GluedAt A Δ (σ A x) (ρ A x Δ z).

Lemma glued_lift {Γ Δ Θ A} {Z : C}
    (σ : Sub Δ Γ) (ρ : Env I Z Γ) (z : Z Δ)
    (h : GluedEnv σ ρ z) (τ : Ren Θ Δ) (u : Tm Θ A)
    (a : raw_values A Θ) (r : GluedAt A Θ u a)
  : GluedEnv ((λ V x, (σ V x)⟨τ⟩) ▻Sub u)
      (env_lift I ρ) (fmap Z (RenSub τ) z, a).
Proof.
  intros V [x|x].
  - refine (glued_values V Θ _ _ _ _
      (glued_rename V Δ Θ τ _ _ (h V x))).
    symmetry. exact (nat_naturality (ρ V x) (RenSub τ) z).
  - destruct x. exact r.
Qed.

Lemma glued_eval {Γ A} (t : @Tm B Γ A)
  : ∀ (Δ : Ctx B) (σ : Sub Δ Γ) (Z : C)
      (ρ : Env I Z Γ) (z : Z Δ),
      GluedEnv σ ρ z →
      GluedAt A Δ t[σ] (tm_eval I t ρ Δ z).
Proof.
  induction t as [Γ A x|Γ|Γ A U t p u q|Γ A U t p|Γ A U t p|
    Γ A U t p|Γ A U t p u q]; intros Δ σ Z ρ z h.
  - exact (h A x).
  - exact tt.
  - split.
    + exact (glued_eq A Δ _ _ _ (tm_eq_sym (tm_eq_product_β1 _ _))
        (p Δ σ Z ρ z h)).
    + exact (glued_eq U Δ _ _ _ (tm_eq_sym (tm_eq_product_β2 _ _))
        (q Δ σ Z ρ z h)).
  - exact (fst (p Δ σ Z ρ z h)).
  - exact (snd (p Δ σ Z ρ z h)).
  - intros Θ τ u a r.
    refine (glued_eq U Θ _ _ _ _
      (p Θ _ _ _ _ (glued_lift σ ρ z h τ u a r))).
    apply tm_eq_sym.
    refine (tm_eq_trans (tm_eq_function_β _ _) _).
    apply tm_eq_of_eq. apply subst_lift_rename_single.
  - pose proof (p Δ σ Z ρ z h Δ idRen u[σ]
      (tm_eval I u ρ Δ z) (q Δ σ Z ρ z h)) as a.
    rewrite rename_id in a. exact a.
Qed.

Let u := RelativeReflectN (C := C) R (RawTuples B).

Lemma glued_identity (Γ : Ctx B)
  : GluedEnv idSub (ctx_env I Γ) (u Γ Γ idSub).
Proof.
  intros A x. eapply glued_values.
  - symmetry. exact (tuple_canonical (RawTuples B)
      (SemanticTuples I) (raw_reflect) Γ A x Γ idSub).
  - exact (snd (glued_comparison A) Γ (ne_var x)).
Qed.

Lemma glued_term {Γ A} (t : @Tm B Γ A)
  : GluedAt A Γ t (raw_eval t).
Proof.
  refine (glued_eq A Γ _ t _ (tm_eq_of_eq (subst_id t)) _).
  exact (glued_eval t Γ _ _ _ _ (glued_identity Γ)).
Qed.

Theorem relative_correct {Γ A} (t : @Tm B Γ A)
  : ∃ n : Nf Γ A, relative_nf t = embed_nf n
      ∧ TmEq@{b e _} t (embed_nf n).
Proof.
  apply (fst (glued_comparison A)).
  exact (glued_term t).
Defined.

Definition relative_nf_sound {Γ A} (t : @Tm B Γ A)
  : TmEq@{b e _} t (relative_nf t).
Proof.
  destruct (relative_correct t) as [n [p h]]. rewrite p. exact h.
Defined.

Definition relative_nf_sub_sound {Γ Δ : Ctx B} (σ : Sub Γ Δ)
  : SubTmEq@{b e _} σ (relative_nf_sub σ).
Proof.
  intros A x. rewrite relative_nf_component. apply relative_nf_sound.
Defined.

End Fundamental.
