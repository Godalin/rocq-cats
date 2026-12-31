From Cats Require Export
  STLC.Relative.Algorithm.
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

(** * Gluing Raw Values to the Quotient

    Compare a term modulo beta/eta with a value over raw
    substitution worlds. At an atom the tree in the raw
    component must also be neutral. The relation only needs
    stability under renaming, since a substitution can
    introduce a redex into a neutral term. *)

(** * 将原始值与商语法粘合

    比较 βη 意义下的项和原始代换世界上的值。
    在原子处还要求原始分量是中性树。代换可在中性项内产生红式，
    所以关系只要求沿重命名稳定。 *)

Section Relation.
Universes b e.
Context {B : Type@{b}}.

Fixpoint Glued (A : Ty B)
  : ∀ Γ, Tm Γ A → raw_values A Γ → Type.
Proof.
  destruct A as [x| |X Y|X Y]; intros Γ t v.
  - exact (∃ n : Ne Γ (ty_base x),
      v = embed_ne n ∧ TmEq@{b e _} t (embed_ne n)).
  - exact unit.
  - exact (Glued X Γ (π₁ t) (fst v) ∧ Glued Y Γ (π₂ t) (snd v)).
  - exact (∀ (Δ : Ctx B) (ρ : Ren Δ Γ)
        (u : Tm Δ X) (a : raw_values X Δ),
      Glued X Δ u a → Glued Y Δ (t⟨ρ⟩ · u) (v Δ (RenSub ρ) a)).
Defined.

Lemma glued_eq (A : Ty B)
  : ∀ Γ (t u : Tm Γ A) v,
      TmEq@{b e _} t u → Glued A Γ t v → Glued A Γ u v.
Proof.
  induction A as [x| |X p Y q|X p Y q]; intros Γ t u v h k.
  - destruct k as [n [r s]]. exists n.
    split; [exact r |exact (tm_eq_trans (tm_eq_sym h) s)].
  - exact tt.
  - split.
    + exact (p Γ _ _ _ (tm_eq_fst h) (fst k)).
    + exact (q Γ _ _ _ (tm_eq_snd h) (snd k)).
  - intros Δ ρ w a r.
    exact (q Δ _ _ _ (tm_eq_app (tm_eq_rename h Δ ρ)
      (tm_eq_refl w)) (k Δ ρ w a r)).
Qed.

Lemma glued_values (A : Ty B)
  : ∀ Γ (t : Tm Γ A) (v w : raw_values A Γ),
      v ≈S w → Glued A Γ t v → Glued A Γ t w.
Proof.
  induction A as [x| |X p Y q|X p Y q]; intros Γ t v w h k.
  - destruct h. exact k.
  - exact tt.
  - destruct v, w. destruct h as [h1 h2]. split.
    + exact (p Γ _ _ _ h1 (fst k)).
    + exact (q Γ _ _ _ h2 (snd k)).
  - intros Δ ρ u a r.
    exact (q Δ _ _ _ (h Δ (RenSub ρ) a) (k Δ ρ u a r)).
Qed.

Lemma glued_rename (A : Ty B)
  : ∀ Γ Δ (ρ : Ren Δ Γ) (t : Tm Γ A) v,
      Glued A Γ t v →
      Glued A Δ t⟨ρ⟩ (fmap (raw_values A) (RenSub ρ) v).
Proof.
  induction A as [x| |X p Y q|X p Y q]; intros Γ Δ ρ t v k.
  - destruct k as [n [r s]]. exists (rename_ne n ρ).
    change (v[RenSub ρ] = embed_ne (rename_ne n ρ)
      ∧ TmEq t⟨ρ⟩ (embed_ne (rename_ne n ρ))).
    rewrite r, subst_ren, embed_rename_ne.
    split; [reflexivity |apply tm_eq_rename; exact s].
  - exact tt.
  - split.
    + exact (p Γ Δ ρ _ _ (fst k)).
    + exact (q Γ Δ ρ _ _ (snd k)).
  - intros Θ τ u a r.
    change (Glued Y Θ (t⟨ρ⟩⟨τ⟩ · u)
      (v Θ (RenSub (ren_comp ρ τ)) a)).
    rewrite rename_comp. exact (k Θ (ren_comp ρ τ) u a r).
Qed.

(** Quotation gives both a normal tree and a derivation.
    Reflection feeds a neutral head only quoted arguments. *)

(** 引用同时给出正规树和推导。反映只给中性头传入引用后的参数。 *)

Lemma glued_comparison (A : Ty B)
  : (∀ Γ (t : Tm Γ A) v, Glued A Γ t v →
       ∃ n : Nf Γ A, raw_quote A Γ v = embed_nf n
         ∧ TmEq@{b e _} t (embed_nf n))
    ∧ (∀ Γ (n : Ne Γ A),
        Glued A Γ (embed_ne n) (raw_reflect A Γ (embed_ne n))).
Proof.
  induction A as [x| |X [qx ux] Y [qy uy]|X [qx ux] Y [qy uy]];
    split.
  - intros Γ t v [n h]. exists (nf_base n). exact h.
  - intros Γ n. exists n. split; [reflexivity |apply tm_eq_refl].
  - intros Γ t v h. exists nf_unit.
    split; [reflexivity |apply tm_eq_unit_η].
  - intros Γ n. exact tt.
  - intros Γ t v [h k].
    destruct (qx Γ _ _ h) as [n [p r]].
    destruct (qy Γ _ _ k) as [m [s u]].
    exists (nf_pair n m). split.
    + exact (f_equal2 tm_pair p s).
    + exact (tm_eq_trans (tm_eq_sym (tm_eq_product_η t))
        (tm_eq_pair r u)).
  - intros Γ n. split.
    + exact (ux Γ (ne_fst n)).
    + exact (uy Γ (ne_snd n)).
  - intros Γ t v h.
    destruct (qy _ _ _ (h (Γ ▻ X) wkRen _ _
      (ux _ (ne_var 𝟘)))) as [n [p r]].
    exists (nf_lam n). split.
    + exact (f_equal tm_lam p).
    + exact (tm_eq_trans (tm_eq_sym (tm_eq_function_η t))
        (tm_eq_lam r)).
  - intros Γ n Δ ρ u a h.
    destruct (qx Δ u a h) as [m [p r]].
    change (Glued Y Δ ((embed_ne n)⟨ρ⟩ · u)
      (raw_reflect Y Δ ((embed_ne n)[RenSub ρ] · raw_quote X Δ a))).
    rewrite p, subst_ren, <- embed_rename_ne.
    exact (glued_eq Y Δ _ _ _ (tm_eq_app (tm_eq_refl _)
      (tm_eq_sym r)) (uy Δ (ne_app (rename_ne n ρ) m))).
Defined.

End Relation.
