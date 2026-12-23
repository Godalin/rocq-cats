From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism
  Cat.Pullback.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat.
From Cats Require Import
  DTT.CwF
  DTT.Context.Pullback.

(** * Invertible Substitution Lifts

    Fix chosen context extensions and an invertible base substitution.
    Existing pullback transport and uniqueness prove that the original display
    lift is invertible, without global pullback choices or a terminal context. *)

(** * 可逆的替换提升

    固定选定上下文扩张及可逆基底替换。已有拉回运输与唯一性证明原展示提升可逆，
    无需全局拉回选择或终上下文。 *)

Section InvertibleLifts.
Context {C : Cat} (T : Fct (C^op) FamCat) `{HC : !HasContextExtension T}
  {Γ Δ : C} (σ : Hom Δ Γ) (Hσ : is_iso σ) (A : Ty T Γ).
Let square := pullback_base_iso σ Hσ (symmetry (comp_id_l σ))
  (context_lift_pullback T σ A).
Let comparison := pullback_unique square (pullback_id (g := context_proj T A)).

(** The uniqueness comparison's forward arrow is the original lift under
    specified equality. Read its stored projection law, not another UP proof. *)

(** 唯一性比较的正向箭头在指定相等下为原提升；读取所存投影律，不另证泛性质。 *)

Local Lemma comparison_lift : comparison.1 ≈ σ^+[T, A].
Proof.
  unfold comparison, pullback_unique.
  destruct square as [Hs Us].
  destruct (pullback_id (g := context_proj T A)) as [Hi Ui].
  destruct (Us _ _ _ Hi) as [m [[Hm1 Hm2] Hu]].
  destruct (Ui _ _ _ Hs) as [n [[Hn1 Hn2] Hv]].
  cbn in Hn2. transitivity (id ∘ n); [symmetry; apply comp_id_l |exact Hn2].
Qed.

(** Invertibility keeps the original forward lift and the inverse selected by
    the existing comparison. No new canonical base inverse is selected. *)

(** 可逆性保留原正向提升及已有比较所选的逆，不另选规范基底逆。 *)

Definition context_lift_is_iso : is_iso σ^+[T, A]
  := is_iso_equiv comparison_lift comparison.2.

(** The inverse lift reads that stored inverse directly. *)

(** 逆提升直接读取所存的逆。 *)

Definition context_lift_inv : Hom (Γ ▹[T] A) (Δ ▹[T] A[σ]Ty[T])
  := context_lift_is_iso.1.

(** The inverse cancels the lift on the source extension. *)

(** 逆在源扩张上抵消提升。 *)

Theorem context_lift_inv_l : context_lift_inv ∘ σ^+[T, A] ≈ id.
Proof. exact (fst context_lift_is_iso.2). Qed.

(** The lift cancels the inverse on the target extension. *)

(** 提升在目标扩张上抵消其逆。 *)

Theorem context_lift_inv_r : σ^+[T, A] ∘ context_lift_inv ≈ id.
Proof. exact (snd context_lift_is_iso.2). Qed.

(** Its base projection is the supplied inverse substitution, not an arbitrary
    equivalent choice. The equation is in the category's Hom equality. *)

(** 其基底投影为给定逆替换，而非任取等价选择；方程使用范畴的 Hom 相等。 *)

Theorem context_lift_inv_proj
  : context_proj T A[σ]Ty[T] ∘ context_lift_inv ≈ Hσ.1 ∘ context_proj T A.
Proof.
  apply (iso_cancel_l (σ; Hσ)).
  transitivity (context_proj T A ∘ (σ^+[T, A] ∘ context_lift_inv)).
  - rewrite <- !comp_assoc. apply comp_r. symmetry. apply context_lift_proj.
  - rewrite context_lift_inv_r, comp_id_r.
    rewrite <- comp_assoc, (snd Hσ.2), comp_id_l. reflexivity.
Qed.

(** Inverse lifting recovers a supplied pair through its original composition
    boundary, with no native equality of boundary witnesses. *)

(** 逆提升通过原复合边界恢复给定配对，无需边界见证原生相等。 *)

Theorem context_lift_inv_pair {Θ : C} (τ : Hom Θ Δ)
    (t : Tm T Θ A[σ]Ty[T][τ]Ty[T])
  : context_lift_inv ∘ ⟨σ ∘ τ; ty_sub_comp T σ τ A ▸[T] t⟩[T, A]
      ≈ ⟨τ; t⟩[T, A[σ]Ty[T]].
Proof.
  apply (iso_cancel_l (σ^+[T, A]; context_lift_is_iso)).
  rewrite <- comp_assoc, context_lift_inv_r, comp_id_l.
  symmetry. apply context_lift_pair.
Qed.

(** A right inverse is determined by the original lift alone. *)

(** 右逆由原提升本身唯一确定。 *)

Theorem context_lift_inv_unique (u : Hom (Γ ▹[T] A) (Δ ▹[T] A[σ]Ty[T]))
    (H : σ^+[T, A] ∘ u ≈ id)
  : u ≈ context_lift_inv.
Proof.
  apply (iso_cancel_l (σ^+[T, A]; context_lift_is_iso)).
  rewrite H, context_lift_inv_r. reflexivity.
Qed.

End InvertibleLifts.
