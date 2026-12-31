From Cats Require Export
  STLC.Relative.Yoneda.
From Cats Require Import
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

(** * Normalization on Raw Worlds

    Reflect the identity assignment, evaluate the given
    substitution by the CCC interpretation, then quote.
    This construction has no dependency on the evaluator
    over renamings or its correctness theorems. *)

(** * 原始世界上的正规化

    反映恒等赋值，再以笛卡尔闭解释求值给定代换，最后引用。
    构造不依赖重命名上的求值器或其正确性定理。 *)

Section Algorithm.
Universes b e.
Context {B : Type@{b}}.
Let W := RawCtxCat B : Cat@{b b b b b}.
Let C := Psh_CCC@{b b b b b _ _ _ _ _} W.
Let R (A : Ty B) : C := RawTmPsh A.
Let I (x : B) := R (ty_base x).
Let H : HasRawConnectives (C := C) R := RawConnectives B.
#[local]
Existing Instance H.

Definition raw_values (A : Ty B)
  : Fct (W^op) SetCat
  := TyI (C := C) I A.

Definition raw_quote (A : Ty B)
  : raw_values A ⇒ RawTmPsh A
  := relative_quote R A.

Definition raw_reflect (A : Ty B)
  : RawTmPsh A ⇒ raw_values A
  := relative_reflect R A.

Let q := RelativeQuoteN (C := C) R (RawTuples B).
Let u := RelativeReflectN (C := C) R (RawTuples B).

Definition relative_nf_sub {Γ Δ : Ctx B} (σ : Sub Γ Δ)
  : Sub Γ Δ
  := q Δ Γ (sub_interp I σ Γ (u Γ Γ idSub)).

(** The mixed equations determine the computation even
    before the operational correctness proof. *)

(** 无需操作正确性证明，混合方程已经确定了计算结果。 *)

Lemma relative_nf_sub_unique {α β}
    (p : relative_laws (C := C) R (RawTuples B) α β)
    {Γ Δ : Ctx B} (σ : Sub Γ Δ)
  : SubEq (α Δ Γ (sub_interp I σ Γ (β Γ Γ idSub)))
      (relative_nf_sub σ).
Proof.
  destruct (relative_unique R (RawTuples B) α β p) as [r s].
  etransitivity.
  - exact (r Δ Γ (sub_interp I σ Γ (β Γ Γ idSub))).
  - apply (func_proper (q Δ Γ)).
    apply (func_proper (sub_interp I σ Γ)).
    exact (s Γ Γ idSub).
Qed.

(** Equal arrows of the free CCC give pointwise identical
    raw trees by respectfulness of the interpretation. *)

(** 解释的保相等性保证自由笛卡尔闭范畴中相等的箭头
    给出逐点相同的原始树。 *)

Lemma relative_nf_sub_complete {Γ Δ : Ctx B}
    {σ τ : Sub Γ Δ} (p : SubTmEq@{b e _} σ τ)
  : SubEq (relative_nf_sub σ) (relative_nf_sub τ).
Proof.
  apply (func_proper (q Δ Γ)).
  exact (sub_interp_proper I p Γ (u Γ Γ idSub)).
Qed.

Definition raw_eval {Γ A} (t : @Tm B Γ A)
  : raw_values A Γ
  := tm_interp I t Γ (u Γ Γ idSub).

Definition relative_nf {Γ A} (t : @Tm B Γ A)
  : Tm Γ A
  := raw_quote A Γ (raw_eval t).

Lemma relative_nf_component {Γ Δ : Ctx B} (σ : Sub Γ Δ) A x
  : relative_nf_sub σ A x = relative_nf (σ A x).
Proof.
  apply (func_proper (raw_quote A Γ)).
  exact (env_tuple_β I (λ U y, tm_interp I (σ U y))
    A x Γ (u Γ Γ idSub)).
Qed.

Lemma relative_nf_complete {Γ A} {t t' : @Tm B Γ A}
    (p : TmEq@{b e _} t t')
  : relative_nf t = relative_nf t'.
Proof.
  apply (func_proper (raw_quote A Γ)).
  exact (tm_interp_sound I p Γ (u Γ Γ idSub)).
Qed.

End Algorithm.
