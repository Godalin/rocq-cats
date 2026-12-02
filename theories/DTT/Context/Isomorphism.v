From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat
  DTT.CwF.

(** * Term Substitution along Context Retractions

    Fix a family-valued presheaf. A supplied right inverse of a context
    map recovers terms after substitution, using the existing type
    conversion and substitution laws. No chosen context extensions or
    terminal context are needed. *)

(** * 沿上下文收缩的项替换

    固定族值预层，利用给定上下文映射的右逆，通过已有类型转换和替换律恢复替换后的项。
    无需选定上下文扩张或终上下文。 *)

Section ContextRetractions.
Context {C : Cat} (T : Fct (C^op) FamCat).

(** Compose substitution and identity coherence along a supplied
    right-inverse equation. The equation's witness remains an input. *)

(** 沿给定右逆方程复合替换与恒等相干性，保留方程见证作为输入。 *)

Definition ty_sub_retract {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty T Γ)
  : A[σ]Ty[T][τ]Ty[T] ≈S A
  := transitivity (ty_sub_comm T A σ τ H) (ty_sub_id T A).

(** Substitute along the right inverse and convert back to the original
    type. Respectfulness follows from the two existing respectful maps. *)

(** 沿右逆替换并转换回原类型，由两个已有保相等映射的复合得到保相等性。 *)

Definition tm_sub_retract_resp {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty T Γ)
  : Tm T Δ A[σ]Ty[T] →r Tm T Γ A
  := tm_conv T (ty_sub_retract σ τ H A) ∘r tm_sub T τ.

(** Recovery after substitution returns the supplied term in its
    specified equality. Only the right-inverse equation is required. *)

(** 替换后恢复在指定相等下返回给定项，只需要右逆方程。 *)

Theorem tm_sub_retract_β {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty T Γ) (t : Tm T Γ A)
  : tm_sub_retract_resp σ τ H A t[σ]Tm[T] ≈S t.
Proof.
  change (ty_sub_retract σ τ H A ▸[T] t[σ]Tm[T][τ]Tm[T] ≈S t).
  transitivity (ty_sub_id T A ▸[T]
    (ty_sub_equiv T H A ▸[T]
      (ty_sub_comp T σ τ A ▸[T] t[σ]Tm[T][τ]Tm[T]))).
  - transitivity (ty_sub_id T A ▸[T]
      (ty_sub_comm T A σ τ H ▸[T] t[σ]Tm[T][τ]Tm[T])).
    + apply tm_conv_comp.
    + apply func_proper. apply tm_conv_comp.
  - transitivity (ty_sub_id T A ▸[T]
      (ty_sub_equiv T H A ▸[T] t[σ ∘ τ]Tm[T])).
    + apply func_proper. apply func_proper. apply tm_sub_comp.
    + transitivity (ty_sub_id T A ▸[T] t[id]Tm[T]).
      * apply func_proper. apply tm_sub_equiv.
      * apply tm_sub_id.
Qed.

(** Substitution along a context map with a right inverse reflects term
    equality, without a native common Hom/term size bound. *)

(** 沿有右逆的上下文映射替换会反映项相等，无需原生 Hom／项的共同大小界。 *)

Theorem tm_sub_inj {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (A : Ty T Γ) (t u : Tm T Γ A)
  : t[σ]Tm[T] ≈S u[σ]Tm[T] → t ≈S u.
Proof.
  intros K.
  transitivity (tm_sub_retract_resp σ τ H A t[σ]Tm[T]).
  - symmetry. apply tm_sub_retract_β.
  - transitivity (tm_sub_retract_resp σ τ H A u[σ]Tm[T]).
    + apply func_proper. exact K.
    + apply tm_sub_retract_β.
Qed.

(** With both inverse equations, substitution after recovery also returns
    the original term. Apply injectivity to the opposite substitution,
    then reuse the first recovery law instead of reproving coherence. *)

(** 若两条互逆方程均成立，恢复后替换也返回原项。
    对反向替换应用单射性，再复用第一条恢复律，无需重证相干性。 *)

Theorem tm_sub_retract_η {Γ Δ : C} (σ : Hom Δ Γ) (τ : Hom Γ Δ)
    (H : σ ∘ τ ≈ id) (K : τ ∘ σ ≈ id) (A : Ty T Γ)
    (u : Tm T Δ A[σ]Ty[T])
  : (tm_sub_retract_resp σ τ H A u)[σ]Tm[T] ≈S u.
Proof.
  apply (tm_sub_inj τ σ K A[σ]Ty[T]).
  apply (tm_conv_inj T (ty_sub_retract σ τ H A)).
  exact (tm_sub_retract_β σ τ H A (tm_sub_retract_resp σ τ H A u)).
Qed.

(** An invertible context map induces an isomorphism of term setoids.
    Its forward map is the original substitution; its inverse is the
    transparent recovery map using the supplied context inverse. *)

(** 可逆上下文映射诱导项广集同构，前向映射为原替换，逆映射为使用给定上下文逆的透明恢复映射。 *)

Definition tm_sub_iso {Γ Δ : C} (σ : Hom Δ Γ)
    (H : is_iso σ) (A : Ty T Γ)
  : Tm T Γ A ≅[SetCat] Tm T Δ A[σ]Ty[T].
Proof.
  exists (tm_sub T σ), (tm_sub_retract_resp σ H.1 (snd H.2) A).
  split.
  - intros t. apply tm_sub_retract_β.
  - intros u. exact (tm_sub_retract_η σ H.1 (snd H.2) (fst H.2) A u).
Defined.

End ContextRetractions.
