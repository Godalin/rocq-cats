From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Isomorphism
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat
  DTT.CwF
  DTT.Context.Extension.

(** * Unit-Type Candidates

    A fixed type is a unit-type candidate when every substitution admits a
    unique term in the specified term equality. This is a property of that
    type, with computational term witnesses, rather than a choice of unit
    codes in every context. No terminal context is required. *)

(** * 单位类型候选

    若固定类型沿每次替换后都有指定项相等下的唯一项，则称其为单位类型候选。
    这是该类型的性质，保留可计算的项见证，并不为每个上下文选择单位代码；
    无需终上下文。 *)

Section UnitTypes.
Context {C : Cat} (T : Fct (C^op) FamCat).

(** Test a supplied type by unique terms after arbitrary substitutions.
    Existence and uniqueness retain their Type-valued witnesses. *)

(** 通过任意替换后的唯一项检验给定类型，存在性与唯一性均保留 Type 值见证。 *)

Definition is_unit_type {Γ : C} (A : Ty T Γ)
  := ∀ (Δ : C) (σ : Hom Δ Γ),
      ∃ t : Tm T Δ A[σ]Ty[T], is_unique_element t.

(** Any two terms of a substituted unit type are equivalent. *)

(** 替换后单位类型的任意两个项等价。 *)

Theorem unit_type_term_unique {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type A) {Δ : C} (σ : Hom Δ Γ)
    (t u : Tm T Δ A[σ]Ty[T])
  : t ≈S u.
Proof.
  transitivity (HU Δ σ).1.
  - exact (that (HU Δ σ).2 t I).
  - symmetry. exact (that (HU Δ σ).2 u I).
Qed.

(** The selected terms already commute with substitution, after the
    specified composition conversion. No separate stability law is needed. *)

(** 选定项在指定复合转换后已与替换交换，无需额外的稳定性定律。 *)

Theorem unit_type_term_sub {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type A) {Δ Θ : C} (σ : Hom Δ Γ) (τ : Hom Θ Δ)
  : ty_sub_comp T σ τ A ▸[T] ((HU Δ σ).1)[τ]Tm[T]
      ≈S (HU Θ (σ ∘ τ)).1.
Proof. apply (unit_type_term_unique HU). Qed.

(** Designated type conversion preserves the candidate property. The new
    selected term is the transport of the supplied selected term. *)

(** 指定类型转换保持候选性质，新选定项为给定选定项的运输。 *)

Definition unit_type_conv {Γ : C} {A B : Ty T Γ}
    (e : A ≈S B) (HU : is_unit_type A)
  : is_unit_type B.
Proof.
  intros Δ σ. destruct (HU Δ σ) as [t Ht].
  pose (d := e[σ]Eq[T]). exists (d ▸[T] t).
  split; [exact I |]. intros u _.
  apply (tm_conv_inj T (symmetry d)).
  transitivity t.
  - exact (that Ht _ I).
  - symmetry. apply transpS_inv.
Defined.

(** Substituting a candidate gives another candidate. Composition
    coherence transports the chosen term without requiring native equality
    of types or equality witnesses. *)

(** 替换候选得到另一个候选；复合相干性运输选定项，无需类型或相等见证的原生相等。 *)

Definition unit_type_sub {Γ Δ : C} {A : Ty T Γ}
    (σ : Hom Δ Γ) (HU : is_unit_type A)
  : is_unit_type A[σ]Ty[T].
Proof.
  intros Θ τ. destruct (HU Θ (σ ∘ τ)) as [t Ht].
  pose (d := symmetry (ty_sub_comp T σ τ A)). exists (d ▸[T] t).
  split; [exact I |]. intros u _.
  apply (tm_conv_inj T (symmetry d)).
  transitivity t.
  - exact (that Ht _ I).
  - symmetry. apply transpS_inv.
Defined.

End UnitTypes.

(** ** Unit Types and Invertible Context Projections

    Fix the chosen context extensions of the same presheaf. Pairing and its
    uniqueness identify unit-type candidates with invertible projections.
    Only the native context and term equalities are used; no common Hom/term
    size bound or globally chosen unit type is needed. *)

(** ** 单位类型与可逆上下文投影

    固定同一预层的选定上下文扩张，配对及其唯一性将单位类型候选与可逆投影联系起来。
    只使用原有上下文与项相等，无需共同的 Hom／项大小界或全局单位类型选择。 *)

Section UnitContextProjections.
Context {C : Cat} (T : Fct (C^op) FamCat)
  `{HC : !HasContextExtension T}.

(** A unit type makes its context projection invertible. The inverse is
    the identity paired with the term supplied at identity substitution. *)

(** 单位类型使其上下文投影可逆，逆映射为恒等与恒等替换处所提供项的配对。 *)

Definition unit_type_proj_iso {Γ : C} {A : Ty T Γ}
    (HU : is_unit_type T A)
  : is_iso (context_proj T A).
Proof.
  exists ⟨id; (HU Γ id).1⟩[T, A].
  split; unfold is_linv_of, is_rinv_of.
  - transitivity ⟨context_proj T A;
      (HU (Γ ▹[T] A) (context_proj T A)).1⟩[T, A].
    + apply context_pair_unique.
      assert (K : context_proj T A ∘
        (⟨id; (HU Γ id).1⟩[T, A] ∘ context_proj T A) ≈ context_proj T A).
      { rewrite <- comp_assoc, context_pair_β1. apply comp_id_l. }
      exists K.
      apply (unit_type_term_unique T HU).
    + symmetry. apply context_pair_unique. exists (comp_id_r _).
      apply (unit_type_term_unique T HU).
  - apply context_pair_β1.
Defined.

(** An inverse projection supplies a term over every base map by evaluating
    the generic variable on the inverse followed by that map. Pairing
    injectivity and cancellation prove uniqueness. *)

(** 可逆投影通过在逆映射与基底映射的复合上求值泛变量，为每条基底映射提供项；
    配对单射性与消去律给出唯一性。 *)

Definition unit_type_of_proj_iso {Γ : C} (A : Ty T Γ)
    (H : is_iso (context_proj T A))
  : is_unit_type T A.
Proof.
  intros Δ σ.
  assert (K : context_proj T A ∘ (H.1 ∘ σ) ≈ σ).
  { rewrite <- comp_assoc, (snd H.2). apply comp_id_l. }
  exists (ty_sub_comm T A (context_proj T A) (H.1 ∘ σ) K
    ▸[T] (context_var T A)[H.1 ∘ σ]Tm[T]).
  split; [exact I |]. intros u _.
  apply (context_pair_inj T A σ).
  apply (iso_cancel_l (context_proj T A; H)).
  rewrite !context_pair_β1. reflexivity.
Defined.

(** Unique substituted terms and invertibility of the selected projection
    are constructively interconvertible. *)

(** 替换后的唯一项与选定投影的可逆性可构造性地相互转换。 *)

Theorem unit_type_iff_proj_iso {Γ : C} (A : Ty T Γ)
  : is_unit_type T A ↔ is_iso (context_proj T A).
Proof. split; [apply unit_type_proj_iso | apply unit_type_of_proj_iso]. Defined.

End UnitContextProjections.
