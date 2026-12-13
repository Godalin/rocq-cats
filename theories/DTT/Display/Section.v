From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Pullback
  Cat.Section
  DTT.Display.Core.
From Cats Require Import Instance.Set.Core.
From Cats Require Import
  Instance.Set.Fam.Core
  Instance.Set.Fam.Fixed
  Instance.Set.Fam.Cat.

(** * Terms as Sections of Coherent Display Maps

    Conversion acts over a fixed context. Substitution is the unique section
    induced by the chosen display pullback. Its coherence follows from the
    display squares, without a prior family-valued presheaf or CwF. *)

(** * 项作为相干显示映射的截面

    转换在固定上下文上作用，替换由选定显示拉回唯一诱导截面。相干性来自显示方形，
    不预设族值预层或带族范畴。 *)

Section DisplayTerms.
Context {C : Cat} (P : Fct (C^op) SetCat) `{HD : !HasDisplay C P}.

(** Display conversion acts respectfully on sections of display projections. *)

(** 显示转换保相等地作用于显示投影的截面。 *)

Definition display_term_conv_resp@{s +} {Γ : @Ob C} {A B : P Γ} (e : A ≈S B)
  : SectionOfS@{s _ _ _ _} (display_proj P A) →r
    SectionOfS@{s _ _ _ _} (display_proj P B)
  := section_of_map_resp (e^D[P]) (display_conv_proj e).

(** The coherent family of display sections over the type setoid. *)

(** 类型广集上的显示截面相干族。 *)

Program Definition DisplayTerms@{s +} (Γ : @Ob C)
  : FamS@{_ _ _ s _} (P Γ)
  := MakeFamS (λ A, Sec(display_proj P A))
    {|transpS A B e := display_term_conv_resp e|}.
Next Obligation.
  change (p^D[P] ∘ v.1 ≈ v.1).
  rewrite display_conv_id. apply comp_id_l.
Qed.
Next Obligation.
  change (r^D[P] ∘ v.1 ≈ q^D[P] ∘ (p^D[P] ∘ v.1)).
  rewrite (display_conv_comp p q r). apply comp_assoc.
Qed.

(** Bundle types with their display-section family at one context. *)

(** 在一个上下文中组合类型及其显示截面族。 *)

Definition DisplayTyTm (Γ : @Ob C)
  : FamC
  := FixedFamC (DisplayTerms Γ).

(** Substitute display sections by pulling them back. *)

(** 通过拉回替换显示截面。 *)

Definition display_term_sub_resp {Γ Δ : @Ob C} (σ : Hom Δ Γ) {A : P Γ}
  : DisplayTerms Γ A →r DisplayTerms Δ A[σ]TyF[P]
  := section_of_pullback_resp (display_lift_universal σ A).

End DisplayTerms.

Notation "e '▸D[' P ']' s" := (display_term_conv_resp P e s)
  (at level 40, left associativity, format "e  ▸D[ P ]  s") : cat_scope.
Notation "s '[' σ ']TmD[' P ']'" := (display_term_sub_resp P σ s)
  (at level 1, left associativity, format "s [ σ ]TmD[ P ]")
  : cat_scope.

(** ** Substitution Laws for Display Terms

    Keep the display structure for [P] fixed. Prove the computation,
    conversion and composition laws of term substitution, then package types
    and terms as a family-valued presheaf. *)

(** ** 显示项的替换定律

    保持 [P] 的显示结构固定，证明项替换的计算、转换和复合定律，再将类型与项组装为族值预层。 *)

Section DisplayTermLaws.
Context {C : Cat} (P : Fct (C^op) SetCat) `{HD : !HasDisplay C P}.

(** The substituted section has the prescribed composite with the display
    lift. *)

(** 替换截面与显示提升复合后具有给定结果。 *)

Definition display_term_sub_β {Γ Δ : @Ob C} (σ : Hom Δ Γ) (A : P Γ)
    (s : DisplayTerms P Γ A)
  : σ^D[P, A] ∘ (s[σ]TmD[P]).1 ≈ s.1 ∘ σ
  := section_of_pullback_β (display_lift_universal σ A) s.

(** Display-section substitution commutes with type conversion. *)

(** 显示截面的替换与类型转换交换。 *)

Theorem display_term_sub_conv {Γ Δ : @Ob C} (σ : Hom Δ Γ)
    {A B : P Γ} (e : A ≈S B) (s : DisplayTerms P Γ A)
  : (e ▸D[P] s)[σ]TmD[P] ≈S e[σ]EqF[P] ▸D[P] s[σ]TmD[P].
Proof.
  symmetry. apply section_of_pullback_unique.
  change (σ^D[P, B] ∘ (e[σ]EqF[P]^D[P] ∘ (s[σ]TmD[P]).1)
    ≈ (e^D[P] ∘ s.1) ∘ σ).
  rewrite <- comp_assoc, display_lift_conv, comp_assoc, display_term_sub_β.
  apply symmetry, comp_assoc.
Qed.

(** Identity substitution of a display section is identity after type
    conversion. *)

(** 显示截面的恒等替换在类型转换后等于原截面。 *)

Theorem display_term_sub_id {Γ : @Ob C} (A : P Γ) (s : DisplayTerms P Γ A)
  : type_sub_id P A ▸D[P] s[id]TmD[P] ≈S s.
Proof.
  change ((type_sub_id P A)^D[P] ∘ (s[id]TmD[P]).1 ≈ s.1).
  rewrite <- display_lift_id, display_term_sub_β. apply comp_id_r.
Qed.

(** Successive display-section substitutions agree with composite substitution
    after conversion. *)

(** 显示截面的连续替换在转换后等于复合替换。 *)

Theorem display_term_sub_comp {Γ Δ Θ : @Ob C}
    (σ : Hom Δ Γ) (τ : Hom Θ Δ) (A : P Γ) (s : DisplayTerms P Γ A)
  : type_sub_comp P σ τ A ▸D[P] s[σ]TmD[P][τ]TmD[P] ≈S s[σ ∘ τ]TmD[P].
Proof.
  apply section_of_pullback_unique.
  change ((σ ∘ τ)^D[P, A] ∘ ((type_sub_comp P σ τ A)^D[P] ∘
    (s[σ]TmD[P][τ]TmD[P]).1) ≈ s.1 ∘ (σ ∘ τ)).
  rewrite <- comp_assoc, <- display_lift_comp, comp_assoc, display_term_sub_β,
    <- comp_assoc, display_term_sub_β. apply comp_assoc.
Qed.

(** Equal substitutions induce equal sections after type conversion. *)

(** 相等替换在类型转换后诱导相等截面。 *)

Theorem display_term_sub_equiv {Γ Δ : @Ob C} {σ σ' : Hom Δ Γ}
    (H : σ ≈ σ') (A : P Γ) (s : DisplayTerms P Γ A)
  : type_sub_equiv P H A ▸D[P] s[σ]TmD[P] ≈S s[σ']TmD[P].
Proof.
  apply section_of_pullback_unique.
  change (σ'^D[P, A] ∘ ((type_sub_equiv P H A)^D[P] ∘ (s[σ]TmD[P]).1)
    ≈ s.1 ∘ σ').
  rewrite <- comp_assoc, <- display_lift_equiv, display_term_sub_β.
  apply comp_l. exact H.
Qed.

(** Substitution acts jointly on the type base and its section fibers. *)

(** 替换同时作用于类型基底和截面纤维。 *)

Program Definition display_sub_fam {Γ Δ : @Ob C} (σ : Hom Δ Γ)
  : FamF (DisplayTyTm P Γ) (DisplayTyTm P Δ)
  := MakeFamF (type_sub P σ)
    {|fiber_map := MakeFamMap (λ A, display_term_sub_resp P σ (A := A))
        {|fam_map_naturality := _|}|}.
Next Obligation. apply display_term_sub_conv. Qed.

(** Coherent display sections form a family-valued presheaf. Its
    functoriality witnesses select the transports used by display
    representation and substitution. *)

(** 相干显示截面构成族值预层。其函子律见证选定显示表示及替换使用的运输。 *)

Program Definition DisplayTyTmF
  : Fct (C^op) FamCat
  := MakeFct
    {|fobj := DisplayTyTm P
    ; fmap Γ Δ σ := display_sub_fam σ
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros σ σ' H. exists (λ A, type_sub_equiv P H A).
  intros A s. apply display_term_sub_equiv.
Defined.
Next Obligation.
  exists (λ A, type_sub_id P A). intros A s. apply display_term_sub_id.
Defined.
Next Obligation.
  apply symmetry. exists (λ A, type_sub_comp P g f A).
  intros A s. apply display_term_sub_comp.
Defined.

End DisplayTermLaws.
