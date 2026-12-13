From Cats Require Import
  Cat.Core
  Cat.Pullback.

(** * Sections of a Morphism

    Right-inverse witnesses are retained; equality compares the maps. *)

(** * 态射的截面

    保留右逆见证，相等只比较映射。 *)

Definition SectionOfEq {C : Cat} {X Y : @Ob C} (p : Hom X Y)
    (s t : ∃ s : Hom Y X, p ∘ s ≈ id)
  := s.1 ≈ t.1.

(** [SectionOfEq] is an equivalence relation. *)

(** [SectionOfEq] 是等价关系。 *)

Global Instance SectionOfEq_Equivalence@{s l +}
    {C : Cat@{_ _ _ l l}} {X Y : @Ob C} (p : Hom X Y)
  : Equivalence@{s _} (SectionOfEq p).
Proof.
  split; unfold SectionOfEq.
  - intros s. reflexivity.
  - intros s t H. symmetry. exact H.
  - intros s t u H K. transitivity t.1; assumption.
Defined.

(** The section carrier contains a map and its right-inverse witness. Its size
    [s] is independent of the category-law bound [l]. *)

(** 截面载体包含映射及其右逆见证，其大小 [s] 独立于范畴定律上界 [l]。 *)

Definition SectionOfS@{s l +} {C : Cat@{_ _ _ l l}}
    {X Y : @Ob C} (p : Hom X Y)
  : SetC@{s _}
  := MakeSetC (∃ s : Hom Y X, p ∘ s ≈ id)
    {|set_equiv := SectionOfEq p
    ; set_equivalence := SectionOfEq_Equivalence p
    |}.

Notation "'Sec(' p ')'" := (SectionOfS p) (format "Sec( p )") : cat_scope.

(** ** Maps over a Fixed Base *)

(** ** 固定基底上的映射 *)

(** A map over a fixed base sends sections to sections respectfully. *)

(** 固定基底上的映射保相等地将截面送到截面。 *)

Program Definition section_of_map_resp@{s l +} {C : Cat@{_ _ _ l l}}
    {E F Γ : @Ob C}
    {p : Hom E Γ} {q : Hom F Γ} (f : Hom E F) (H : q ∘ f ≈ p)
  : SectionOfS@{s l _ _ _} p →r SectionOfS@{s l _ _ _} q
  := MakeFunS_resp {|resp_func s := (f ∘ s.1; _)|}.
Next Obligation. rewrite <- comp_assoc, H. exact s.2. Defined.
Next Obligation. intros s t Hst. cbn. apply comp_l. exact Hst. Defined.

Notation "f '▷Sec[' H ']' s" := (section_of_map_resp f H s)
  (at level 40, left associativity, format "f  ▷Sec[ H ]  s") : cat_scope.

(** Equivalent maps over the base act equally on equivalent sections. *)

(** 基底上的等价映射在等价截面上作用相等。 *)

Theorem section_of_map_equiv {C : Cat} {E F Γ : @Ob C}
    {p : Hom E Γ} {q : Hom F Γ} {f g : Hom E F}
    (H : q ∘ f ≈ p) (K : q ∘ g ≈ p) {s t : Sec(p)}
    (Hfg : f ≈ g) (Hst : s ≈S t)
  : f ▷Sec[H] s ≈S g ▷Sec[K] t.
Proof. exact (comp_proper f g Hfg s.1 t.1 Hst). Qed.

(** The identity map over a base acts identically on sections. *)

(** 基底上的恒等映射在截面上恒等作用。 *)

Theorem section_of_map_id {C : Cat} {E Γ : @Ob C} {p : Hom E Γ}
    (H : p ∘ id ≈ p) (s : Sec(p))
  : id ▷Sec[H] s ≈S s.
Proof. apply comp_id_l. Qed.

(** Mapping sections along a composite equals mapping them successively. *)

(** 沿复合映射作用于截面，等于依次作用。 *)

Theorem section_of_map_comp {C : Cat} {E F G Γ : @Ob C}
    {p : Hom E Γ} {q : Hom F Γ} {r : Hom G Γ}
    (f : Hom E F) (g : Hom F G)
    (Hf : q ∘ f ≈ p) (Hg : r ∘ g ≈ q) (Hgf : r ∘ (g ∘ f) ≈ p)
    (s : Sec(p))
  : (g ∘ f) ▷Sec[Hgf] s ≈S g ▷Sec[Hg] (f ▷Sec[Hf] s).
Proof. apply comp_assoc. Qed.

(** ** Pulling Back Sections

    The given universal property chooses the mediator. No chosen structure for
    other pullback squares is required. *)

(** ** 拉回截面

    给定泛性质选择中介，不需要为其他拉回方形选择结构。 *)

Section PullbackSections.
Context {C : Cat} {Γ Δ E D : @Ob C}
    {σ : Hom Δ Γ} {p : Hom E Γ} {q : Hom D Δ} {l : Hom D E}
    (HP : is_pullback σ p D q l).

(** An arrow over the base map factors through the pullback as a section. *)

(** 位于基底映射之上的箭头通过拉回分解为截面。 *)

Program Definition section_of_pullback_factor@{s +} (h : Hom Δ E)
    (H : σ ∘ id ≈ p ∘ h)
  : SectionOfS@{s _ _ _ _} q
  := ((snd HP Δ id h H).1; _).
Next Obligation.
  exact (fst (this (snd HP Δ id h H).2)).
Defined.

(** The factored section recovers the supplied arrow along the top edge. *)

(** 分解所得截面沿上边恢复给定箭头。 *)

Definition section_of_pullback_factor_β (h : Hom Δ E)
    (H : σ ∘ id ≈ p ∘ h)
  : l ∘ (section_of_pullback_factor h H).1 ≈ h
  := snd (this (snd HP Δ id h H).2).

(** The top edge determines this section, independently of cone witnesses. *)

(** 上边唯一确定此截面，不依赖锥的见证。 *)

Theorem section_of_pullback_factor_unique (h : Hom Δ E)
    (H : σ ∘ id ≈ p ∘ h) (t : Sec(q)) (Ht : l ∘ t.1 ≈ h)
  : t ≈S section_of_pullback_factor h H.
Proof.
  apply (pullback_hom_ext HP).
  - transitivity (id[Δ]); [exact t.2 |
      symmetry; exact (section_of_pullback_factor h H).2].
  - transitivity h; [exact Ht |
      symmetry; apply section_of_pullback_factor_β].
Qed.

(** A section and a base map give a commuting pullback cone. *)

(** 截面与基底映射给出交换的拉回锥。 *)

Definition section_of_pullback_cone (s : Sec(p))
  : σ ∘ id ≈ p ∘ (s.1 ∘ σ).
Proof. rewrite <- comp_assoc, s.2, comp_id_l. apply comp_id_r. Defined.

(** Pull a section back using the given square's universal mediator. *)

(** 用给定方形的泛中介拉回截面。 *)

Definition section_of_pullback@{s +} (t : SectionOfS@{s _ _ _ _} p)
  : SectionOfS@{s _ _ _ _} q
  := section_of_pullback_factor (t.1 ∘ σ) (section_of_pullback_cone t).

(** The lifted section has the prescribed composite with the pullback leg. *)

(** 提升截面与拉回边复合后得到给定映射。 *)

Definition section_of_pullback_β (s : Sec(p))
  : l ∘ (section_of_pullback s).1 ≈ s.1 ∘ σ
  := section_of_pullback_factor_β (s.1 ∘ σ) (section_of_pullback_cone s).

(** Pulling back sections as a respectful map of section setoids. *)

(** 截面拉回作为截面广集间的保相等映射。 *)

Program Definition section_of_pullback_resp@{s +}
  : SectionOfS@{s _ _ _ _} p →r SectionOfS@{s _ _ _ _} q
  := MakeFunS_resp {|resp_func := section_of_pullback|}.
Next Obligation.
  intros s t Hst. apply (pullback_hom_ext HP).
  - transitivity (id[Δ]); [exact (section_of_pullback s).2 |
      symmetry; exact (section_of_pullback t).2].
  - rewrite !section_of_pullback_β. apply comp_r. exact Hst.
Defined.

End PullbackSections.

Notation "s '[' HP ']Sec'" := (section_of_pullback_resp HP s)
  (at level 1, left associativity, format "s [ HP ]Sec")
  : cat_scope.

(** ** Uniqueness of a Lifted Section

    Fix a pullback square [HP] over [σ] and [p]. Its universal property
    determines the lifted section uniquely through its two projections. *)

(** ** 提升截面的唯一性

    固定 [σ]、[p] 上的拉回方形 [HP]，由泛性质通过两个投影唯一确定提升后的截面。 *)

Section PullbackSectionLaws.
Context {C : Cat} {Γ Δ E D : @Ob C}
    {σ : Hom Δ Γ} {p : Hom E Γ} {q : Hom D Δ} {l : Hom D E}
    (HP : is_pullback σ p D q l).

(** A section with the required upper composite equals the pulled-back
    section. *)

(** 具有给定上侧复合的截面等于拉回截面。 *)

Theorem section_of_pullback_unique (s : Sec(p)) (t : Sec(q))
    (H : l ∘ t.1 ≈ s.1 ∘ σ)
  : t ≈S s[HP]Sec.
Proof.
  exact (section_of_pullback_factor_unique HP (s.1 ∘ σ)
    (section_of_pullback_cone s) t H).
Qed.

End PullbackSectionLaws.
