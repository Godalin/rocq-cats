From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Terminal
  DTT.CwF.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Terminal.
From Cats Require Import
  Instance.Set.Fam.Core
  Instance.Set.Fam.Cat
  Instance.Set.Fam.Fixed.
From Cats Require Import
  Instance.Set.Fam.Section
  Instance.Set.Fam.SectionMap.

(** * A CwF from Type Codes and Their Decoding Family

    Types are respectful code-valued functions. Terms are coherent sections of
    the decoded family; type equality and term equality are pointwise. No
    closure under type formers is required of the chosen codes. *)

(** * 由类型代码及其解码族构造带族范畴

    类型是保相等的代码值函数，项是解码族的相干截面；类型与项按逐点相等比较。不
    要求所选代码在任何类型构造子下封闭。 *)

Section CodeFamilies.
Context {Code : SetC} (El : FamS Code).

(** Sections of decoded types form a coherent family over code-valued
    functions. *)

(** 解码类型的截面在代码值函数广集上组成相干族。 *)

Program Definition CodeTerms (Γ : SetC)
  : FamS (Γ →S Code)
  := MakeFamS (λ A, SectionS El[A]S)
    {|transpS A B H := section_fam_map_resp El⟦H⟧Fam|}.
Next Obligation. intros γ. cbn. apply transpS_id. Qed.
Next Obligation. intros γ. cbn. apply transpS_comp. Qed.

(** Bundle code-valued types and their decoded section family at one context. *)

(** 在一个上下文中组合代码值类型及其解码截面族。 *)

Definition CodeFamily (Γ : SetC)
  : FamC
  := FixedFamC (CodeTerms Γ).

(** Substitute code-valued functions and decoded sections together. *)

(** 同时替换代码值函数及解码截面。 *)

Program Definition code_sub {Δ Γ : SetC} (σ : Δ →r Γ)
  : FamF (CodeFamily Γ) (CodeFamily Δ)
  := MakeFamF (MakeFunS_resp {|resp_func A := A ∘r σ|})
    {|fiber_map :=
        MakeFamMap (λ A, section_fam_map_resp El⟨A, σ⟩Fam
          ∘r section_reindex_resp El[A]S σ)
          {|fam_map_naturality := _|}
    |}.
Next Obligation. intros A B H δ. exact (H (σ δ)). Defined.
Next Obligation. intros δ. cbn. apply transpS_witness_independent. Qed.

(** Codes and decoded sections form the type-and-term family-valued
    presheaf. Its functoriality witnesses compute the transports for
    identity and composite substitutions. The type components use primitive
    reflexivity: context lifts transport through these witnesses in
    nonconstant decoding families. *)

(** 代码与解码截面组成类型和项的族值预层。其函子律见证计算恒等与
    复合替换的运输；类型分量使用原始自反应用，因为非恒定解码族中的
    上下文提升会沿这些见证运输。 *)

Program Definition CodeTyTmF
  : Fct (SetCat^op) FamCat
  := MakeFct
    {|fobj := CodeFamily
    ; fmap Γ Δ σ := code_sub σ
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros σ τ H. exists (λ A δ, func_proper A _ _ (H δ)).
  intros A s δ. cbn. exact (section_proper s (H δ)).
Defined.
Next Obligation.
  exists (λ (A : X →r Code) δ, reflexivity (A δ)).
  intros A s δ. cbn. apply transpS_id.
Defined.
Next Obligation.
  exists (λ (A : X →r Code) δ, reflexivity (A (g (f δ)))).
  intros A s δ. cbn. apply transpS_id.
Defined.

(** Convert a section along the inverse decoding-composition comparison, then
    use the existing total-space pairing. The resulting map computes to
    [(σ δ; t δ)]. *)

(** 沿解码复合比较的逆转换截面，再使用已有全空间配对；所得映射计算为
    [(σ δ; t δ)]。 *)

Definition code_pair_resp {Δ Γ : SetC} (A : Γ →r Code) (σ : Δ →r Γ)
    (t : SectionS El[A ∘r σ]S)
  : Δ →r SigS Γ El[A]S
  := section_pair_resp El[A]S σ ((fam_map_reindex_comp_iso A σ El).1 ▷Fam t).

(** Choose decoded dependent sums as context extensions. *)

(** 选择解码依赖和作为上下文扩张。 *)

Program Definition CodeExtensions
  : HasContextExtension CodeTyTmF
  :=
  {|Ext Γ A := SigS Γ El[A]S
  ; context_proj Γ A := sig_base_resp El[A]S
  ; context_var Γ A :=
      El⟨A, sig_base_resp El[A]S⟩Fam ▷Fam section_var El[A]S
  |}.
Next Obligation.
  intros Δ σ t. exists (code_pair_resp A σ t). split.
  - exists (λ δ, reflS (x := σ δ)). intros δ. cbn. apply transpS_id.
  - intros h [H Ht] δ. exists (H δ).
    transitivity (transpS El
      (ty_sub_comm CodeTyTmF A (sig_base_resp El[A]S) h H δ) (h δ).2).
    + exact (transpS_witness_independent El _ _ (h δ).2).
    + exact (Ht δ).
Defined.

(** Enable a chosen model explicitly to obtain its terminal context and
    context extensions through the abstract CwF interface. *)

(** 显式启用选定模型，才能通过抽象带族范畴接口使用其终上下文和上下文扩张。 *)

Program Definition SetCwF
  : CwF SetCat
  := MakeCwF SetCat CodeTyTmF SetCat_HasTerminal CodeExtensions.

End CodeFamilies.
