From Cats.Set Require Import Constant.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core.
From Cats.Set.Category Require Import Core.
From Cats.Set.Fam Require Import
  Core
  Cat
  Section.
From Cats.Set.Category Require Import CwF.
From Cats Require Import
  DTT.CwF
  DTT.Unit.

(** * Unit Types from a Contractible Decoded Code

    Fix a coherent decoding family and one code with a supplied unique
    decoded element. Constant code maps and constant sections supply the
    chosen unit types. This is an explicit model choice, never a global
    instance or a choice of unit codes in arbitrary decoding families. *)

(** * 由可缩解码代码构造单位类型

    固定相干解码族及一个带给定唯一解码元素的代码，常值代码映射和常截面提供
    选定单位类型。这是显式模型选择，不是全局实例，也不为任意解码族自动选择单位代码。 *)

Section CodeUnitTypes.
Context {Code : SetC} (El : FamS Code) (u : Code)
  (v : El u) (Hv : is_unique_element v).

(** Choose the supplied code and value in every context. The primitive
    reflexivity witness in [unit_ty_sub] is part of the computational type
    transport used by [chosen_unit_type] and [unit_context_section]. *)

(** 在每个上下文选择给定代码与值。[unit_ty_sub] 中的原始自反见证参与
    [chosen_unit_type] 和 [unit_context_section] 使用的可计算类型运输。 *)

Program Definition CodeUnitTypes
  : HasUnitType (CodeTyTmF El)
  :=
  {|UnitTy Γ := const[Γ] u
  ; unit_ty_sub Γ Δ σ := λ δ, reflexivity u
  ; unit_intro Γ := MakeSectionS_resp (λ _, v) {|section_proper := _|}
  ; unit_intro_η Γ t := λ δ, that Hv (t δ) I
  |}.
Next Obligation. apply transpS_id. Qed.

End CodeUnitTypes.
