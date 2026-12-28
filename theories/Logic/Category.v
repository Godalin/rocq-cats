From Cats.Logic Require Export Translation.
From Cats Require Export Cat.Restricted.
From Cats.Set.Category Require Export Core.

(** * The Category of Semantics

    Fix one language. Translation equality compares images
    pointwise in the chosen target setoid. The witnesses of
    satisfaction preservation are not compared. *)

(** * 语义系统范畴

    固定一个语言。在目标模型广集中逐点比较翻译的像，
    无须比较保持满足关系的见证。 *)

#[program]
Definition SemanticsRestriction (F : Type)
  : HomRestriction SetCat (Semantics F) (SemanticsToSetC F)
  :=
  {|arrow := ModelTranslation
  ; underlying := ModelTranslationToFunS_resp F
  ; lift_id _ := id_resp
  ; lift_comp _ _ _ g f := g ∘r f
  ; underlying_id := _
  ; underlying_comp := _
  |}.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

Definition SemanticsCat (F : Type)
  : Cat
  := RestrictedCat (SemanticsRestriction F).

(** Model translations reverse the inclusion of consequences.
    The target is thin, so the functor laws identify parallel
    witness maps without equating their proof terms. *)

(** 模型翻译反转后承的包含方向。目标范畴是薄范畴，
    函子律只需比较平行的见证映射，无须证明证明项相等。 *)

#[program]
Definition ConsequenceF (F : Type)
  : Fct (SemanticsCat F)^op (OrderCat (ConsequencePoset F))
  := MakeFct
    {|fobj := consequence
    ; fmap _ _ f := translation_incl f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. repeat intro. exact tt. Qed.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.
