From Cats Require Export
  Cat.Gluing.ChangeExponentialImage
  Cat.Gluing.CCC.
From Cats Require Import
  Cat.Core
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Pullback
  Cat.Gluing.ChangeTerminal
  Cat.Functor.Exponential
  Cat.CCC.Functor.

(** * Cartesian Closed Gluing Model Change

    Recognize the canonical exponential comparison from the actual image
    universal property. First choose only source comparison pullbacks and
    arbitrary target exponentials. Terminal hypotheses enter only when
    packaging the same model change as a cartesian closed functor. *)

(** * 笛卡尔闭粘合模型变化

    由实际像泛性质识别规范指数比较。首先只选择来源比较拉回以及任意目标
    指数；只有将同一模型变化打包为笛卡尔闭函子时才加入终对象假设。 *)

(** ** Selected Source Exponentials and Their Images

    Supply the particular pullback family used by the source. Require its
    image under [K] to be a pullback, and the three cospan comparisons and
    base exponential comparison to be invertible. These are local inputs
    for the selected family; no global pullback-preservation class is used. *)

(** ** 选定来源指数及其像

    给出来源使用的特定拉回族，要求其 [K] 像为拉回，三个余跨度比较及基指数
    比较可逆。这些都是选定族上的局部输入，不使用全局拉回保持类。 *)

Section GluingChangeExponentials.
Context {C D C' D' : Cat}.
Context {F : Fct C D} {F' : Fct C' D'}.
Context (H : Fct C C') (K : Fct D D').
Context (α : (K ∘F F) ⇒ (F' ∘F H)).
Context `{PC : !HasProduct C} `{EC : !HasExponential PC}
    `{PD : !HasProduct D} `{ED : !HasExponential PD}
    `{PC' : !HasProduct C'} `{EC' : !HasExponential PC'}
    `{PD' : !HasProduct D'} `{ED' : !HasExponential PD'}.
Context (source : ∀ A B : C,
    is_product (F A) (F B) (F ((A × B)%ob)) (fmap F π1) (fmap F π2)).
Context (interpretation : ∀ A B : C',
    is_product (F' A) (F' B) (F' ((A × B)%ob)) (fmap F' π1) (fmap F' π2)).
Context (base : ∀ A B : C,
    is_product (H A) (H B) (H ((A × B)%ob)) (fmap H π1) (fmap H π2)).
Context (target : ∀ U V : D,
    is_product (K U) (K V) (K ((U × V)%ob)) (fmap K π1) (fmap K π2)).
Context (pullbacks : ∀ X Y : Gluing F,
    ∃ E : D,
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F X Y)
        (gluing_exp_base F source X Y) E p q).
Let PG := Gluing_HasProduct F source.
Let EG := Gluing_HasExponential F source pullbacks.
Let PG' := Gluing_HasProduct F' interpretation.
Local Existing Instance PG.
Local Existing Instance EG.
Local Existing Instance PG'.
Let changes_products := gluing_change_product H K α source base target
    (λ A B, preserved_product_cone F' interpretation (base A B)).
Context (image : ∀ X Y : Gluing F,
    is_pullback
      (fmap K (gluing_exp_result F X Y))
      (fmap K (gluing_exp_base F source X Y))
      (K (pullbacks X Y).1)
      (fmap K (pullbacks X Y).2.1)
      (fmap K (pullbacks X Y).2.2.1)).
Context (left : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_left K target X Y)).
Context (right : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_right H K α base X Y)).
Context (tip : ∀ X Y : Gluing F,
    is_iso (gluing_change_exp_tip H K α target X Y)).
Context (comparison : ∀ X Y : Gluing F,
    is_iso (exp_cmp H base (comma_right_ob X) (comma_right_ob Y))).

(** The family theorem keeps the actual image evaluation and the exact
    inverse product comparison supplied by the cartesian construction. *)

(** 族定理保留实际像求值，以及笛卡尔构造给出的同一个逆积比较。 *)

Definition gluing_change_exp_family (X Y : Gluing F)
  : @is_exp (Gluing F') PG'
      (GluingChangeF H K α X) (GluingChangeF H K α Y)
      (GluingChangeF H K α ((Y ^ X)%ob))
      (fmap (GluingChangeF H K α) eval ∘
        preserved_product_inv (GluingChangeF H K α) changes_products
          ((Y ^ X)%ob) X)
  := gluing_exp_image_preserved H K α source interpretation base target
      X Y (pullbacks X Y).1 (pullbacks X Y).2.1
      (pullbacks X Y).2.2.1 (pullbacks X Y).2.2.2
      (image X Y) (left X Y) (right X Y) (tip X Y) (comparison X Y).

(** Any selected target exponential gives an invertible canonical
    comparison. Its inverse is the transpose selected by the actual image
    universal property, rather than an equality of selected vertices. *)

(** 任意选定目标指数都给出可逆规范比较。其逆为实际像泛性质选定的转置，
    而不是选定顶点之间的相等。 *)

Definition gluing_change_exp_cmp_iso `{EG' : !HasExponential PG'}
    (X Y : Gluing F)
  : is_iso (exp_cmp (GluingChangeF H K α) changes_products X Y)
  := exp_cmp_is_iso (GluingChangeF H K α) changes_products X Y
      (gluing_change_exp_family X Y).

(** ** Explicit Cartesian Closed Packages

    Choose a target pullback family independently. Add source and target
    base terminal choices, terminality of the source terminal's [H]-image
    and invertibility of that boundary component. The same product witness
    serves both inherited cartesian preservation and exponential comparison. *)

(** ** 显式笛卡尔闭包

    独立选择目标拉回族，加入两侧基终对象选择、来源终对象 [H] 像的终性及
    该处边界分量的可逆性。继承的笛卡尔保持性与指数比较使用同一积见证。 *)

Context (pullbacks' : ∀ X Y : Gluing F',
    ∃ E : D',
    ∃ p : Hom E (comma_left_ob Y ^ comma_left_ob X),
    ∃ q : Hom E (F' ((comma_right_ob Y ^ comma_right_ob X)%ob)),
      is_pullback (gluing_exp_result F' X Y)
        (gluing_exp_base F' interpretation X Y) E p q).
Context `{TC : !HasTerminal C} `{TC' : !HasTerminal C'}.
Context (HT : is_terminal (H (@Term C TC)))
    (Hα : is_iso (α (@Term C TC))).
Let source_CCC := Gluing_CCC F source pullbacks.
Let target_CCC := Gluing_CCC F' interpretation pullbacks'.

(** Construct the existing Minks relative interface explicitly. The saved
    inverse comparison must compute, so the complete value is transparent. *)

(** 显式构造既有 Minks 相对接口。保存的逆比较需要计算，因此完整值保持透明。 *)

Program Definition GluingChange_IsCCCF
  : @IsCCCF source_CCC target_CCC (GluingChangeF H K α)
  :=
  let cart := GluingChange_IsCartF H K α source base target
      (λ A B, preserved_product_cone F' interpretation (base A B)) HT Hα in
  {|IsCCCF_preservesTerminal := IsCartF_preservesTerminal cart
  ; IsCCCF_preservesProduct := IsCartF_preservesProduct cart
  ; IsCCCF_preservesExp := {|fct_exp := _|}
  |}.
Next Obligation.
  exact (gluing_change_exp_cmp_iso
    (EG' := Gluing_HasExponential F' interpretation pullbacks') X Y).
Defined.

(** Package the unchanged comma-change functor with the same selected
    preservation components. Importing this module enables no default. *)

(** 将原逗号变化函子与同一选定保持性组件打包；导入本模块不启用默认选择。 *)

Definition GluingChangeCCCF
  : CCCFct source_CCC target_CCC
  := @CCCFctOfIsCCCF source_CCC target_CCC
      (GluingChangeF H K α) GluingChange_IsCCCF.

End GluingChangeExponentials.
