From Cats Require Export
  STLC.RealizationUnitInput.
From Cats Require Import
  STLC.LogicalRelation
  Instance.Set.Kripke
  STLC.CategoricalGluing
  Cat.Exponential.Product
  Cat.Exponential.Comparison
  Cat.Exponential.Transport
  Cat.Exponential.Terminal
  Cat.Exponential.Core
  Cat.Core
  Cat.Natural
  Cat.Diagram.Core
  Cat.Terminal
  Cat.Induced
  Cat.Isomorphism
  Cat.Product.Transport
  Cat.Product.Core
  Cat.Comma.Isomorphism
  Cat.Gluing.Cartesian
  Cat.Functor.FiniteProducts
  Cat.Functor.Cartesian
  Instance.Set.Core
  Instance.Set.Lift
  Instance.Set.Product
  Instance.Set.Terminal.

(** * Candidate Exponentials into Actual Relation Products

    Assemble two supplied candidate clauses and transport their result
    through the accepted relation-product comparison. This does not yet
    identify the representing object with the original arrow object. *)

(** * 到实际关系积的候选指数

    装配两个给定候选条款，再沿已接收关系积比较运输结果。这里尚不将表示
    对象识别为原函数对象。 *)

Local Open Scope stlc_ty_scope.
Local Open Scope stlc_tm_scope.
Local Open Scope stlc_ren_scope.

(** ** The Original Objects and Their Selected Projections

    Bind each original categorical relation object once and read its
    actual projections. Semantic and equation bounds remain independent;
    no reconstructed functor or commuting-law records are compared. *)

(** ** 原对象及其选定投影

    绑定每个原范畴关系对象并读取其实际投影。语义与等式界限保持独立；
    不比较重建的函子或交换律记录。 *)

Section RealizationProductCodomain.
Universes b r s l e u p.
Constraint b <= e.
Context {B : Type@{b}}.
Let W := RenamingCat B : Cat@{b b r l l}.
Let P := FctCat (W^op) SetCat@{u p _ _}.
Local Instance pointwise_products : HasProduct P
  := @FctCat_HasProduct _ _ SetCat_HasProduct.
Local Instance pointwise_terminal : HasTerminal P
  := @FctCat_HasTerminal _ _ SetCat_HasTerminal.
Let G := Gluing (@IdF P).
Let O (A : Ty B) : Ob G := NormalizationRelationOb@{b r s l e u p
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _} A.
Let S (A : Ty B) := comma_right_ob (O A).
Let R (A : Ty B) := comma_left_ob (O A).
Let products (X Y : P) := @product_universal P pointwise_products X Y.
Local Instance gluing_products : HasProduct G := Gluing_HasProduct IdF products.
Local Instance gluing_terminal : HasTerminal G := Gluing_HasTerminal IdF.

(** ** Explicit Candidate Clauses

    Only the two given exponential properties are used. Their representing
    objects and evaluations remain arbitrary ambient Gluing data. *)

(** ** 显式候选条款

    只使用两个给定指数性质；其表示对象与求值保留为任意环境粘合数据。 *)

Section CandidateClauses.
Context (A U V : Ty B) {E F : Ob G}.
Context {evU : Hom (E × O A) (O U)} {evV : Hom (F × O A) (O V)}.
Context (HU : is_exp (O A) (O U) E evU) (HV : is_exp (O A) (O V) F evV).

(** Reassemble the two result observations in the original product object. *)

(** 在原积对象中重组两个结果观察。 *)

Definition RealizationProductEvalM : Hom ((E × F) × O A) (O (ty_prod U V))
  := (realization_gluing_product_iso U V).1 ∘ product_exp_eval (evU := evU) (evV := evV).

(** Result transport changes no representing objects or candidate choices. *)

(** 结果运输不改变表示对象或候选选择。 *)

Definition realization_product_exp
  : is_exp (O A) (O (ty_prod U V)) (E × F) RealizationProductEvalM.
Proof.
  refine (exp_eval_equiv _
    (exp_transport iso_refl
      (iso_symm (RealizationGluingProductM U V; realization_gluing_product_iso U V))
      (product_exp_eval (evU := evU) (evV := evV)) (product_exp HU HV))).
  rewrite cross_id, comp_id_r. reflexivity.
Defined.
End CandidateClauses.

(** ** Actual Unit-Input Consumers

    Previously accepted unit-input candidates supply both clauses. This
    yields a product representing object without selecting ambient HE. *)

(** ** 实际单位输入消费者

    已接收单位输入候选提供两个条款，无须选择环境指数就得到积表示对象。 *)

Definition realization_unit_input_product_exp (U V : Ty B)
  : is_exp (O ty_unit) (O (ty_prod U V))
      (O (ty_arr ty_unit U) × O (ty_arr ty_unit V))
      (RealizationProductEvalM ty_unit U V)
  := realization_product_exp ty_unit U V
      (realization_unit_input_exp U) (realization_unit_input_exp V).

(** Candidate uniqueness compares the actual original arrow with the
    assembled representation; its inverse is the supplied old transpose. *)

(** 候选唯一性将实际原函数对象与装配后的表示比较，逆为给定的原转置。 *)

Definition realization_unit_input_product_iso (U V : Ty B)
  : O (ty_arr ty_unit (ty_prod U V)) ≅
      (O (ty_arr ty_unit U) × O (ty_arr ty_unit V))
  := exp_unique (realization_unit_input_exp (ty_prod U V))
      (realization_unit_input_product_exp U V).

End RealizationProductCodomain.
