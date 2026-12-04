From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.CCC.Functor
  Cat.CatCat
  Cat.CCC.Core
  Cat.Natural
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Equivalence.CCC
  Instance.Set.Core
  Instance.Set.CCC
  Instance.Bool.Group.

(** Importing transport constructors must not select a concrete CCC model. *)

(** 导入运输构造器不得选定具体 CCC 模型。 *)

Fail Definition unchosen_transport_model
  : CCC
  := ltac:(typeclasses eauto).

(** The two categories retain opposite strict hom/equality size orderings,
    including in the transported choices and both bundled functors. *)

(** 两侧范畴保持相反的严格 Hom／相等大小排列，包括运输选择及双向打包函子。 *)

Section IndependentLevels.
Universes o h p l.
Constraint h < p.
Constraint p < l.
Context (C : CCC@{o h p l l}) (D : CCC@{o p h l l})
    (F : Fct C D) (G : Fct D C)
    (u : (G ∘F F) ≅N IdF) (v : (F ∘F G) ≅N IdF).

Definition low_eq_transport
  : CCC
  := QuasiInverseCCC (C := C) F G u v.
Definition high_eq_transport
  : CCC
  := QuasiInverseCCC (C := D) G F v u.
Definition mixed_forward_ccc_functor
  : CCCFct C low_eq_transport
  := QuasiInverseCCCF (C := C) (D := low_eq_transport) F G u v.
Definition mixed_inverse_ccc_functor
  : CCCFct low_eq_transport C
  := QuasiInverseCCCF (C := low_eq_transport) (D := C) G F v u.

Example transport_keeps_target : CCCToCartCat low_eq_transport = MakeCartCat D
    (QuasiInverseHasTerminal F G u v) (QuasiInverseHasProduct F G u v)
  := eq_refl.
Example forward_keeps_functor
  : CartFctToFct (CCCFctToCartFct mixed_forward_ccc_functor) = F
  := eq_refl.
Example inverse_keeps_functor
  : CartFctToFct (CCCFctToCartFct mixed_inverse_ccc_functor) = G
  := eq_refl.
End IndependentLevels.

(** Transport to a different category presentation, using the existing
    double-opposite equivalence and setoid models. Operations must compute
    through the lifted evaluations and Type-valued universal witnesses. *)

(** 使用已有双重反范畴等价和广集模型运输到不同范畴呈现；运算必须穿过提升
    求值及 Type 值泛性质见证计算。 *)

Module TransportComputations.

Definition E
  : SetCat ≃C ((SetCat^op)^op)
  := iso_symm (op_involution SetCat).
Definition TransportedCCC
  := EquivalenceCCC (C := SetCat_CCC) E.

Example transported_pair_computes
  : @pair ((SetCat^op)^op) (hasProduct TransportedCCC)
      BoolS BoolS BoolS id_resp id_resp true = (true, true).
Proof. reflexivity. Qed.

Example transported_eval_computes
  : @Cats.Cat.Exponential.Core.eval ((SetCat^op)^op)
      (hasProduct TransportedCCC) (hasExponential TransportedCCC)
      BoolS BoolS (id_resp, true) = true.
Proof. reflexivity. Qed.

Example transported_curry_computes
  : @curry ((SetCat^op)^op) (hasProduct TransportedCCC)
      (hasExponential TransportedCCC) BoolS BoolS BoolS
      (@Cats.Cat.Product.Core.π2 ((SetCat^op)^op)
        (hasProduct TransportedCCC) BoolS BoolS) false true = true.
Proof. reflexivity. Qed.

Example transported_exponential_inverse_computes
  : (fct_exp (PreservesExp := CCCFct_preservesExp
      (EquivalenceCCCF (C := SetCat_CCC) E)) BoolS BoolS).1
      id_resp true = true.
Proof. reflexivity. Qed.
End TransportComputations.
