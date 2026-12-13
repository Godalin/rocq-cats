From Cats Require Export
  Cat.Equivalence.Adjunction.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CatCat
  Cat.Terminal
  Cat.Product.Core
  Cat.Cartesian.Core
  Cat.Functor.Cartesian
  Cat.Limit.Core
  Cat.Limit.Terminal
  Cat.Limit.Product
  Cat.Limit.Equivalence.

Local Open Scope cat_scope.
Local Open Scope hom_scope.

(** * Cartesian Structure along Specified Equivalences

    Empty and pair-shaped limits select the transported terminal and product
    structures. The universal-property proofs are the general limit proofs. *)

(** * 沿指定等价运输笛卡尔结构

    空形状与对象对形状的极限选择运输后的终对象和积结构；泛性质证明即为
    一般极限证明。 *)

Section QuasiInvCartesian.
Context {C D : Cat} {F : Fct C D} {G : Fct D C}
  (u : G ∘F F ≅N IdF) (v : F ∘F G ≅N IdF).

(** Transfer a selected terminal object via the general empty-limit
    construction. No products or exponentials are required. *)

(** 通过一般空极限构造运输选定终对象，无需积或指数。 *)

Definition QuasiInv_HasTerminal `{TC : !HasTerminal C}
  : HasTerminal D
  := EmptyLimitsTerminal
      (HL := QuasiInv_HasLimitsOfShape u v EmptyShape (HL := TerminalLimits)).

(** Transfer selected products via pair-shaped limits, independently of
    terminal or exponential choices. *)

(** 通过对象对形状的极限运输选定积，独立于终对象或指数的选择。 *)

Definition QuasiInv_HasProduct `{PC : !HasProduct C}
  : HasProduct D
  := PairLimitsProduct
      (HL := QuasiInv_HasLimitsOfShape u v PairShape (HL := ProductLimits)).

(** The transported first projection has the expected component formula. *)

(** 运输后的第一投影具有预期的分量公式。 *)

Lemma quasi_inv_product_π1 `{PC : !HasProduct C} (X Y : D)
  : @π1 D QuasiInv_HasProduct X Y
    ≈ v.1 X ∘ fmap F π1[G X,G Y].
Proof. reflexivity. Qed.

(** The second projection uses the same supplied target isomorphism. *)

(** 第二投影使用同一个给定目标同构。 *)

Lemma quasi_inv_product_π2 `{PC : !HasProduct C} (X Y : D)
  : @π2 D QuasiInv_HasProduct X Y
    ≈ v.1 Y ∘ fmap F π2[G X,G Y].
Proof. reflexivity. Qed.

(** Use both choices on [C] to transport finite products and to view
    [F] as a cartesian functor. The target choice remains explicit. *)

(** 使用 [C] 上的两项选择运输有限积，并将 [F] 视为笛卡尔函子。
    目标范畴上的选择保持显式。 *)

Context `{HC : !HasCart C}.

(** The two transported structures share the given category [D]. *)

(** 运输后的两项结构共用给定范畴 [D]。 *)

Definition QuasiInv_HasCart
  : HasCart D
  := MakeHasCart D QuasiInv_HasTerminal QuasiInv_HasProduct.

(** Both terminal and product preservation follow from the constructed
    right adjunction, for arbitrary specified source choices. *)

(** 对任意指定来源选择，终对象和积的保持性都来自构造得到的右伴随。 *)

Program Definition QuasiInv_IsCartF
  : IsCartF F
  :=
  {|IsCartF_preservesTerminal :=
      {|fct_terminal := right_adjoint_preserves_terminal
          (QuasiInvAdj v u) terminal_universal|}
  ; IsCartF_preservesProduct :=
      {|fct_product X Y := right_adjoint_preserves_product
          (QuasiInvAdj v u) product_universal|}
  |}.

(** The bundled view keeps the original functor and preservation witnesses. *)

(** 打包视图保留原函子及保持见证。 *)

Definition QuasiInvCartF
  : @CartFct C D _ _
  := CartFctOfIsCartF F QuasiInv_IsCartF.

End QuasiInvCartesian.

(** ** Transport along a Category Equivalence

    Fix an equivalence. Each construction requests only the source choices
    it transports, leaving the target instances local to the caller. *)

(** ** 沿范畴等价运输

    固定一个等价。各构造只要求待运输的来源选择，目标实例由调用方按需启用。 *)

Section CartesianTransport.
Context {C D : Cat} (e : C ≃C D).

(** The chosen terminal structure transported along an ordinary equivalence. *)

(** 沿通常范畴等价运输的选定终对象结构。 *)

Definition Equivalence_HasTerminal `{TC : !HasTerminal C}
  : HasTerminal D
  := QuasiInv_HasTerminal (fst e.2.2) (snd e.2.2).

(** The chosen product structure transported along that equivalence. *)

(** 沿同一等价运输的选定积结构。 *)

Definition Equivalence_HasProduct `{PC : !HasProduct C}
  : HasProduct D
  := QuasiInv_HasProduct (fst e.2.2) (snd e.2.2).

(** Transport both choices along an equivalence without choosing a target
    instance for subsequent constructions. *)

(** 沿等价运输两项选择，后续构造可自行选用目标上的这份实例。 *)

Definition Equivalence_HasCart `{HC : !HasCart C}
  : HasCart D
  := QuasiInv_HasCart (fst e.2.2) (snd e.2.2).

End CartesianTransport.
