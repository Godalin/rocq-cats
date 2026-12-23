From Cats Require Export Data.Bool.CocycleCoefficients.
From Cats.Set.Simplicial Require Export Cocycle.CoefficientHomotopy.
From Cats.Set Require Import
  Subset.

(** * The Two Classes of Boolean Coefficient Maps

    Classify only the homotopy-saturated image of coefficient-induced
    endomorphisms. Representatives remain actual simplicial maps, and
    membership retains a coefficient functor and a generated homotopy
    witness. Exhaustivity among all simplicial self-maps is established
    separately by coefficient recovery. *)

(** * Boolean 系数映射的两个类

    这里只分类系数诱导自映射的同伦饱和像。代表仍是实际单纯映射，隶属保留
    一个系数函子及生成同伦见证。像在全部单纯自映射中的穷尽性由独立的系数恢复定理证明。 *)

(** The saturated image inherits generated map equality and keeps its
    Type-valued membership data without comparing those witnesses. *)

(** 饱和像继承生成映射相等，并保留 Type 值隶属数据，不比较这些见证。 *)

Definition BoolCoefficientMapClassS : SetC
  := SubsetS (CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel)
      (λ f, ∃ F : Fct B(BoolS_Monoid) B(BoolS_Monoid),
        (CocycleCoefficientN F :
          CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel) ≈S f).

(** A Boolean monoid endofunctor is determined on arrows by its value at
    true; its value at false is forced by identity preservation. *)

(** Boolean 幺半群自函子的箭头作用由 true 处的值确定；false 处的值由保恒等律强制。 *)

Lemma bool_coefficient_action (F : Fct B(BoolS_Monoid) B(BoolS_Monoid))
    (a : BoolS)
  : @fmap _ _ F tt tt a = andb a (@fmap _ _ F tt tt true).
Proof.
  destruct a; [reflexivity |].
  exact (@fmap_id _ _ _ _ (isFct F) tt).
Qed.

(** Select identity for true and the existing collapse map for false. *)

(** true 选取恒等，false 选取已有塌缩映射。 *)

Definition BoolCoefficientRepresentativeN (b : bool)
  : BoolCocycleModel ⇒ BoolCocycleModel
  := if b then IdN else BoolCocycleCollapseN.

(** Retain a coefficient functor realizing each chosen representative. *)

(** 保留实现每个选定代表的系数函子。 *)

Definition BoolCoefficientChoiceF (b : bool)
  : Fct B(BoolS_Monoid) B(BoolS_Monoid)
  := if b then IdF else BoolCollapseF.

(** Every coefficient-induced map agrees, under generated homotopy, with
    the representative specified by its true coefficient. *)

(** 每个系数诱导映射都在生成同伦下等于由其 true 系数指定的代表。 *)

Lemma bool_coefficient_representative
    (F : Fct B(BoolS_Monoid) B(BoolS_Monoid))
  : (CocycleCoefficientN F :
      CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel) ≈S
    BoolCoefficientRepresentativeN (@fmap _ _ F tt tt true).
Proof.
  destruct (@fmap _ _ F tt tt true) eqn:E;
    cbn [BoolCoefficientRepresentativeN].
  - transitivity (CocycleCoefficientN (IdF :
      Fct B(BoolS_Monoid) B(BoolS_Monoid))).
    + apply (snd (cocycle_coefficient_homotopy_iff _ _)).
      intro a. rewrite (bool_coefficient_action F a), E. destruct a; reflexivity.
    + apply cocycle_homotopy_map_eq. apply cocycle_coefficient_id.
  - apply (snd (cocycle_coefficient_homotopy_iff _ _)).
    intro a. rewrite (bool_coefficient_action F a), E. destruct a; reflexivity.
Qed.

(** Read the existing nonzero sphere invariant of the underlying map. *)

(** 读取底层映射在已有非零球面上的不变量。 *)

Program Definition bool_coefficient_class_value_resp
  : BoolCoefficientMapClassS →r BoolS
  := MakeFunS_resp
    {|resp_func x := cocycle_homotopy_evaluation_resp (M := BoolS_Monoid)
        (two_cocycle_simplex_unit 0) bool_cocycle_sphere x.1
    |}.
Next Obligation.
  intros x y E.
  exact (func_proper
    (cocycle_homotopy_evaluation_resp (M := BoolS_Monoid)
      (two_cocycle_simplex_unit 0) bool_cocycle_sphere) _ _ E).
Qed.

(** Keep the selected representative and coefficient functor as transparent
    data. Only the membership equality is a proof. *)

(** 将选定代表及系数函子保留为透明数据，只有隶属相等是证明。 *)

Program Definition bool_coefficient_class_resp
  : BoolS →r BoolCoefficientMapClassS
  := MakeFunS_resp
    {|resp_func b :=
        (BoolCoefficientRepresentativeN b; (BoolCoefficientChoiceF b; _))
    |}.
Next Obligation.
  destruct b; apply cocycle_homotopy_map_eq;
    [apply cocycle_coefficient_id | reflexivity].
Qed.

(** The chosen representative computes to its specified coefficient. *)

(** 选定代表计算为其指定系数。 *)

Lemma bool_coefficient_class_β (b : BoolS)
  : bool_coefficient_class_value_resp (bool_coefficient_class_resp b) = b.
Proof. destruct b; reflexivity. Qed.

(** Every retained representative is equal to the one selected by its
    invariant, using the supplied membership witness, not choice. *)

(** 使用给定隶属见证而非选择原理，每个保留代表都等于其不变量选定的代表。 *)

Lemma bool_coefficient_class_η (x : BoolCoefficientMapClassS)
  : bool_coefficient_class_resp (bool_coefficient_class_value_resp x) ≈S x.
Proof.
  destruct x as [f [F E]].
  assert (V : bool_coefficient_class_value_resp (f; (F; E)) =
      @fmap _ _ F tt tt true).
  { symmetry. exact (func_proper
      (cocycle_homotopy_evaluation_resp (M := BoolS_Monoid)
        (two_cocycle_simplex_unit 0) bool_cocycle_sphere) _ _ E). }
  transitivity (bool_coefficient_class_resp (@fmap _ _ F tt tt true)).
  - exact (func_proper bool_coefficient_class_resp _ _ V).
  - change ((BoolCoefficientRepresentativeN (@fmap _ _ F tt tt true) :
      CocycleHomotopyMapS (M := BoolS_Monoid) BoolCocycleModel) ≈S f).
    transitivity (CocycleCoefficientN F).
    + symmetry. apply bool_coefficient_representative.
    + exact E.
Qed.

(** Independent common lifts package both transparent directions as an
    actual setoid isomorphism; no quotient of representatives is formed. *)

(** 独立的共同提升将两个透明方向包装为实际广集同构，不构造代表的商。 *)

Definition bool_coefficient_class_iso@{u p +}
  : LiftS@{_ _ u p} BoolCoefficientMapClassS ≅[SetCat@{u p _ _}]
      LiftS@{_ _ u p} BoolS.
Proof.
  exists (bool_coefficient_class_value_resp^↑S), (bool_coefficient_class_resp^↑S).
  split.
  - intros [x]. exact {|lower := bool_coefficient_class_η x|}.
  - intros [b]. exact {|lower := bool_coefficient_class_β b|}.
Defined.
