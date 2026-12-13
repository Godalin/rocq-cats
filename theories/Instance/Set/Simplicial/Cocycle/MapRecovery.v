From Cats Require Export
  Instance.Set.Simplicial.Cocycle.CoefficientHomotopy.
From Cats Require Import
  Instance.Set.Simplicial.Cocycle.Finite
  Cat.Chain.

Local Open Scope algebra_scope.
Local Open Scope ordinal_scope.

(** * Recovering Coefficients from Actual Simplicial Maps

    Evaluate the image of each freely labelled triangle. Naturality and
    low-dimensional reconstruction determine the image of every simplex.
    Degeneracies and one tetrahedron then enforce the coefficient laws. *)

(** * 从实际单纯映射恢复系数

    对每个自由标记三角形的像求值。自然性及低维重构确定全部单形的像；退化
    与一个四面体随后强制系数定律。 *)

(** ** Source Shape Calculations

    These constructions use just one coefficient monoid, independently of
    any target model or natural transformation. *)

(** ** 源形状计算

    这些构造仅使用一个系数幺半群，独立于任何目标模型或自然变换。 *)

Section RecoveryShapes.
Universes u p.
Context {M : Monoid}.

(** Restriction to the shape of two composable arrows recovers its label. *)

(** 限制到两条可复合箭头的形状，恢复其标签。 *)

Lemma cocycle_triangle_restrict_value {n : nat}
    (c : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) n)
    {x y z : Ordinal n} (f : (@Hom [Ord n]) x y) (g : (@Hom [Ord n]) y z)
  : two_cocycle_triangle_value_resp
      (Z²(M)[⟦⟨f, g⟩Ch⟧Ch]Δ c) ≈S (lower c)⟦f, g⟧₂.
Proof. cbn. apply two_cocycle_triangle_proper; exact tt. Qed.

(** The four labels x, y, xy and the unit encode multiplication. *)

(** 四个标签 x、y、xy 及单位元编码乘法。 *)

Program Definition CocycleMultiplicationTetrahedron (x y : M)
  : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) 3
  := {|lower := TetrahedronTwoCocycle x y (x ⋅ y) 1 _|}.
Next Obligation. symmetry. apply mul_unit_r. Qed.

End RecoveryShapes.

(** ** Triangle Detection

    Fix coefficient monoids, independent ambient value sizes and an
    actual natural transformation. No Kan or group assumptions are made. *)

(** ** 三角形检测

    固定系数幺半群、独立环境值大小及实际自然变换，不要求 Kan 或群假设。 *)

Section Recovery.
Universes u p.
Context {M N : Monoid}
    (a : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)).

(** Read the coefficient of the image of the labelled triangle. *)

(** 读取标记三角形之像的系数。 *)

Program Definition cocycle_recovered_coefficient_resp : M →r N
  := {|func x := two_cocycle_triangle_value_resp (a 2 (two_cocycle_triangle_resp x))|}.
Next Obligation.
  intros x y E.
  apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
  apply (@func_proper _ _ (a 2)).
  exact (@func_proper _ _ (two_cocycle_triangle_resp (M := M)) _ _ E).
Qed.

(** Naturality identifies every image label with its recovered coefficient. *)

(** 自然性将每个像标签识别为其恢复系数。 *)

Lemma cocycle_recovered_triangle {n : nat}
    (c : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) n)
    {x y z : Ordinal n} (f : (@Hom [Ord n]) x y) (g : (@Hom [Ord n]) y z)
  : cocycle_recovered_coefficient_resp (lower c)⟦f, g⟧₂ ≈S
      (lower (a n c))⟦f, g⟧₂.
Proof.
  pose (t := ⟦⟨f, g⟩Ch⟧Ch).
  transitivity (two_cocycle_triangle_value_resp
    (a 2 (Z²(M)[t]Δ c))).
  - apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
    apply (@func_proper _ _ (a 2)).
    transitivity (two_cocycle_triangle_resp
      (two_cocycle_triangle_value_resp (Z²(M)[t]Δ c))).
    + apply (@func_proper _ _ (two_cocycle_triangle_resp (M := M))).
      symmetry. apply cocycle_triangle_restrict_value.
    + apply two_cocycle_triangle_η.
  - transitivity (two_cocycle_triangle_value_resp
      (Z²(N)[t]Δ (a n c))).
    + apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
      exact (nat_naturality a t c).
    + cbn. apply two_cocycle_triangle_proper; exact tt.
Qed.

(** Degenerate triangles force preservation of the coefficient unit. *)

(** 退化三角形强制保持系数单位。 *)

Lemma cocycle_recovered_unit : cocycle_recovered_coefficient_resp 1 ≈S (1 : N).
Proof.
  transitivity (two_cocycle_triangle_value_resp
    (a 2 (two_cocycle_simplex_unit (M := M) 2))).
  - apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
    apply (@func_proper _ _ (a 2)).
    exact (two_cocycle_triangle_η (two_cocycle_simplex_unit (M := M) 2)).
  - transitivity (two_cocycle_triangle_value_resp
      (a 2 (s[Z²(M); 1; fin_first] (two_cocycle_simplex_unit 1%nat)))).
    + apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
      apply (@func_proper _ _ (a 2)). symmetry. apply two_cocycle_degenerate_one.
    + transitivity (two_cocycle_triangle_value_resp
        (s[Z²(N); 1; fin_first] (a 1%nat (two_cocycle_simplex_unit 1%nat)))).
      * apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
        exact (nat_naturality a σ[1; fin_first] (two_cocycle_simplex_unit 1%nat)).
      * transitivity (two_cocycle_triangle_value_resp
          (two_cocycle_simplex_unit (M := N) 2)).
        -- apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
           apply two_cocycle_degenerate_one.
        -- reflexivity.
Qed.

(** Naturality and triangle reconstruction also compare every restricted
    triangle with the recovered coefficient action. *)

(** 自然性与三角形重构也将每个限制三角形与恢复的系数作用比较。 *)

Lemma cocycle_recovered_restriction {n : nat} (t : (@Hom Δ) 2 n)
    (c : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) n)
  : cocycle_recovered_coefficient_resp
      (two_cocycle_triangle_value_resp (Z²(M)[t]Δ c)) ≈S
    two_cocycle_triangle_value_resp (Z²(N)[t]Δ (a n c)).
Proof.
  transitivity (two_cocycle_triangle_value_resp (a 2 (Z²(M)[t]Δ c))).
  - apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
    apply (@func_proper _ _ (a 2)). apply two_cocycle_triangle_η.
  - apply (@func_proper _ _ (two_cocycle_triangle_value_resp (M := N))).
    exact (nat_naturality a t c).
Qed.

(** The target tetrahedron equation forces multiplicativity of recovery. *)

(** 目标四面体方程强制恢复作用的乘法性。 *)

Lemma cocycle_recovered_mul (x y : M)
  : cocycle_recovered_coefficient_resp (x ⋅ y) ≈S
      cocycle_recovered_coefficient_resp x ⋅ cocycle_recovered_coefficient_resp y.
Proof.
  pose (T := (CocycleMultiplicationTetrahedron x y :
    (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) 3)).
  pose proof (cocycle_recovered_restriction δ[2; fin_first] T) as E0.
  pose proof (cocycle_recovered_restriction δ[2; fin_first⁺] T) as E1.
  pose proof (cocycle_recovered_restriction δ[2; fin_first⁺⁺] T) as E2.
  pose proof (cocycle_recovered_restriction δ[2; fin_first⁺⁺⁺] T) as E3.
  pose proof (two_cocycle_face_equation (a 3 T)) as E.
  rewrite <- E0, <- E1, <- E2, <- E3 in E.
  change (cocycle_recovered_coefficient_resp x ⋅ cocycle_recovered_coefficient_resp y ≈S
    cocycle_recovered_coefficient_resp (x ⋅ y) ⋅ cocycle_recovered_coefficient_resp 1) in E.
  rewrite cocycle_recovered_unit, mul_unit_r in E. symmetry. exact E.
Qed.

(** Package the native recovered map using the existing one-object
    categories. Its operations remain transparent. *)

(** 使用已有单对象范畴包装原生恢复映射，其运算保持透明。 *)

Program Definition CocycleRecoveredF : Fct B(M) B(N)
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ f := cocycle_recovered_coefficient_resp f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation.
  intros f g E. exact (@func_proper _ _ cocycle_recovered_coefficient_resp _ _ E).
Qed.
Next Obligation. apply cocycle_recovered_unit. Qed.
Next Obligation. apply cocycle_recovered_mul. Qed.

(** Every actual natural transformation is recovered, in natural equality. *)

(** 每个实际自然变换都在自然相等下被恢复。 *)

Lemma cocycle_map_recovery_η : CocycleCoefficientN CocycleRecoveredF ≈N a.
Proof.
  intros n c. refine {|lower := _|}.
  intros x y z f g. apply cocycle_recovered_triangle.
Qed.

End Recovery.


(** ** The Coefficient Round Trip

    Compare recovered coefficient functors by their arrow action and a
    natural isomorphism with unit components, never by record equality. *)

(** ** 系数方向往返

    通过箭头作用及单位分量的自然同构比较恢复系数函子，不使用记录相等。 *)

Section CoefficientRoundTrip.
Universes u p.
Context {M N : Monoid} (F : Fct B(M) B(N)).
Let A : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N)
  := CocycleCoefficientN F.

(** Recovered arrows agree with the originally selected coefficient action. *)

(** 恢复箭头等于原来选定的系数作用。 *)

Lemma cocycle_map_recovery_β (x : M)
  : @fmap _ _ (CocycleRecoveredF A) tt tt x ≈S @fmap _ _ F tt tt x.
Proof.
  transitivity (@fmap _ _ F tt tt
    (two_cocycle_triangle_value_resp (two_cocycle_triangle_resp x))).
  - exact (cocycle_coefficient_triangle_value F
      (two_cocycle_triangle_resp (M := M) x)).
  - apply (@fmap_proper _ _ _ _ (isFct F) tt tt).
    exact (two_cocycle_triangle_β (M := M) x).
Qed.

(** The unit arrows give the comparison natural transformation. *)

(** 单位箭头给出比较自然变换。 *)

Program Definition CocycleRecoveryComparisonN : CocycleRecoveredF A ⇒ F
  := MakeNat {|nt _ := (1 : N)|} {|nat_naturality := _|}.
Next Obligation.
  destruct X, Y.
  change ((1 : N) ⋅ @fmap _ _ (CocycleRecoveredF A) tt tt f ≈S
    @fmap _ _ F tt tt f ⋅ 1).
  rewrite mul_unit_l, mul_unit_r. apply cocycle_map_recovery_β.
Qed.

(** Retain the unit inverse components and both pointwise inverse laws. *)

(** 保留单位逆分量及两条逐点逆律。 *)

Definition cocycle_recovery_coefficient_iso : CocycleRecoveredF A ≅N F.
Proof.
  exists CocycleRecoveryComparisonN. intro x. exists (1 : N). split;
    change ((1 : N) ⋅ 1 ≈S 1); apply mul_unit_l.
Defined.

End CoefficientRoundTrip.

(** ** Rigidity of All Actual Maps

    Every actual map is coefficient-induced in natural equality. Therefore
    the existing sphere invariant detects the entire generated map relation. *)

(** ** 全部实际映射的刚性

    每个实际映射都在自然相等下由系数诱导，因此已有球面不变量检测整个生成映射关系。 *)

Lemma cocycle_all_map_homotopy_iff@{u p +} {M N : Monoid}
    (a b : (Z²(M) : Fct (Δ^op) SetCat@{u p _ _}) ⇒ Z²(N))
  : ((a : CocycleHomotopyMapS (M := N) (Z²(M))) ≈S b) ↔ a ≈N b.
Proof.
  split.
  - intro E. transitivity (CocycleCoefficientN (CocycleRecoveredF a)).
    + symmetry. apply cocycle_map_recovery_η.
    + transitivity (CocycleCoefficientN (CocycleRecoveredF b)).
      * apply (snd (cocycle_coefficient_eq_iff _ _)). intro x.
        exact (@func_proper _ _
          (cocycle_homotopy_evaluation_resp (M := N)
            (two_cocycle_simplex_unit (M := M) 0)
            (cocycle_two_sphere_resp (M := M) x)) _ _ E).
      * apply cocycle_map_recovery_η.
  - apply cocycle_homotopy_map_eq.
Qed.
