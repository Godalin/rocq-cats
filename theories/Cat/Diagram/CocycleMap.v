From Cats Require Export
  Cat.Diagram.Cocycle
  Algebra.Monoid.Category.

Local Open Scope algebra_scope.

(** * Changing Cocycle Coefficients

    A functor between the single-object categories of two monoids supplies
    a respectful coefficient map preserving unit and multiplication. Apply
    that same arrow map to every triangle. No commutativity or inverses
    are required, and no separate algebra-morphism hierarchy is introduced. *)

(** * 改变 Cocycle 系数

    两个幺半群的单对象范畴之间的函子给出保持单位与乘法的保相等系数映射。
    对每个三角形应用同一箭头映射，无须交换性或逆，也不引入独立的代数态射层次。 *)

(** ** Coefficient Action

    Fix the shape category and the supplied coefficient functor. The
    native label map is transparent; its preservation laws remain witnesses. *)

(** ** 系数作用

    固定形状范畴及给定系数函子。原生标签映射保持透明，保持律保留为见证。 *)

Section CoefficientAction.
Context {J : Cat} {M N : Monoid} (F : Fct B(M) B(N)).

(** Map triangle labels using the selected coefficient arrow action. *)

(** 使用选定系数箭头作用映射三角形标签。 *)

Program Definition TwoCocycleMap (c : TwoCocycle J M)
  : TwoCocycle J N
  :=
  {|two_cocycle_triangle x y z f g := @fmap _ _ F tt tt c⟦f, g⟧₂
  |}.
Next Obligation.
  intros f f' Hf g g' Hg. apply (@fmap_proper _ _ _ _ (isFct F) tt tt).
  exact (@two_cocycle_triangle_proper J M c x y z f f' Hf g g' Hg).
Qed.
Next Obligation.
  transitivity (@fmap _ _ F tt tt 1).
  - apply (@fmap_proper _ _ _ _ (isFct F) tt tt). exact (@two_cocycle_unit_l J M c x y f).
  - exact (@fmap_id _ _ _ _ (isFct F) tt).
Qed.
Next Obligation.
  transitivity (@fmap _ _ F tt tt 1).
  - apply (@fmap_proper _ _ _ _ (isFct F) tt tt). exact (@two_cocycle_unit_r J M c x y f).
  - exact (@fmap_id _ _ _ _ (isFct F) tt).
Qed.
Next Obligation.
  transitivity (@fmap _ _ F tt tt (c⟦f, g⟧₂ ⋅ c⟦g ∘ f, h⟧₂)).
  - symmetry. apply (@fmap_comp _ _ _ _ (isFct F) tt tt tt).
  - transitivity (@fmap _ _ F tt tt (c⟦g, h⟧₂ ⋅ c⟦f, h ∘ g⟧₂)).
    + apply (@fmap_proper _ _ _ _ (isFct F) tt tt). exact (@two_cocycle_tetrahedron J M c x y z w f g h).
    + apply (@fmap_comp _ _ _ _ (isFct F) tt tt tt).
Qed.

(** The action respects the specified pointwise cocycle equality. *)

(** 作用保持指定的逐点 cocycle 相等。 *)

Program Definition two_cocycle_map_resp
  : TwoCocycleS (J := J) (M := M) →r TwoCocycleS (J := J) (M := N)
  := MakeFunS_resp {|resp_func := TwoCocycleMap|}.
Next Obligation. intros c d E x y z f g. apply (@fmap_proper _ _ _ _ (isFct F) tt tt). apply E. Qed.

End CoefficientAction.

(** Coefficient change commutes with shape pullback, without comparing
    any stored law records. *)

(** 系数变化与形状拉回交换，不比较任何所存定律记录。 *)

Lemma two_cocycle_map_pullback {I J : Cat} {M N : Monoid}
    (F : Fct B(M) B(N)) (H : Fct I J) (c : TwoCocycle J M)
  : TwoCocycleEq (TwoCocycleMap F (TwoCocyclePullback H c))
      (TwoCocyclePullback H (TwoCocycleMap F c)).
Proof. intros x y z f g. reflexivity. Qed.



(** ** Functorial Laws

    Identity and composite coefficient functors act as expected on labels.
    These equations compare cocycles, not functors or preservation records. *)

(** ** 函子性定律

    恒等及复合系数函子按预期作用于标签。下述方程比较 cocycle，不比较函子或保持性记录。 *)

Section FunctorialLaws.
Context {J : Cat}.

(** Identity coefficients leave every cocycle unchanged. *)

(** 恒等系数作用保持每个 cocycle。 *)

Lemma two_cocycle_map_id {M : Monoid} (c : TwoCocycle J M)
  : TwoCocycleEq (TwoCocycleMap (IdF : Fct B(M) B(M)) c) c.
Proof. intros x y z f g. reflexivity. Qed.

(** Composite coefficient functors act by successive coefficient maps. *)

(** 复合系数函子通过依次改变系数起作用。 *)

Lemma two_cocycle_map_comp {M N P : Monoid}
    (F : Fct B(M) B(N)) (G : Fct B(N) B(P)) (c : TwoCocycle J M)
  : TwoCocycleEq (TwoCocycleMap (G ∘F F) c)
      (TwoCocycleMap G (TwoCocycleMap F c)).
Proof. intros x y z f g. cbn. destruct (fobj F tt). reflexivity. Qed.

End FunctorialLaws.
