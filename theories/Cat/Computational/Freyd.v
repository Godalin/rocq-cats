From Cats Require Export
  Cat.Computational.Arrow.Symmetric
  Cat.Monoidal.Center.

Local Open Scope computation_scope.
Local Open Scope monoidal_scope.

(** * Freyd Categories

    A Freyd category is a computational Arrow over cartesian values. The
    pure functor and the single chosen context action are exactly those of
    the Arrow. Its actual computations are indexed by the value objects;
    the ambient computation category need not have finite products. *)

(** * Freyd 范畴

    Freyd 范畴是笛卡尔值范畴上的计算 Arrow。纯函子和唯一选定的上下文作用沿用
    Arrow 的数据。实际计算以值对象为索引；环境计算范畴不必有有限积。 *)

(** The selected finite products determine the monoidal structure of the
    values. No second choice of tensor or unit, nor an object equality
    witness relating two choices, is stored. *)

(** 选定有限积决定值侧的幺半结构。不另选张量或单位，也不存储连接两套选择的
    对象相等见证。 *)

Definition FreydCat (C K : Cat) `{HC : !HasCart C}
  : Type
  := @Arrow C K (@CartCat_HasMonoidal C HC).

(** The classical view uses the chosen value products and terminal
    object as tensor and unit. The pure inclusion [ArrowPureF] is
    identity on objects. By [arrow_pure_central], its image commutes
    with computations acting on the other factor. [ArrowSymPremonoidal]
    supplies the right action and structural isomorphisms without
    requiring products or unrestricted interchange of computations. *)

(** 经典视图以选定的值积和终对象为张量和单位。[ArrowPureF] 在对象上恒等。
    由 [arrow_pure_central]，纯态射的像与作用在另一因子上的计算可交换。
    [ArrowSymPremonoidal] 给出右作用与结构同构，无需计算侧具有积或
    任意计算满足交换律。 *)

Definition FreydPremonoidal {C K : Cat}
    `{HC : !HasCart C} (A : FreydCat C K)
  : SymPremonoidalCat
  := ArrowSymPremonoidal A.

(** ** Pure Computations in the Center

    Fix cartesian values and a Freyd category. Pure maps exchange
    with every computation, so the pure inclusion factors through
    the center of the indexed computation category. *)

(** ** 中心中的纯计算

    固定笛卡尔值范畴和 Freyd 范畴。纯映射与任意计算交换，因此纯包含函子
    经由按值对象索引的计算范畴的中心分解。 *)

Section PureInclusion.
Context {C K : Cat} `{HC : !HasCart C} (A : FreydCat C K).

Let D := FreydPremonoidal A.
Let J : Fct C D := ArrowPureF A.

(** Both exchange squares follow from the Arrow context laws. *)

(** 两个交换方块都来自 Arrow 的上下文定律。 *)

Definition freyd_pure_central : is_central_fct J
  := λ X Y f, arrow_pure_central A f.

(** Retain the given pure maps with their centrality witnesses. *)

(** 保留给定的纯映射及其中心性见证。 *)

Definition FreydCenterF : Fct C (CenterCat D)
  := CenterLiftF J freyd_pure_central.

(** The original inclusion is recovered by identity components. *)

(** 通过恒等分量恢复原来的包含函子。 *)

Definition FreydCenterIso
  : CenterF D ∘F FreydCenterF ≅N J
  := CenterLiftIso J freyd_pure_central.

(** The tensor of pure computations executes the product map.
    No interchange law for the other computations is used. *)

(** 纯计算的张量执行积映射，无需其他计算满足交换律。 *)

Lemma freyd_center_tensor {X X' Y Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : fmap FreydCenterF (f ⊗ g)%hom
    ≈ fmap FreydCenterF f ⊗ fmap FreydCenterF g.
Proof.
  change (arr[A; (f ⊗ g)%hom]
    ≈ second[A; arr[A; g]; X'] ∘ first[A; arr[A; f]; Y]).
  rewrite arrow_second_arr, arrow_first_arr, <- fmap_comp,
    <- cross_comp, comp_id_l, comp_id_r.
  apply fmap_proper. apply cartesian_tensor_map.
Qed.

(** The object tensor is the chosen product on both sides. *)

(** 两侧的对象张量都是选定的积。 *)

Program Definition FreydCenterTensorN
  : (tensorF ∘F (FreydCenterF ×F FreydCenterF))
    ⇒ (FreydCenterF ∘F tensorF)
  := MakeNat {|nt p := id|} {|nat_naturality := _|}.
Next Obligation.
  destruct X as [x y], Y as [x' y'], f as [f g].
  rewrite comp_id_l, comp_id_r.
  symmetry. exact (freyd_center_tensor f g).
Qed.

(** Precomposing a structural map with the two comparison identities
    leaves it unchanged. *)

(** 结构映射预合成两个恒等比较后保持不变。 *)

Local Lemma center_pre_id {X Y W : CenterCat D}
    (h : Hom (X ⊗ Y) W)
  : h ∘ id ∘ (id[X] ⊗ id[Y]) ≈ h.
Proof. rewrite tensor_map_id, !comp_id_r. reflexivity. Qed.

(** The same cancellation holds after a structural map. *)

(** 结构映射后合成恒等比较时也可消去。 *)

Local Lemma center_post_id {X Y W : CenterCat D}
    (h : Hom W (X ⊗ Y))
  : id ∘ (id[X] ⊗ id[Y]) ∘ h ≈ h.
Proof. rewrite tensor_map_id, !comp_id_l. reflexivity. Qed.

(** The lifted unitors and associator are the pure images of the
    value isomorphisms. Both comparisons are identities. *)

(** 提升后的单位子和结合子就是值侧同构的纯像。两个比较均为恒等态射。 *)

Program Definition FreydCenterLaxMonoidalF
  : LaxMonoidalFct C (CenterCat D)
  := MakeLaxMonoidalFct FreydCenterF
    {|lax_unit := id
    ; lax_tensorN := FreydCenterTensorN
    |}.
Next Obligation.
  exact (center_pre_id (tensor_unitor_l (C := CenterCat D) X).1).
Qed.
Next Obligation.
  exact (center_pre_id (tensor_unitor_r (C := CenterCat D) X).1).
Qed.
Next Obligation.
  pose (h := (tensor_assoc (C := CenterCat D) X Y Z).1).
  etransitivity; [exact (center_pre_id h) |].
  symmetry. exact (center_post_id h).
Qed.

(** Use the identity inverses for the same two comparisons. *)

(** 为同一对比较选取恒等逆。 *)

Program Definition FreydCenterMonoidalF
  : MonoidalFct C (CenterCat D)
  := MonoidalFctOfLaxMonoidalFct FreydCenterLaxMonoidalF
    {|monoidal_unit_iso := iso_refl.2
    ; monoidal_tensor_iso X Y := iso_refl.2
    |}.

Let MC : HasSymMonoidal C := _.
Let MD : HasSymMonoidal (CenterCat D) := _.

(** Symmetry in the center is the pure product swap. *)

(** 中心的对称子就是纯的积交换映射。 *)

Program Definition FreydCenterSymMonoidalF
  : SymMonoidalFct C (CenterCat D)
  := SymMonoidalFctOfMonoidalFct (MC := MC) (MD := MD)
       FreydCenterMonoidalF {|fct_tensor_sym := _|}.
Next Obligation.
  etransitivity; [apply comp_id_r | symmetry; apply comp_id_l].
Qed.

End PureInclusion.
