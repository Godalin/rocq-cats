From Cats Require Export
  Cat.Monoidal.Monoidal.

Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** * Bifunctors and Separate Tensoring *)

(** * 双函子与分别张量 *)

(** The pentagon for a specified joint associator on a tensor bifunctor. *)

(** 给定张量双函子和联合结合子的五边形。 *)

Definition is_tensor_pentagon {C : Cat}
    (T : Fct (C ×C C) C) (A : Tensor3LF T ≅N Tensor3RF T)
  : Type
  := ∀ W X Y Z : C,
    A.1 ((W, X), T (Y, Z)) ∘ A.1 ((T (W, X), Y), Z)
    ≈ fmap (AtLF T W) (A.1 ((X, Y), Z))
      ∘ (A.1 ((W, T (X, Y)), Z)
          ∘ fmap (AtRF T Z) (A.1 ((W, X), Y))).

Arguments is_tensor_pentagon {_} _ _.

(** ** Separate Actions from a Bifunctor

    Fix a tensor bifunctor on a category. Recover its two separate actions
    and compare their assembled map with the supplied bifunctor action. *)

(** ** 从双函子得到分别作用

    固定张量双函子，恢复两侧作用，并将组装映射与原双函子作用比较。 *)

Section TensorAssembly.
Context {C : Cat} (T : Fct (C ×C C) C).

(** Fixing either argument of [T] already gives a functor. Reuse its
    arrow map and laws for the corresponding tensor action. *)

(** 固定 [T] 的任一参数就得到一个函子。两侧张量作用直接复用相应函子的
    态射映射及其定律。 *)

#[local] Instance Bifct_HasBinoidal
  : HasBinoidal C
  :=
  {|tensor X Y := T (X, Y)
  ; tensor_l X Y Z := fmap (AtLF T Z)
  ; tensor_r X Y Z := fmap (AtRF T Z)
  ; isBinoidalL Z := isFct (AtLF T Z)
  ; isBinoidalR Z := isFct (AtRF T Z)
  |}.

(** The complete bundle retains this exact category and chosen extension. *)

(** 完整打包保留同一范畴及选定扩展。 *)

Definition BifctBinoidalCat
  : BinoidalCat
  := MakeBinoidalCat C _.

(** Ordered context actions recover the given bifunctor's arrow map
    in specified hom equality, without equality of functor records. *)

(** 有序上下文作用在指定 Hom 相等下恢复给定双函子的态射映射，不比较函子记录。 *)

Lemma bifct_sequence {X X' Y Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : tensor_sequence f g ≈ fmap T (f, g).
Proof.
  change (fmap T (id[X'], g) ∘ fmap T (f, id[Y])
    ≈ fmap T (f, g)).
  rewrite <- fmap_comp. apply fmap_proper.
  split; [apply comp_id_l | apply comp_id_r].
Qed.

(** ** Recovering Interchange from a Bifunctor

    Use the separate actions of a supplied tensor bifunctor. Its
    functoriality gives their interchange and compares the recovered
    bifunctor with the original. *)

(** ** 从双函子恢复交换律

    由函子性导出两侧作用的交换律，并将恢复的双函子与原双函子比较。 *)

(** Both orders compose to the same pair of arrows in the product category. *)

(** 两种次序在积范畴中复合得到同一对态射。 *)

Global Program Instance Bifct_IsMagmoidal
  : IsMagmoidal C
  := {|tensor_interchange := _|}.
Next Obligation.
  change (fmap T (f, id[Y']) ∘ fmap T (id[X], g)
    ≈ fmap T (id[X'], g) ∘ fmap T (f, id[Y])).
  rewrite <- !fmap_comp.
  apply fmap_proper. split; rewrite comp_id_l, comp_id_r; reflexivity.
Qed.

(** Compare the reconstructed tensor functor with the supplied one by
    identity components, rather than equality of their records. *)

(** 用恒等分量比较重建张量函子与给定函子，不要求其记录相等。 *)

Program Definition BifctTensorN
  : tensorF ⇒ T
  := MakeNat {|nt p := _|} {|nat_naturality := _|}.
Next Obligation. destruct p as [X Y]. exact id. Defined.
Next Obligation.
  destruct X as [X1 X2], Y as [Y1 Y2], f as [f g].
  rewrite comp_id_l, comp_id_r. apply bifct_sequence.
Qed.

(** Both comparison directions compute to identities on each object pair. *)

(** 对每个对象对，两个比较方向都计算为恒等。 *)

Definition BifctTensorIso
  : tensorF ≅N T.
Proof.
  exists BifctTensorN. intros [X Y].
  exists id. split; apply comp_id_l.
Defined.

(** ** Associativity without a Unit

    Fix a joint associator and its pentagon. Naturality in each position
    follows by holding the other two arrows at their identities. *)

(** ** 不带单位的结合性

    固定联合结合子及其五边形。将另两条态射固定为恒等，即得各位置的自然性。 *)

Section Associativity.
Context (A : Tensor3LF T ≅N Tensor3RF T)
  (Hp : is_tensor_pentagon T A).

(** The last-variable family stores the original maps and inverses.
    The remaining directions constrain these same components. *)

(** 最后变量族保存原映射及逆，其他方向约束同一组分量。 *)

Program Definition Bifct_HasTensorAssoc
  : HasTensorAssoc C
  :=
  {|TensorAssocRIso X Y :=
    (MakeNat {|nt Z := A.1 ((X, Y), Z)|} {|nat_naturality := _|};
      λ Z, A.2 ((X, Y), Z))
  ; isTensorAssoc :=
    {|assoc_natural_l Y Z :=
      {|nat_iso_naturality X X' f := _|}
    ; assoc_natural_m X Z :=
      {|nat_iso_naturality Y Y' g := _|}
    ; assoc_central X Y Z := tensor_arrow_central _
    ; assoc_pentagon := Hp
    |}
  |}.
Next Obligation.
  pose proof (nat_naturality A.1 (@id (C ×C C) (X, Y), f)) as H.
  cbn in H. etransitivity; [| exact H].
  apply comp_proper; [reflexivity |].
  apply fmap_proper. split;
    [symmetry; exact (fmap_id (obj := T)) | reflexivity].
Qed.
Next Obligation.
  pose proof (nat_naturality A.1 (prod_cat_hom (f, id[Y]), id[Z])) as H.
  cbn in H. etransitivity; [exact H |].
  apply comp_proper; [| reflexivity].
  apply fmap_proper. split;
    [reflexivity | exact (fmap_id (obj := T))].
Qed.
Next Obligation.
  exact (nat_naturality A.1 (prod_cat_hom (id[X], g), id[Z])).
Qed.

End Associativity.

(** * Structural Choices from a Tensor Bifunctor

    Restrict joint natural isomorphisms to the separate tensor actions.
    Associativity and unitors can be constructed independently. Their
    combination uses only the triangle connecting the supplied choices. *)

(** * 从张量双函子得到结构选择

    将联合自然同构限制到分别张量作用上。结合性与单位子可独立构造；组合时
    只使用连接给定选择的三角形。 *)

(** ** Unit Choices without an Associator

    Fix a unit object and two unitors. The action functors compute to the
    partial applications of [T], so the isomorphisms can be used directly. *)

(** ** 不带结合子的单位选择

    固定单位对象和两个单位子。两侧作用函子按定义就是 [T] 的部分应用，
    因而可以直接使用给定的自然同构。 *)

Section Unit.
Context (I : C)
  (L : AtLF T I ≅N IdF) (R : AtRF T I ≅N IdF).

(** No associativity or coherence with an associator is needed here. *)

(** 此处无需结合性或与结合子的相干性。 *)

Definition Bifct_HasTensorUnitors
  : HasTensorUnitors C
  :=
  {|tensor_unit := I
  ; TensorUnitorLIso := L
  ; TensorUnitorRIso := R
  ; isTensorUnitors :=
    {|unitor_l_central X := tensor_arrow_central _
    ; unitor_r_central X := tensor_arrow_central _
    |}
  |}.

End Unit.

(** ** Assembly from a Tensor Bifunctor

    Assemble the interface and the complete category from the same
    components. The associator and unitors are selected only within this
    section: the underlying category alone cannot determine them. *)

(** ** 从张量双函子装配

    用同一组组件装配接口和完整范畴。结合子和单位子的选择仅在本节内生效：
    仅凭底层范畴无法确定它们。 *)

Section Compatibility.
Context (I : C) (A : Tensor3LF T ≅N Tensor3RF T)
  (L : AtLF T I ≅N IdF) (R : AtRF T I ≅N IdF)
  (Hp : is_tensor_pentagon T A)
  (Ht : ∀ X Y : C,
    fmap (AtLF T X) (L.1 Y) ∘ A.1 ((X, I), Y)
      ≈ fmap (AtRF T Y) (R.1 X)).

(** Use the supplied associator in this assembly. *)

(** 在此次装配中使用给定的结合子。 *)

#[local] Instance Selected_HasTensorAssoc
  : HasTensorAssoc C
  := Bifct_HasTensorAssoc A Hp.

(** Use the supplied unit and unitors on the same tensor. *)

(** 在同一张量上使用给定的单位对象与单位子。 *)

#[local] Instance Selected_HasTensorUnitors
  : HasTensorUnitors C
  := Bifct_HasTensorUnitors I L R.

(** The supplied triangle relates these exact choices. *)

(** 给定的三角形律连接上述同一组选择。 *)

#[local] Instance Bifct_IsPremonoidal
  : IsPremonoidal C
  := {|tensor_triangle := Ht|}.

(** Name the monoidal interface assembled on the original category. *)

(** 为在原范畴上装配的幺半接口命名。 *)

Definition Bifct_HasMonoidal
  : HasMonoidal C
  := _.

(** Pack the original category with the same chosen components. *)

(** 用同一组选定组件打包原范畴。 *)

Definition BifctMonoidalCat
  : MonoidalCat
  := MakeMonoidalCat C _ _ _ _ _.

End Compatibility.
End TensorAssembly.
