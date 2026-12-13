From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
From Cats Require Import
  Instance.Set.Core
  Instance.Set.Fam.Core
  Instance.Set.Fam.Fixed.

(** * The Category of Coherent Families *)

(** * 相干族的范畴 *)

(** A base setoid together with a coherent family over it. *)

(** 基底广集及其上的相干族。 *)

Minks.Mixin HasFamily (X : SetC)
  := { famC_fam :> FamS X }.

(** A bundled family acts as its base in types and as its fibers on indices. *)

(** 打包后的族可用作基底类型，也可作用于指标以取得纤维。 *)

Minks.Struct FamC@{u p l v q}
  over baseSet : SetC@{u p}
  with  hasFamily as hasFamily : HasFamily@{u p l v q}.

Coercion hasFamily : FamC >-> HasFamily.

(** Reindex the target along the base map. The remaining data is exactly
    a fixed-base morphism, with its transport law. *)

(** 沿基底映射重索引目标族。剩余数据恰是一个固定基底的态射及其运输律。 *)

Minks.Mixin HasFiberMap (U V : FamC) (f : U →r V)
  := { fiber_map : U →Fam V[f]S }.

(** A morphism acts on the base by application and on fibers by [fiber_map]. *)

(** 态射通过函数应用作用于基底，通过 [fiber_map] 作用于纤维。 *)

Minks.Struct FamF (U V : FamC)
  over baseMap : FunS_resp U V
  with  hasFiberMap as hasFiberMap : HasFiberMap [U, V, baseMap].

Arguments MakeFamF {_ _} _ _.
Arguments FamFToFunS_resp {_ _} _.
Arguments hasFiberMap {_ _} _.
Arguments fiber_map {_ _ _} _.

Coercion hasFiberMap : FamF >-> HasFiberMap.

(** Base maps are compared pointwise. Their witnesses transport the fiber
    outputs into the same fiber; law proofs are not compared. *)

(** 基底映射逐点比较，其见证把纤维输出运输到同一纤维；不比较定律证明。 *)

Definition FamFEq {U V : FamC} (f g : FamF U V)
  := ∃ p : f ≈f g,
    ∀ x (a : U x),
      transpS V (p x) (fiber_map f x a) ≈S fiber_map g x a.

(** [FamFEq] is an equivalence relation. *)

(** [FamFEq] 是等价关系。 *)

Global Instance FamFEq_Equivalence {U V}
  : Equivalence (@FamFEq U V).
Proof.
  split.
  - intros f. exists (λ x, reflS (x := f x)).
    intros x a. apply transpS_id.
  - intros f g [p Hp].
    assert (q : g ≈f f).
    { intros x. symmetry. exact (p x). }
    exists q. intros x a.
    transitivity (transpS V (q x) (transpS V (p x) (fiber_map f x a))).
    + apply func_proper. symmetry. exact (Hp x a).
    + apply transpS_inv.
  - intros f g h [p Hp] [q Hq].
    assert (r : f ≈f h).
    { intros x. transitivity (g x); [exact (p x) | exact (q x)]. }
    exists r. intros x a.
    transitivity (transpS V (q x) (transpS V (p x) (fiber_map f x a))).
    + apply transpS_comp.
    + transitivity (transpS V (q x) (fiber_map g x a)).
      * apply func_proper. exact (Hp x a).
      * exact (Hq x a).
Defined.

(** ** Identity and Composition *)

(** ** 恒等与复合 *)

(** The identity base map and identity fiber maps form the identity family
    morphism. *)

(** 恒等基底映射与恒等纤维映射组成恒等族态射。 *)

Definition fam_id {U : FamC}
  : FamF U U
  := MakeFamF id_resp {|fiber_map := fam_map_reindex_id U|}.

(** Pull a fiber map back along [f] and compare successive reindexings
    with reindexing along the composite. *)

(** 沿 [f] 拉回纤维映射，并将逐次重索引与沿复合映射的重索引比较。 *)

Definition fiber_map_over {X : SetC} {U V : FamC} (φ : FamF U V) (f : X →r U)
  : U[f]S →Fam V[φ ∘r f]S
  := V⟨φ, f⟩Fam ∘Fam fam_map_reindex f (fiber_map φ).

(** Compose base maps and the corresponding fiber maps of family morphisms. *)

(** 复合族态射的基底映射及对应纤维映射。 *)

Definition fam_comp {U V W : FamC} (g : FamF V W) (f : FamF U V)
  : FamF U W
  := MakeFamF (g ∘r f) {|fiber_map := fiber_map_over g f ∘Fam fiber_map f|}.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance fam_comp_proper {U V W}
  : Proper (FamFEq ==> FamFEq ==> FamFEq) (@fam_comp U V W).
Proof.
  intros g g' [q Hq] f f' [p Hp].
  assert (r : (g ∘r f) ≈f (g' ∘r f')).
  { intros x. transitivity (g (f' x)).
    - exact (func_proper _ _ g _ _ (p x)).
    - exact (q (f' x)). }
  exists r. intros x a.
  pose (s := func_proper _ _ g (f x) (f' x) (p x)).
  transitivity (transpS W (q (f' x))
    (transpS W s (fiber_map g (f x) (fiber_map f x a)))).
  - apply transpS_comp.
  - transitivity (transpS W (q (f' x))
      (fiber_map g (f' x) (transpS V (p x) (fiber_map f x a)))).
    + apply func_proper. symmetry. apply (fam_map_naturality (fiber_map g)).
    + transitivity (fiber_map g' (f' x)
        (transpS V (p x) (fiber_map f x a))).
      * exact (Hq (f' x) (transpS V (p x) (fiber_map f x a))).
      * exact (func_proper _ _ (fiber_map g' (f' x)) _ _ (Hp x a)).
Qed.

(** Right identity law for [fam_comp]. *)

(** [fam_comp] 右单位律。 *)

Theorem fam_comp_id_r {U V} (f : FamF U V)
  : FamFEq (fam_comp f fam_id) f.
Proof.
  exists (λ x, reflS (x := f x)).
  intros x a. apply transpS_id.
Qed.

(** Left identity law for [fam_comp]. *)

(** [fam_comp] 左单位律。 *)

Theorem fam_comp_id_l {U V} (f : FamF U V)
  : FamFEq (fam_comp fam_id f) f.
Proof.
  exists (λ x, reflS (x := f x)).
  intros x a. apply transpS_id.
Qed.

(** Associativity law for [fam_comp]. *)

(** [fam_comp] 结合律。 *)

Theorem fam_comp_assoc {U V W Z} (h : FamF W Z) (g : FamF V W) (f : FamF U V)
  : FamFEq (fam_comp (fam_comp h g) f) (fam_comp h (fam_comp g f)).
Proof.
  exists (λ x, reflS (x := h (g (f x)))).
  intros x a. apply transpS_id.
Qed.

(** ** Category Structure *)

(** ** 范畴结构 *)

(** The category of coherent setoid families and family morphisms.
    Keep the base levels [u e] and fiber levels [v q] independent.
    [s] bounds fiber transport and [r] bounds respectfulness of base maps. *)

(** 相干广集族及族态射组成的范畴。基底层级 [u e] 与纤维层级 [v q] 相互独立。
    [s] 限制纤维传输的大小，[r] 限制基底映射保相等性的大小。 *)

Definition FamC_HasCat@{o h p l r u e s v q}
  : HasCat@{o h p l l} FamC@{u e s v q}
  :=
  {|CatHomSet U V :=
      {|carrier := FamF U V
      ; carrier_equiv := FamFEq
      ; carrier_setoid := FamFEq_Equivalence
      |}
  ; cat_id _ := fam_id@{v s u r q e}
  ; cat_comp _ _ _ := fam_comp
  ; cat_comp_proper _ _ _ := fam_comp_proper
  ; cat_comp_id_r _ _ := fam_comp_id_r
  ; cat_comp_id_l _ _ := fam_comp_id_l
  ; cat_comp_assoc _ _ _ _ := fam_comp_assoc
  |}.

(** Pack the category of coherent families with the chosen structure. *)

(** 用选定的结构打包相干族范畴。 *)

Canonical FamCat@{o h p l r u e s v q}
  : Cat@{o h p l l}
  := MakeCat FamC@{u e s v q} FamC_HasCat@{o h p l r u e s v q}.

(** ** Base and Total-Space Functors *)

(** ** 基底与全空间函子 *)

(** Forget a coherent family to its base setoid. *)

(** 将相干族忘却为基底广集。 *)

Program Definition FamBaseF
  : Fct FamCat SetCat
  := MakeFct
    {|fobj := FamCToSetC
    ; fmap U V f := f
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros f g [p Hp]. exact p. Qed.
Next Obligation. intros x. reflexivity. Qed.
Next Obligation. intros x. reflexivity. Qed.

(** A family morphism acts on both coordinates. Its compatibility with
    transport makes this action respectful of dependent-sum equivalence. *)

(** 族态射同时作用于两个坐标；与运输的相容性保证其保留依赖和相等。 *)

Program Definition fam_total_resp {U V : FamC} (f : FamF U V)
  : SigS U U →r SigS V V
  :=
  {|func a := (f a.1; fiber_map f a.1 a.2)
  |}.
Next Obligation.
  intros [x a] [y b] [p Hp].
  exists (func_proper _ _ f x y p).
  transitivity (fiber_map f y (transpS U p a)).
  - symmetry. apply (fam_map_naturality (fiber_map f)).
  - apply func_proper. exact Hp.
Defined.

(** The operation respects the specified equivalences of its arguments. *)

(** 该运算保持各参数指定的等价关系。 *)

Global Instance fam_total_resp_proper {U V : FamC}
  : Proper (FamFEq ==> FunEq) (@fam_total_resp U V).
Proof.
  intros f g [p Hp] [x a]. exists (p x). exact (Hp x a).
Qed.

(** Send each coherent family to its dependent-sum total space. *)

(** 将相干族送到依赖和全空间。 *)

Program Definition FamTotalF
  : Fct FamCat SetCat
  := MakeFct
    {|fobj U := SigS U U
    ; fmap U V f := fam_total_resp f
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros f g Hfg. exact (fam_total_resp_proper f g Hfg). Qed.
Next Obligation. intros [x a]. reflexivity. Qed.
Next Obligation. intros [x a]. reflexivity. Qed.

(** Total-space projection commutes with every family morphism. *)

(** 全空间投影与每个族态射交换。 *)

Program Definition FamProjectionN
  : FamTotalF ⇒ FamBaseF
  := MakeNat {|nt U := sig_base_resp U|} {|nat_naturality := _|}.
Next Obligation. intros a. reflexivity. Qed.

(** Relate fixed-base maps to the existing category of all families. *)

(** 将固定基底映射关联到已有的全族范畴。 *)

Definition FixedFamC {X : SetC} (A : FamS X)
  : FamC
  := MakeFamC X {|famC_fam := A|}.

(** View a fixed-base fiber map as a family morphism over identity. *)

(** 将固定基底纤维映射视为恒等基底上的族态射。 *)

Program Definition fam_map_to_fam {X : SetC} {A B : FamS X} (f : A →Fam B)
  : FamF (FixedFamC A) (FixedFamC B)
  := MakeFamF id_resp {|fiber_map := fam_map_reindex_id B ∘Fam f|}.

(** Embed fixed-base families into the category of all coherent families. *)

(** 将固定基底族嵌入全部相干族的范畴。 *)

Program Definition FamFixedF (X : SetC)
  : Fct (FamSCat X) FamCat
  := MakeFct
    {|fobj := FixedFamC
    ; fmap A B := fam_map_to_fam
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros f g H. exists (λ x, reflS (x := x)). intros x a.
  transitivity (f x a); [apply transpS_id | exact (H x a)].
Qed.
Next Obligation.
  exists (λ x, reflS (x := x)). intros x a. apply transpS_id.
Qed.
Next Obligation.
  exists (λ x, reflS (x := x)). intros x a. apply transpS_id.
Qed.

(** A fixed-base family map induces a respectful map of total spaces. *)

(** 固定基底族映射诱导全空间的保相等映射。 *)

Definition fam_map_total_resp {X : SetC} {A B : FamS X} (f : A →Fam B)
  : SigS X A →r SigS X B
  := fam_total_resp (fam_map_to_fam f).
