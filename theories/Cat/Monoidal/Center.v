From Cats.Set Require Import
  Subset.
From Cats Require Export
  Cat.Monoidal.Symmetric.
From Cats Require Import
  Cat.Isomorphism.

Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** * The Center of a Binoidal Category

    Keep all objects and restrict each Hom setoid to central arrows.
    Equality compares the underlying maps alone. *)

(** * 双侧张量范畴的中心

    保留所有对象，将每个 Hom 广集限制到中心态射。相等只比较底层映射。 *)

Section CenterCategory.
Context (C : Cat) `{BC : !HasBinoidal C}.

(** Identities and composition retain both exchange witnesses. *)

(** 恒等与复合均保留两个方向的交换见证。 *)

Program Definition CenterCat
  : Cat
  := MakeCat C
    {|CatHomSet X Y := SubsetS (HomSet X Y) (@is_central C BC X Y)
    ; cat_id X := (id[X]; central_id X)
    ; cat_comp X Y Z g f := (g.1 ∘ f.1; central_comp g.1 f.1 g.2 f.2)
    |}.
Next Obligation.
  intros g g' Hg f f' Hf.
  exact (@comp_proper C _ _ _ g.1 g'.1 Hg f.1 f'.1 Hf).
Qed.
Next Obligation. exact (comp_id_r f.1). Qed.
Next Obligation. exact (comp_id_l f.1). Qed.
Next Obligation. exact (comp_assoc f.1 g.1 h.1). Qed.

(** The inclusion is identity on objects and forgets centrality. *)

(** 包含函子在对象上恒等，在态射上忘掉中心性见证。 *)

Program Definition CenterF
  : Fct CenterCat C
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := f.1
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros f g H. exact H. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** The inclusion reflects the specified Hom equality. *)

(** 包含函子反映指定的 Hom 相等。 *)

Lemma center_faithful : is_faithful CenterF.
Proof. intros X Y f g H. exact H. Qed.

(** A central isomorphism lifts with its original inverse. *)

(** 中心同构连同原来的逆一起提升到中心。 *)

Definition center_iso {X Y : C} (i : X ≅ Y) (H : is_central i.1)
  : X ≅[CenterCat] Y
  := ((i.1; H); ((i.2.1; central_inv i H); i.2.2)).

End CenterCategory.

(** ** Functors with Central Image

    Fix a functor into a binoidal category. Centrality of its image
    suffices to retain each map with an exchange witness. *)

(** ** 像在中心内的函子

    固定一个到双侧张量范畴的函子。只要像中的态射都具有中心性，就能
    为每条映射附上交换见证。 *)

Section Factorization.
Context {D C : Cat} `{BC : !HasBinoidal C} (F : Fct D C).

(** Centrality is tested against all ambient arrows. *)

(** 中心性要求与环境中的全部态射交换。 *)

Definition is_central_fct
  := ∀ (X Y : D) (f : Hom X Y), is_central (fmap F f).

Context (H : is_central_fct).

(** Factor through the center without changing the object map. *)

(** 保持对象映射不变，经由中心分解。 *)

Program Definition CenterLiftF
  : Fct D (CenterCat C)
  := MakeFct
    {|fobj X := F X
    ; fmap X Y f := (fmap F f; H X Y f)
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. intros f g E. exact (fmap_proper f g E). Qed.
Next Obligation. exact (fmap_id (obj := F) (X := X)). Qed.
Next Obligation. exact (fmap_comp (obj := F) f g). Qed.

(** Inclusion recovers the original functor by identity components. *)

(** 经包含函子回到原函子，比较同构的分量都是恒等态射。 *)

Program Definition CenterLiftIso
  : CenterF C ∘F CenterLiftF ≅N F
  := (MakeNat {|nt X := id[F X]|}
      {|nat_naturality := _|}; λ X, (@iso_refl C (F X)).2).
Next Obligation.
  change (id ∘ fmap F f ≈ fmap F f ∘ id).
  rewrite comp_id_l, comp_id_r. reflexivity.
Qed.

(** Any other factorization with a central comparison is naturally
    isomorphic to the lift. Centrality of the inverse follows from
    centrality of the forward components. *)

(** 若另一分解的比较同构具有中心分量，则该分解与此提升自然同构。
    逆分量的中心性由正向分量的中心性推出。 *)

Context (G : Fct D (CenterCat C)) (i : CenterF C ∘F G ≅N F)
  (Hi : ∀ X, is_central (i.1 X)).

Program Definition CenterLiftComparison
  : G ≅N CenterLiftF
  := (MakeNat {|nt X := (i.1 X; Hi X)|} {|nat_naturality := _|}; λ X,
       (center_iso C (i.1 X; i.2 X) (Hi X)).2).
Next Obligation. exact (nat_naturality i.1 f). Qed.

(** The comparison commutes with the two given factorizations. *)

(** 比较映射与给定的两个分解组成交换三角形。 *)

Lemma center_lift_triangle
  : CenterLiftIso.1 ∘Nv (CenterF C ∘Nl CenterLiftComparison.1) ≈N i.1.
Proof. intros X. exact (comp_id_l (i.1 X)). Qed.

(** The triangle determines the comparison up to componentwise equality. *)

(** 交换三角形在逐分量相等的意义下唯一确定比较映射。 *)

Lemma center_lift_unique (a : G ⇒ CenterLiftF)
    (Ha : CenterLiftIso.1 ∘Nv (CenterF C ∘Nl a) ≈N i.1)
  : a ≈N CenterLiftComparison.1.
Proof.
  intros X. apply (center_faithful C).
  etransitivity; [symmetry; apply comp_id_l | exact (Ha X)].
Qed.

End Factorization.

(** ** Stability under Tensor Contexts

    An associator suffices to transport each exchange square through
    a fixed context. Interchange then holds inside the center, even
    when the ambient tensor is only separately functorial. *)

(** ** 中心态射在张量上下文中的稳定性

    只需结合子即可将每个交换方块移入固定上下文。即使环境张量只分别
    具有函子性，中心内部仍满足交换律。 *)

Section Contexts.
Context {C : Cat} `{BC : !HasBinoidal C}
  `{AC : !@HasTensorAssoc C BC}.

(** In the first square, factor out the common left context.
    In the second, let the other arrow act on the larger input. *)

(** 第一个方块提出公共左上下文，第二个方块扩大另一态射的输入。 *)

Lemma tensor_l_central {X Y : C} (Z : C) (f : Hom X Y)
    (H : is_central f)
  : is_central (Z ⊲ f).
Proof.
  intros U V g. split.
  - apply (iso_cancel_l (tensor_assoc Z Y V)).
    rewrite <- !comp_assoc, tensor_assoc_natural_m,
      tensor_assoc_natural_r, !comp_assoc, tensor_assoc_natural_r,
      tensor_assoc_natural_m, <- !comp_assoc, <- !tensor_l_comp.
    rewrite (fst (H U V g)). reflexivity.
  - apply (iso_cancel_r (tensor_assoc U Z X)).
    rewrite !comp_assoc, <- tensor_assoc_natural_l,
      <- tensor_assoc_natural_r, <- !comp_assoc,
      <- tensor_assoc_natural_r, <- tensor_assoc_natural_l, !comp_assoc.
    rewrite (snd (H _ _ (g ⊳ Z))). reflexivity.
Qed.

(** A fixed right context is handled by the same two reassociations,
    in the opposite order. *)

(** 固定右上下文时以相反次序使用这两种重结合。 *)

Lemma tensor_r_central {X Y : C} (Z : C) (f : Hom X Y)
    (H : is_central f)
  : is_central (f ⊳ Z).
Proof.
  intros U V g. split.
  - apply (iso_cancel_l (tensor_assoc Y Z V)).
    rewrite <- !comp_assoc, tensor_assoc_natural_l,
      tensor_assoc_natural_r, !comp_assoc, tensor_assoc_natural_r,
      tensor_assoc_natural_l, <- !comp_assoc.
    rewrite (fst (H _ _ (Z ⊲ g))). reflexivity.
  - apply (iso_cancel_r (tensor_assoc U X Z)).
    rewrite !comp_assoc, <- tensor_assoc_natural_l,
      <- tensor_assoc_natural_m, <- !comp_assoc,
      <- tensor_assoc_natural_m, <- tensor_assoc_natural_l, !comp_assoc,
      <- !tensor_r_comp.
    rewrite (snd (H U V g)). reflexivity.
Qed.

(** Each context preserves centrality and inherits its functor laws. *)

(** 每种上下文保持中心性，并继承原来的函子律。 *)

Program Definition CenterCat_HasBinoidal
  : HasBinoidal (CenterCat C)
  :=
  {|tensor X Y := @tensor C BC X Y
  ; tensor_l X Y Z f :=
      (tensor_l (C := C) Z f.1; tensor_l_central Z f.1 f.2)
  ; tensor_r X Y Z f :=
      (tensor_r (C := C) Z f.1; tensor_r_central Z f.1 f.2)
  ; isBinoidalL Z :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
  ; isBinoidalR Z :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
  |}.
Next Obligation.
  intros f g H. exact (tensor_l_proper (C := C) Z f.1 g.1 H).
Qed.
Next Obligation. exact (tensor_l_id (C := C) Z X). Qed.
Next Obligation. exact (tensor_l_comp (C := C) Z f.1 g.1). Qed.
Next Obligation.
  intros f g H. exact (tensor_r_proper (C := C) Z f.1 g.1 H).
Qed.
Next Obligation. exact (tensor_r_id (C := C) Z X). Qed.
Next Obligation. exact (tensor_r_comp (C := C) Z f.1 g.1). Qed.

End Contexts.

(** Wait for a known category. Otherwise search for [HasBinoidal]
    can keep inventing a new center around an unknown category. *)

(** 等到范畴已知再使用此构造，否则搜索 [HasBinoidal] 时可能在未知范畴
    外无限嵌套中心。 *)

#[export] Hint Extern 1 (HasBinoidal ?D) =>
  not_evar D; eapply CenterCat_HasBinoidal : typeclass_instances.

(** ** Interchange in the Center

    Fix an associator on the ambient actions. The restricted tensor
    keeps their object map and computes on the underlying arrows. *)

(** ** 中心的交换律

    固定环境作用的结合子。限制后的张量沿用对象映射，在底层态射上计算。 *)

Section RestrictedTensor.
Context {C : Cat} `{BC : !HasBinoidal C}
  `{AC : !@HasTensorAssoc C BC}.

(** The first arrow already carries the required exchange square. *)

(** 第一条态射已携带所需的交换方块。 *)

Global Program Instance CenterCat_IsMagmoidal
  : IsMagmoidal (CenterCat C)
  := {|tensor_interchange := _|}.
Next Obligation. exact (fst (f.2 Y Y' g.1)). Qed.

(** Inclusion computes the joint tensor in the original order. *)

(** 包含函子按原来的执行次序计算联合张量。 *)

Lemma center_tensor {X X' Y Y' : CenterCat C}
    (f : Hom X X') (g : Hom Y Y')
  : fmap (CenterF C) (f ⊗ g) ≈ tensor_sequence f.1 g.1.
Proof. reflexivity. Qed.

End RestrictedTensor.

(** ** Coherence in the Center

    Lift the selected isomorphisms together with their inverses.
    Naturality and coherence reduce to equations in the ambient Hom
    setoids. *)

(** ** 中心的相干性

    一同提升选定同构及其逆。自然性与相干性归结为原 Hom 广集中的方程。 *)

Section Coherence.
Context (C : Cat) `{BC : !HasBinoidal C}
  `{AC : !@HasTensorAssoc C BC}.

Let assoc (X Y Z : C)
  := center_iso C (tensor_assoc X Y Z) (tensor_assoc_central X Y Z).

(** The same central components give all three naturality squares. *)

(** 同一组中心分量给出三个方向上的自然性方块。 *)

Global Program Instance CenterCat_HasTensorAssoc
  : HasTensorAssoc (CenterCat C)
  :=
  {|TensorAssocRIso X Y :=
      (MakeNat {|nt Z := (assoc X Y Z).1|} {|nat_naturality Z Z' h :=
            tensor_assoc_natural_r (C := C) X Y h.1
        |}; λ Z, (assoc X Y Z).2)
  ; isTensorAssoc :=
      {|assoc_natural_l Y Z :=
          {|nat_iso_naturality X X' f :=
              tensor_assoc_natural_l (C := C) Y Z f.1|}
      ; assoc_natural_m X Z :=
          {|nat_iso_naturality Y Y' g :=
              tensor_assoc_natural_m (C := C) X Z g.1|}
      ; assoc_central X Y Z := tensor_arrow_central _
      ; assoc_pentagon W X Y Z := tensor_assoc_pentagon (C := C) W X Y Z
      |}
  |}.

(** The restricted associator already yields a semigroupal category. *)

(** 限制后的结合子已给出半群张量范畴。 *)

Definition CenterSemigroupalCat
  : SemigroupalCat
  := MakeSemigroupalCat (CenterCat C) _ _ _.

Context `{UC : !@HasTensorUnitors C BC}.

Let unit_l (X : C)
  := center_iso C (tensor_unitor_l X) (tensor_unitor_l_central X).
Let unit_r (X : C)
  := center_iso C (tensor_unitor_r X) (tensor_unitor_r_central X).

(** Both unitors use the original unit and the chosen inverses. *)

(** 两个单位子沿用原来的单位对象和选定逆。 *)

Global Program Instance CenterCat_HasTensorUnitors
  : HasTensorUnitors (CenterCat C)
  :=
  {|tensor_unit := (𝐈 : C)
  ; TensorUnitorLIso :=
      (MakeNat {|nt X := (unit_l X).1|}
        {|nat_naturality X Y f := tensor_unitor_l_natural f.1
        |}; λ X, (unit_l X).2)
  ; TensorUnitorRIso :=
      (MakeNat {|nt X := (unit_r X).1|}
        {|nat_naturality X Y f := tensor_unitor_r_natural f.1
        |}; λ X, (unit_r X).2)
  ; isTensorUnitors :=
      {|unitor_l_central X := tensor_arrow_central _
      ; unitor_r_central X := tensor_arrow_central _
      |}
  |}.

Context `{PC : !@IsPremonoidal C BC AC UC}.

(** The ambient triangle holds for the lifted components. *)

(** 环境中的三角形等式对提升后的分量仍成立。 *)

Global Program Instance CenterCat_IsPremonoidal
  : IsPremonoidal (CenterCat C)
  := {|tensor_triangle := _|}.
Next Obligation. exact (tensor_triangle (C := C) X Y). Qed.

(** A premonoidal category has a monoidal center. *)

(** 预幺半范畴的中心是幺半范畴。 *)

Definition CenterMonoidalCat
  : MonoidalCat
  := MakeMonoidalCat (CenterCat C) _ _ _ _ _.

End Coherence.

(** ** Symmetric Exchange

    Restrict the chosen central symmetry. Its compatibility with the
    associator and with the unitors can be lifted independently. *)

(** ** 对称交换

    限制选定的中心对称子。它与结合子、单位子的相容性可以分别提升。 *)

Section Exchange.
Context (C : Cat) `{BC : !HasBinoidal C}
  `{AC : !@HasTensorAssoc C BC} `{SC : !@HasTensorSym C BC}.

(** Exchange is already central in the ambient category. *)

(** 对称子在环境范畴中已经是中心态射。 *)

Global Program Instance CenterCat_HasTensorSym
  : HasTensorSym (CenterCat C)
  :=
  {|tensor_sym X Y :=
      (tensor_sym (C := C) X Y; tensor_sym_central (C := C) X Y)
  ; tensor_sym_central X Y := tensor_arrow_central _
  ; tensor_sym_involutive X Y := tensor_sym_involutive (C := C) X Y
  ; tensor_sym_natural_l X X' Y f :=
      tensor_sym_natural_l (C := C) Y f.1
  |}.

(** The hexagon requires no unit. *)

(** 六边形不需要单位对象。 *)

Global Program Instance CenterCat_IsSymHexagon
    `{H : !@IsSymHexagon C BC SC AC}
  : IsSymHexagon (CenterCat C)
  := {|tensor_sym_hexagon := _|}.
Next Obligation. exact (tensor_sym_hexagon (C := C) X Y Z). Qed.

Context `{UC : !@HasTensorUnitors C BC}.

(** The same exchange relates the lifted left and right unitors. *)

(** 同一个对称子联系提升后的左右单位子。 *)

Global Program Instance CenterCat_IsSymUnit
    `{H : !@IsSymUnit C BC SC UC}
  : IsSymUnit (CenterCat C)
  := {|tensor_sym_unit := _|}.
Next Obligation. exact (tensor_sym_unit (C := C) X). Qed.

(** A symmetric premonoidal category has a symmetric monoidal center. *)

(** 对称预幺半范畴的中心是对称幺半范畴。 *)

Definition CenterSymMonoidalCat
    `{PC : !@IsPremonoidal C BC AC UC}
    `{H : !@IsSymHexagon C BC SC AC}
    `{U : !@IsSymUnit C BC SC UC}
  : SymMonoidalCat
  := MakeSymMonoidalCat (CenterCat C) _ _ _ _ _ _ _ _.

End Exchange.
