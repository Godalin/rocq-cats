From Cats Require Export
  Cat.Profunctor.Core.
From Cats Require Import
  Cat.Core
  Instance.Set.Core
  Instance.Set.Product.

Local Open Scope prof_scope.
Local Open Scope ob_scope.

(** * Coend-Free Promonad Operations

    Pure arrows and respectful sequential pairing extend the two actions
    of an existing profunctor. General unit equations tie these operations
    to preprocessing and postprocessing; associativity then gives a
    computation category. No coend or common Hom/value bound is required. *)

(** * 不依赖 Coend 的 Promonad 运算

    纯箭头与保相等顺序配对扩展已有 profunctor 的两个作用。一般单位方程将
    运算与预处理、后处理联系起来，结合律随后给出计算范畴。不要求 coend 或
    Hom 与值的共同大小界。 *)

(** ** Pure Lifting from Unit Equations Alone

    Fix a profunctor, raw pure lifting and raw sequencing with the
    two unit equations. Neither sequencing respectfulness nor associativity
    is needed for the normal form and respectfulness of pure lifting. Its
    source Hom levels remain independent of the target value carrier and
    equality levels. *)

(** ** 仅由单位方程得到纯提升

    固定 profunctor、原始纯提升，以及满足两个单位方程的原始顺序运算。
    纯提升的正规形和保相等性不需要顺序运算保相等性或结合律，其来源 Hom 层级
    与目标值载体及相等层级保持独立。 *)

Section PureUnitLaws.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (pure : ∀ {X Y : C}, Hom X Y → P (X,Y)).
Context (seq : ∀ {X Y Z : C}, (P (X,Y) * P (Y,Z))%type → P (X,Z)).
Arguments pure {_ _} _.
Arguments seq {_ _ _} _.
Context (Hu : ∀ {X Y Z : C} (f : Hom X Y) (y : P (Y,Z)),
    seq (pure f,y) ≈S lmap[P; f] y).
Context (Hv : ∀ {X Y Z : C} (x : P (X,Y)) (g : Hom Y Z),
    seq (x,pure g) ≈S rmap[P; g] x).
Arguments Hu {_ _ _} _ _.
Arguments Hv {_ _ _} _ _.

(** A pure arrow is postprocessing its pure source identity. *)

(** 纯箭头是对纯来源恒等的后处理。 *)

Lemma prof_pure_rmap_of_units {X Y : C} (f : Hom X Y)
  : pure f ≈S rmap[P; f] (pure (id[X])).
Proof.
  transitivity (seq (pure (id[X]),pure f)).
  - symmetry. transitivity (lmap[P; id[X]] (pure f)).
    + exact (Hu (id[X]) (pure f)).
    + exact (prof_lmap_id P X Y (pure f)).
  - exact (Hv (pure (id[X])) f).
Qed.

(** Existing output respectfulness transports this normal form. *)

(** 已有输出作用的保相等性运输此正规形。 *)

Lemma prof_pure_proper_of_units {X Y : C}
  : Proper (HomEq ==> @carrier_equiv (P (X,Y))) (@pure X Y).
Proof.
  intros f g E.
  transitivity (rmap[P; f] (pure (id[X]))).
  - exact (prof_pure_rmap_of_units f).
  - transitivity (rmap[P; g] (pure (id[X]))).
    + exact (prof_rmap_proper P f g E (pure (id[X]))).
    + symmetry. exact (prof_pure_rmap_of_units g).
Qed.

End PureUnitLaws.

(** The laws on specified pure and sequence operations. Sequencing already
    carries its respectfulness; pure respectfulness is derived from units. *)

(** 指定纯提升与顺序运算上的定律。顺序运算已经携带保相等性，纯提升的保相等性
    由单位律导出。 *)

Minks.Mixin IsPromonadOps@{u p +} {C : Cat}
    (P : Fct ((C^op) ×C C) (SetCat@{u p _ _}))
    (pure : ∀ {X Y : C}, Hom X Y → P (X,Y))
    (seq : ∀ {X Y Z : C}, (P (X,Y) ×S P (Y,Z)) →r P (X,Z))
  :=
  (** A pure first step is the original input action. *)

  (** 纯第一步是原输入作用。 *)

  { promonad_unit_l {X Y Z : C} (f : Hom X Y) (y : P (Y,Z))
      : @seq X Y Z (@pure X Y f,y) ≈S lmap[P; f] y

  (** A pure last step is the original output action. *)

  (** 纯最后一步是原输出作用。 *)

  ; promonad_unit_r {X Y Z : C} (x : P (X,Y)) (g : Hom Y Z)
      : @seq X Y Z (x,@pure Y Z g) ≈S rmap[P; g] x

  (** Regrouping three computations preserves their execution order. *)

  (** 重组三个计算保留执行次序。 *)

  ; promonad_assoc {W X Y Z : C}
      (x : P (W,X)) (y : P (X,Y)) (z : P (Y,Z))
      : @seq W Y Z (@seq W X Y (x,y),z) ≈S @seq W X Z (x,@seq X Y Z (y,z))
  }.

Arguments promonad_unit_l {_ _ _ _} _ {_ _ _} _ _.
Arguments promonad_unit_r {_ _ _ _} _ {_ _ _} _ _.
Arguments promonad_assoc {_ _ _ _} _ {_ _ _ _} _ _ _.

(** Chosen operations on the supplied profunctor, with their same laws. *)

(** 给定 profunctor 上的选定运算及其相同定律。 *)

Minks.Mixin HasPromonadOps@{u p +} {C : Cat}
    (P : Fct ((C^op) ×C C) (SetCat@{u p _ _}))
  :=
  (** Pure lifting is initially an ordinary function on each Hom. *)

  (** 纯提升最初只是每个 Hom 上的通常函数。 *)

  { promonad_pure {X Y : C} : Hom X Y → P (X,Y)

  (** The first component runs before the second component. *)

  (** 第一个分量在第二个分量之前执行。 *)

  ; promonad_seq_resp {X Y Z : C} : (P (X,Y) ×S P (Y,Z)) →r P (X,Z)

  (** Retain the chosen operations' fixed-data law witness. *)

  (** 保留选定运算的固定数据定律见证。 *)

  ; isPromonadOps :: IsPromonadOps P (@promonad_pure) (@promonad_seq_resp)
  }.

Arguments promonad_pure {_ _} _ {_ _} _.
Arguments promonad_seq_resp {_ _} _ {_ _ _}.
Arguments isPromonadOps {_ _} _.

(** Execute the two values in order using the one selected respectful map. *)

(** 使用唯一选定保相等映射，按次序执行两个值。 *)

Definition promonad_seq {C : Cat} {P : Fct ((C^op) ×C C) SetCat}
    (H : HasPromonadOps P) {X Y Z : C} (x : P (X,Y)) (y : P (Y,Z))
  : P (X,Z)
  := promonad_seq_resp H (x,y).

Declare Scope promonad_scope.
Delimit Scope promonad_scope with promonad.
Notation "'pureᵖ[' H ';' f ']'" := (promonad_pure H f)
  (at level 0, format "pureᵖ[ H ;  f ]")
  : promonad_scope.
Notation "x '⋙ᵖ[' H ']' y" := (promonad_seq H x y)
  (at level 40, left associativity, format "x  ⋙ᵖ[ H ]  y")
  : promonad_scope.
Local Open Scope promonad_scope.

(** A complete operational presentation has one native functor view and
    one selected operations component. Minks keeps their choices aligned. *)

(** 完整运算呈现具有唯一原生函子视图及一个选定运算组件，Minks 保持其选择一致。 *)

Minks.Struct PromonadOps@{u p +} (C : Cat)
  over promonadProf : Fct ((C^op) ×C C) (SetCat@{u p _ _})
  with  hasPromonadOps as hasPromonadOps : HasPromonadOps [C, promonadProf].

Arguments MakePromonadOps {_} _ _.
Arguments PromonadOpsToFct {_} _.
Arguments hasPromonadOps {_} _.

(** ** Derived Compatibility and Computations

    Fix the same selected operations. Their unit equations derive pure
    functoriality; associativity derives balance and endpoint compatibility.
    These operations then define a category with the original value objects
    and the supplied profunctor hom-setoids. *)

(** ** 导出的相容性与计算

    固定同一选定运算。单位方程导出纯函子性，结合律导出平衡及端点相容性。
    这些运算随后定义一个范畴，其对象为原值对象，Hom 广集为给定 profunctor。 *)

Section Derived.
Universes u p.
Context {C : Cat} (P : Fct ((C^op) ×C C) (SetCat@{u p _ _})).
Context (H : HasPromonadOps P).
#[local] Existing Instance H.

(** Sequencing respectfulness is inherited from the stored map of pairs. *)

(** 顺序运算的保相等性继承自存储的值对映射。 *)

Global Instance promonad_seq_proper {X Y Z : C}
  : Proper (carrier_equiv (P (X,Y)) ==> carrier_equiv (P (Y,Z)) ==>
      carrier_equiv (P (X,Z))) (@promonad_seq C P H X Y Z).
Proof.
  intros x x' Ex y y' Ey.
  exact (@func_proper _ _ (promonad_seq_resp H) (x,y) (x',y') (Ex,Ey)).
Qed.

(** Pure lifting's derived instance uses only the two unit equations. *)

(** 纯提升的导出实例只使用两个单位方程。 *)

Global Instance promonad_pure_proper {X Y : C}
  : Proper (HomEq ==> @carrier_equiv (P (X,Y))) (@promonad_pure C P H X Y).
Proof.
  exact (prof_pure_proper_of_units P (@promonad_pure C P H)
    (λ X Y Z xy, @promonad_seq_resp C P H X Y Z xy)
    (@promonad_unit_l _ _ _ _ (isPromonadOps H))
    (@promonad_unit_r _ _ _ _ (isPromonadOps H))).
Qed.

(** The normal form remains available for this selected presentation. *)

(** 此选定呈现的正规形仍可使用。 *)

Lemma promonad_pure_rmap {X Y : C} (f : Hom X Y)
  : pureᵖ[H; f] ≈S rmap[P; f] pureᵖ[H; id[X]].
Proof.
  exact (prof_pure_rmap_of_units P (@promonad_pure C P H)
    (λ X Y Z xy, @promonad_seq_resp C P H X Y Z xy)
    (@promonad_unit_l _ _ _ _ (isPromonadOps H))
    (@promonad_unit_r _ _ _ _ (isPromonadOps H)) f).
Qed.

(** Sequencing two pure arrows is pure ordinary composition. *)

(** 两个纯箭头的顺序组合是通常复合的纯提升。 *)

Lemma promonad_pure_comp {X Y Z : C} (g : Hom Y Z) (f : Hom X Y)
  : pureᵖ[H; f] ⋙ᵖ[H] pureᵖ[H; g] ≈S pureᵖ[H; g ∘ f].
Proof.
  transitivity (rmap[P; g] pureᵖ[H; f]).
  - apply (promonad_unit_r (isPromonadOps H)).
  - transitivity (rmap[P; g] (rmap[P; f] pureᵖ[H; id[X]])).
    + apply func_proper. exact (promonad_pure_rmap f).
    + transitivity (rmap[P; g ∘ f] pureᵖ[H; id[X]]).
      * symmetry. exact (prof_rmap_comp P X f g pureᵖ[H; id[X]]).
      * symmetry. exact (promonad_pure_rmap (g ∘ f)).
Qed.

(** The intermediate action moves between factors by units and associativity. *)

(** 中间作用由单位律和结合律在因子之间移动。 *)

Lemma promonad_seq_balance {X Y Y' Z : C}
    (h : Hom Y Y') (x : P (X,Y)) (y : P (Y',Z))
  : x ⋙ᵖ[H] lmap[P; h] y ≈S rmap[P; h] x ⋙ᵖ[H] y.
Proof.
  transitivity (x ⋙ᵖ[H] (pureᵖ[H; h] ⋙ᵖ[H] y)).
  - apply func_proper. split; [reflexivity |]. symmetry. apply (promonad_unit_l (isPromonadOps H)).
  - transitivity ((x ⋙ᵖ[H] pureᵖ[H; h]) ⋙ᵖ[H] y).
    + symmetry. apply (promonad_assoc (isPromonadOps H)).
    + apply func_proper. split; [apply (promonad_unit_r (isPromonadOps H)) | reflexivity].
Qed.

(** Preprocessing acts on the first execution value. *)

(** 预处理作用于第一个执行值。 *)

Lemma promonad_seq_lmap {X X' Y Z : C}
    (f : Hom X' X) (x : P (X,Y)) (y : P (Y,Z))
  : lmap[P; f] (x ⋙ᵖ[H] y) ≈S lmap[P; f] x ⋙ᵖ[H] y.
Proof.
  transitivity (pureᵖ[H; f] ⋙ᵖ[H] (x ⋙ᵖ[H] y)).
  - symmetry. apply (promonad_unit_l (isPromonadOps H)).
  - transitivity ((pureᵖ[H; f] ⋙ᵖ[H] x) ⋙ᵖ[H] y).
    + symmetry. apply (promonad_assoc (isPromonadOps H)).
    + apply func_proper. split; [apply (promonad_unit_l (isPromonadOps H)) | reflexivity].
Qed.

(** Postprocessing acts on the last execution value. *)

(** 后处理作用于最后一个执行值。 *)

Lemma promonad_seq_rmap {X Y Z Z' : C}
    (g : Hom Z Z') (x : P (X,Y)) (y : P (Y,Z))
  : rmap[P; g] (x ⋙ᵖ[H] y) ≈S x ⋙ᵖ[H] rmap[P; g] y.
Proof.
  transitivity ((x ⋙ᵖ[H] y) ⋙ᵖ[H] pureᵖ[H; g]).
  - symmetry. apply (promonad_unit_r (isPromonadOps H)).
  - transitivity (x ⋙ᵖ[H] (y ⋙ᵖ[H] pureᵖ[H; g])).
    + apply (promonad_assoc (isPromonadOps H)).
    + apply func_proper. split; [reflexivity | apply (promonad_unit_r (isPromonadOps H))].
Qed.

(** Computation composition is exactly the chosen sequential pairing. *)

(** 计算复合恰为选定顺序配对。 *)

Program Definition PromonadCompCat
  : Cat
  := MakeCat C
    {|CatHomSet X Y := P (X,Y)
    ; cat_id X := pureᵖ[H; id[X]]
    ; cat_comp X Y Z g f := f ⋙ᵖ[H] g
    |}.
Next Obligation.
  intros g g' Eg f f' Ef. apply func_proper. exact (Ef,Eg).
Qed.
Next Obligation.
  transitivity (lmap[P; id[X]] f).
  - apply (promonad_unit_l (isPromonadOps H)).
  - exact (prof_lmap_id P X Y f).
Qed.
Next Obligation.
  transitivity (rmap[P; id[Y]] f).
  - apply (promonad_unit_r (isPromonadOps H)).
  - exact (prof_rmap_id P X Y f).
Qed.
Next Obligation. symmetry. exact (promonad_assoc (isPromonadOps H) h g f). Qed.

(** The pure functor is identity on objects, with derived respectfulness. *)

(** 纯函子在对象上为恒等，其保相等性由导出定理提供。 *)

Program Definition PromonadPureF
  : Fct C PromonadCompCat
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := pureᵖ[H; f]
    ; isFct :=
        {|fmap_proper X Y := promonad_pure_proper
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. reflexivity. Qed.
Next Obligation. symmetry. exact (promonad_pure_comp f g). Qed.

End Derived.
