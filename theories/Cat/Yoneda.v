From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Instance.Set.Core
  Instance.Set.Hom
  Instance.Set.Lift.

(** * Representable Set-Valued Functors and the Yoneda Lemma *)

(** * 可表集合值函子与 Yoneda 引理 *)

(** ** Representable Functor *)

(** ** 可表函子 *)

(** A representation is a natural isomorphism from the covariant hom functor. *)

(** 表示是从协变 Hom 函子出发的自然同构。 *)

Definition represents {C : Cat} (F : Fct C SetCat) (X : C)
  := Hom(X,-) ≅N F.

Notation "X '⦂' 'Rep' F" := (represents F X)
  (at level 50, no associativity, format "X  ⦂  Rep  F")
  : cat_scope.

(** Retain a representing object and its natural isomorphism. *)

(** 保留表示对象及其自然同构。 *)

Definition is_representable {C : Cat} (F : Fct C SetCat)
  := ∃ X, X ⦂ Rep F.

(** A covariant hom functor is represented by its source object. *)

(** 协变 Hom 函子由其源对象表示。 *)

Proposition represents_self {C : Cat} {X : C}
  : X ⦂ Rep Hom(X,-).
Proof. exists IdN. intros Y. exists id. cato. Defined.

(** ** Yoneda Lemma *)

(** ** Yoneda 引理 *)

(** The setoid of natural transformations with pointwise component equality. *)

(** 以逐点分量相等比较自然变换的广集。 *)

Program Definition Nat_SetS_HasEquiv {C D : Cat} (F G : Fct C D)
  : HasEquiv (F ⇒ G)
  :=
  {|set_equiv := NatEq
  |}.

(** Pack the selected equality as [Nat_SetS]. *)

(** 用选定的相等关系打包广集 [Nat_SetS]。 *)

Canonical Nat_SetS {C D : Cat} (F G : Fct C D)
  : SetC
  := MakeSetC (F ⇒ G) (Nat_SetS_HasEquiv F G).

(** ** The Covariant Yoneda Correspondence

    Fix [F : Fct C SetCat]. Evaluation at the identity and the functor
    action give inverse respectful maps, yielding the Yoneda isomorphism. *)

(** ** 协变 Yoneda 对应

    固定 [F : Fct C SetCat]，由恒等态射处的求值及函子作用构造互逆的
    保相等映射，得到 Yoneda 同构。 *)

Section Yoneda.
Context {C : Cat} {F : Fct C SetCat}.

(** Evaluate a natural transformation from a representable at the identity. *)

(** 在恒等处求值从可表函子出发的自然变换。 *)

Program Definition yoneda_func {X}
  : (Hom(X,-) ⇒ F) →r F X
  := MakeFunS_resp {|resp_func α := α X id|}.
Next Obligation. intros α β H. exact (H X id). Qed.

(** Send an element to the transformation obtained by applying the functor to
    arrows. *)

(** 将元素送到通过函子作用于箭头得到的自然变换。 *)

Program Definition yoneda_func_inv {X}
  : F X →r (Hom(X,-) ⇒ F)
  := MakeFunS_resp
    {|resp_func (x : F X) :=
      MakeNat
        {|nt Y := MakeFunS_resp {|resp_func f := fmap F f x|}|}
        {|nat_naturality := _|}
    |}.
Next Obligation.
  intros f g H. exact (fmap_proper (IsFct := isFct F) f g H x).
Qed.
Next Obligation.
  intros g. exact (fmap_comp (IsFct := isFct F) f g x).
Qed.
Next Obligation.
  intros x y H Y f. exact (func_proper (fmap F f) x y H).
Qed.

(** Reconstruction from identity evaluation recovers the natural
    transformation. *)

(** 由恒等处求值重构后恢复原自然变换。 *)

Theorem yoneda_func_inv_func {X : C} (α : Hom(X,-) ⇒ F)
  : yoneda_func_inv (yoneda_func α) ≈N α.
Proof.
  intros Y f. transitivity (α Y (f ∘ id)).
  - symmetry. exact (nat_naturality α f id).
  - apply func_proper. apply comp_id_r.
Qed.

(** Evaluating the reconstructed transformation recovers the element. *)

(** 求值重构的自然变换后恢复原元素。 *)

Theorem yoneda_func_func_inv {X : C} (x : F X)
  : yoneda_func (yoneda_func_inv x) ≈S x.
Proof. exact (fmap_id (IsFct := isFct F) x). Qed.

(** Natural transformations can be larger than values of F. Lift both sets
    into a common ambient category without identifying their native sizes. *)

(** 自然变换的大小可能超过 F 的值；把两个广集提升到共同环境范畴，不等同它们原
    有的大小。 *)

Definition yoneda_lemma_iso@{n e +} {X : C}
  : LiftS@{_ _ n e} (Nat_SetS Hom(X,-) F) ≅[SetCat] LiftS@{_ _ n e} (F X).
Proof.
  exists (yoneda_func^↑S), (yoneda_func_inv^↑S). split.
  - intros [α]. exact (Lift (yoneda_func_inv_func α)).
  - intros [x]. exact (Lift (yoneda_func_func_inv x)).
Defined.

End Yoneda.

(** Yoneda evaluation commutes with a transformation of the target functor. *)

(** Yoneda 求值与目标函子的自然变换交换。 *)

Theorem yoneda_func_natural_fct {C : Cat} {F G : Fct C SetCat}
    {X : C} (β : F ⇒ G) (α : Hom(X,-) ⇒ F)
  : yoneda_func (β ∘Nv α) ≈S β X (yoneda_func α).
Proof. reflexivity. Qed.

(** Yoneda evaluation is natural in the representing object. *)

(** Yoneda 求值在表示对象上自然。 *)

Theorem yoneda_func_natural_object {C : Cat} {F : Fct C SetCat}
    {X Y : C} (f : Hom X Y) (α : Hom(X,-) ⇒ F)
  : yoneda_func (α ∘Nv f^*N) ≈S fmap F f (yoneda_func α).
Proof.
  change (α Y (id ∘ f) ≈S fmap F f (α X id)).
  transitivity (α Y (f ∘ id)).
  - apply func_proper. rewrite comp_id_l, comp_id_r. reflexivity.
  - exact (nat_naturality α f id).
Qed.

(** ** Presheaf Yoneda Correspondence

    Fix a presheaf [P] on [C]. Raise representables to the value universes
    of [P] and evaluate at the lifted identity. *)

(** ** 预层的 Yoneda 对应

    固定 [C] 上的预层 [P]，把可表函子提升到 [P] 的值宇宙，再在提升的恒等处求值。 *)

Section PresheafYoneda.
Universes u p.
Context {C : Cat} {P : Fct (C^op) SetCat@{u p _ _}}.

(** Evaluate at the lifted identity. Raising the representable to P's value
    universes allows small domains with larger values; both levels of P
    remain independent of the hom-setoid's native sizes. *)

(** 在提升的恒等处求值。将可表函子提升到 P 的值宇宙，允许小定义域上的较大值；
    P 的两个层级均保持独立于原 Hom 广集的大小。 *)

Program Definition presheaf_yoneda_resp {X : C}
  : Nat_SetS (LiftF ∘F Hom(-,X)) P →r P X
  := MakeFunS_resp {|resp_func α := α X (Lift id)|}.
Next Obligation. intros α β H. apply H. Qed.

(** The inverse applies P to the underlying arrow. This is the opposite
    Yoneda construction with explicit size wrappers. *)

(** 逆映射将 P 作用于底层箭头；这是带显式大小包装的反范畴 Yoneda 构造。 *)

Program Definition presheaf_yoneda_inv_resp {X : C}
  : P X →r Nat_SetS (LiftF ∘F Hom(-,X)) P
  := MakeFunS_resp
    {|resp_func x :=
      MakeNat
        {|nt Y := MakeFunS_resp {|resp_func f := fmap P (lower f) x|}|}
        {|nat_naturality := _|}
    |}.
Next Obligation.
  intros [f] [g] [H]. exact (fmap_proper (IsFct := isFct P) _ _ H x).
Qed.
Next Obligation.
  intros [g]. exact (fmap_comp (IsFct := isFct P) f g x).
Qed.
Next Obligation.
  intros x y H Y [f]. exact (func_proper (fmap P f) x y H).
Qed.

(** Reconstruction after evaluation recovers every transformation. *)

(** 求值后重构恢复每个变换。 *)

Lemma presheaf_yoneda_η {X : C}
    (α : (LiftF ∘F Hom(-,X)) ⇒ P)
  : presheaf_yoneda_inv_resp (presheaf_yoneda_resp α) ≈N α.
Proof.
  intros Y [f].
  transitivity (α Y (Lift (id ∘ f))).
  - symmetry. exact (nat_naturality α f (Lift id)).
  - apply func_proper. exact (Lift (comp_id_l f)).
Qed.

(** Evaluation after reconstruction recovers the element. *)

(** 重构后求值恢复原元素。 *)

Lemma presheaf_yoneda_β {X : C} (x : P X)
  : presheaf_yoneda_resp (presheaf_yoneda_inv_resp x) ≈S x.
Proof. exact (fmap_id (IsFct := isFct P) x). Qed.

(** Package the correspondence as an isomorphism at a common ambient size,
    keeping the native transformation and element universes independent. *)

(** 在共同环境大小中将对应组织为同构，保持变换与元素原有宇宙的独立性。 *)

Definition presheaf_yoneda_iso@{n e +} {X : C}
  : LiftS@{_ _ n e} (Nat_SetS (LiftF ∘F Hom(-,X)) P) ≅[SetCat]
      LiftS@{_ _ n e} (P X).
Proof.
  exists (presheaf_yoneda_resp^↑S), (presheaf_yoneda_inv_resp^↑S).
  split.
  - intros [α]. exact (Lift (presheaf_yoneda_η α)).
  - intros [x]. exact (Lift (presheaf_yoneda_β x)).
Defined.

End PresheafYoneda.

(** Evaluation commutes with maps of presheaves. *)

(** 求值与预层映射交换。 *)

Lemma presheaf_yoneda_natural_presheaf@{u p +} {C : Cat}
    {P Q : Fct (C^op) SetCat@{u p _ _}} {X : C}
    (β : P ⇒ Q) (α : (LiftF ∘F Hom(-,X)) ⇒ P)
  : presheaf_yoneda_resp (X := X) (β ∘Nv α)
    ≈S β X (presheaf_yoneda_resp (X := X) α).
Proof. reflexivity. Qed.

(** Evaluation is contravariantly natural in the representing object. *)

(** 求值在表示对象上反变自然。 *)

Lemma presheaf_yoneda_natural_object@{u p +} {C : Cat}
    {P : Fct (C^op) SetCat@{u p _ _}} {X Y : C}
    (f : Hom X Y) (α : (LiftF ∘F Hom(-,Y)) ⇒ P)
  : presheaf_yoneda_resp (X := X) (α ∘Nv (LiftF ∘Nl f _*N))
    ≈S fmap P f (presheaf_yoneda_resp (X := Y) α).
Proof.
  change (α X (Lift (f ∘ id)) ≈S fmap P f (α Y (Lift id))).
  transitivity (α X (Lift (id ∘ f))).
  - apply func_proper.
    exact (Lift (transitivity (comp_id_r f) (symmetry (comp_id_l f)))).
  - exact (nat_naturality α f (Lift id)).
Qed.
