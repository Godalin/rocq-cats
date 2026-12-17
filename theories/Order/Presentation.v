From Cats Require Export
  Order.Category
  Cat.Thin.
From Cats Require Import
  Cat.CatCat.

Local Open Scope order_scope.

(** * Posets and Skeletal Thin Categories

    Comparisons become arrows and the original setoid equality acts
    on their endpoints. The equality of parallel arrows can live in
    a universe independent of both comparisons and object equality. *)

(** * 偏序与骨架薄范畴

    比较成为箭头，原广集的相等作用于箭头端点。平行箭头的相等可位于
    独立于比较和对象相等的宇宙。 *)

Global Program Instance PreorderThinCatAt_IsThin
    {X : Type} (R : crelation X) `{!PreOrder R}
  : IsThin (PreorderThinCatAt R)
  := {|thin_eq _ _ _ _ := tt|}.

(** A preorder already supplies object equality and its action. *)

(** 预序已经给出对象相等及其作用。 *)

Program Definition OrderCatAt_HasObEq (P : Preorder)
  : HasObEq (PreorderThinCatAt (@leq P _))
  :=
  {|ObEq := carrier_equiv P
  ; ob_eq_hom := leq_of_equiv
  ; isObEq :=
    {|ObEq_Equivalence := carrier_setoid P
    ; ob_eq_hom_id := _
    ; ob_eq_hom_comp := _
    |}
  |}.
Next Obligation. exact tt. Qed.
Next Obligation. exact tt. Qed.

(** Antisymmetry supplies precisely the additional skeletal law. *)

(** 反对称性恰好给出额外的骨架性定律。 *)

Program Definition PosetThinCat (P : Poset) : SkeletalThinCat
  := MakeSkeletalThinCat (PreorderThinCatAt (@leq P _))
       (OrderCatAt_HasObEq P)
       {|ob_eq_of_iso _ _ i := leq_antisym _ _ i.1 i.2.1|} _.

(** ** Reading an Order from a Category

    Read arrows as comparisons on the chosen object setoid. Their
    composition gives transitivity. Thinness and skeletality together
    turn opposite arrows into equality. *)

(** ** 从范畴读出序

    以选定对象广集上的箭头为比较。复合给出传递性。薄性与骨架性共同
    将相反方向的箭头转化为相等。 *)

Program Definition EqCatPreorder (C : EqCat) : Preorder
  := MakePreorder (ObSet C) {|leq := @Hom C|}
       {|leq_of_equiv _ _ := ob_eq_hom
       ; leq_trans _ _ _ f g := g ∘ f
       |}.

Program Definition ThinPoset (C : SkeletalThinCat) : Poset
  := PosetOfPreorder (EqCatPreorder C)
       {|leq_antisym _ _ f g := ob_eq_of_iso (thin_iso f g)|}.

(** ** Actions on Maps

    A monotone map acts by its selected comparison map. In the reverse
    direction an ordinary functor already preserves object equality. *)

(** ** 映射上的作用

    单调映射以给定的比较映射作用于箭头。反过来，普通函子自动保持对象相等。 *)

Definition PosetMapF {P Q : Poset} (f : MonotoneMapS P Q)
  : Fct (PosetThinCat P) (PosetThinCat Q)
  := @ThinF (PosetThinCat P) (PosetThinCat Q) _ f.1 f.2.

Program Definition PosetThinF : Fct PosetCat SkeletalThinCatCat
  := MakeFct
    {|fobj := PosetThinCat
    ; fmap P Q := @PosetMapF P Q
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g E. apply thin_nat_iso. intro x.
  exact (@iso_of_ob_eq (PosetThinCat Y) _ _ _ (E x)).
Defined.
Next Obligation. apply thin_nat_iso. intro x. reflexivity. Defined.
Next Obligation. apply thin_nat_iso. intro x. reflexivity. Defined.

Definition thin_poset_map {C D : SkeletalThinCat} (F : Fct C D)
  : MonotoneMapS (ThinPoset C) (ThinPoset D)
  := (@fobj_resp C D _ _ F (skeletal_thin_IsEqF F);
       λ X Y h, fmap F h).

Program Definition ThinPosetF : Fct SkeletalThinCatCat PosetCat
  := MakeFct
    {|fobj := ThinPoset
    ; fmap C D := @thin_poset_map C D
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros F G i x. exact (ob_eq_of_iso (i.1 x; i.2 x)).
Defined.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** ** The Two Round Trips

    Returning to a poset keeps its elements, equality and comparisons.
    Returning to a category changes the equality of parallel arrows to
    the singleton relation. The identity actions in both directions are
    functorial by thinness. *)

(** ** 两个往返

    偏序往返保留元素、相等和比较。范畴往返将平行箭头的相等换为单元素
    关系。由薄性，两个方向的恒等作用均满足函子定律。 *)

Program Definition poset_recovery (P : Poset)
  : MonotoneMapS (ThinPoset (PosetThinCat P)) P
  := (MakeFunS_resp {|resp_func x := x|}; λ _ _ h, h).
Next Obligation. intros x y e. exact e. Qed.

Program Definition poset_comparison (P : Poset)
  : MonotoneMapS P (ThinPoset (PosetThinCat P))
  := (MakeFunS_resp {|resp_func x := x|}; λ _ _ h, h).
Next Obligation. intros x y e. exact e. Qed.

Program Definition PosetThinRoundtripN
  : ThinPosetF ∘F PosetThinF ⇒ @IdF PosetCat
  := MakeNat {|nt P := poset_recovery P|} {|nat_naturality := _|}.
Next Obligation. intro x. reflexivity. Qed.

Definition poset_thin_roundtrip_iso
  : ThinPosetF ∘F PosetThinF ≅N @IdF PosetCat.
Proof.
  exists PosetThinRoundtripN. intro P.
  exists (poset_comparison P). split; intro x; reflexivity.
Defined.

Definition ThinRecoveryF (C : SkeletalThinCat)
  : Fct (PosetThinCat (ThinPoset C)) C
  := @ThinF (PosetThinCat (ThinPoset C)) C _ (λ X, X) (λ _ _ f, f).

Definition ThinComparisonF (C : SkeletalThinCat)
  : Fct C (PosetThinCat (ThinPoset C))
  := @ThinF C (PosetThinCat (ThinPoset C)) _ (λ X, X) (λ _ _ f, f).

Program Definition ThinPosetRoundtripN
  : PosetThinF ∘F ThinPosetF ⇒ @IdF SkeletalThinCatCat
  := MakeNat {|nt C := ThinRecoveryF C|} {|nat_naturality := _|}.
Next Obligation. apply thin_nat_iso. intro x. reflexivity. Defined.

Definition thin_poset_roundtrip_iso
  : PosetThinF ∘F ThinPosetF ≅N @IdF SkeletalThinCatCat.
Proof.
  exists ThinPosetRoundtripN. intro C.
  exists (ThinComparisonF C). split; apply thin_nat_iso;
    intro x; reflexivity.
Defined.

(** The category of posets is equivalent to the full category of
    skeletal thin categories with their specified object equalities. *)

(** 偏序范畴等价于带指定对象相等的骨架薄范畴所成的满子范畴。 *)

Definition poset_thin_equiv : PosetCat ≃C SkeletalThinCatCat
  := (PosetThinF; (ThinPosetF;
       (poset_thin_roundtrip_iso, thin_poset_roundtrip_iso))).
