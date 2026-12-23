From Cats Require Export
  Cat.Profunctor.Promonad.Core
  Cat.Profunctor.Hom.
From Cats Require Import
  Cat.Core
  Cat.Induced.
From Cats.Set.Category Require Import
  Core
  Product.

Local Open Scope prof_scope.
Local Open Scope promonad_scope.
Local Open Scope ob_scope.

(** * Operations Induced by a Functor

    Reindex the existing Hom profunctor along one supplied functor. Pure
    arrows are its images and sequencing is composition in its target.
    Only the target Hom levels must fit the independent value bounds. *)

(** * 函子诱导的运算

    沿给定函子重索引已有 Hom profunctor。纯箭头为函子像，顺序运算为目标复合。
    只有目标 Hom 层级需要容纳于独立的值界内。 *)

Section FunctorOperations.
Universes u p.
Context {C K : Cat} (F : Fct C K).
Let P : Fct ((C^op) ×C C) (SetCat@{u p _ _}) := FctHomProf F F.

(** Pairing executes the first arrow and then the second arrow. *)

(** 配对先执行第一条箭头，再执行第二条箭头。 *)

Program Definition fct_promonad_seq {X Y Z : C}
  : (P (X,Y) ×S P (Y,Z)) →r P (X,Z)
  := MakeFunS_resp
    {|resp_func xy := {|lower := lower (snd xy) ∘ lower (fst xy)|}|}.
Next Obligation.
  intros [x y] [x' y'] [Ex Ey]. refine {|lower := _|}.
  exact (comp_proper _ _ (lower Ey) _ _ (lower Ex)).
Qed.

(** The original composition and functor laws supply all operation laws. *)

(** 原复合与函子定律提供全部运算定律。 *)

Program Definition FctHasPromonadOps : HasPromonadOps P
  :=
  {|promonad_pure X Y f := {|lower := fmap F f|}
  ; promonad_seq_resp X Y Z := fct_promonad_seq
  ; isPromonadOps :=
      {|promonad_unit_l X Y Z f y := _
      ; promonad_unit_r X Y Z x g := _
      ; promonad_assoc W X Y Z x y z := _
      |}
  |}.
Next Obligation.
  refine {|lower := _|}. cbn. rewrite fmap_id, comp_id_l. reflexivity.
Qed.
Next Obligation.
  refine {|lower := _|}. cbn. rewrite fmap_id, comp_id_r. reflexivity.
Qed.
Next Obligation. refine {|lower := _|}. symmetry. apply comp_assoc. Qed.

(** Bundle exactly that reindexed Hom and its selected operations. *)

(** 打包该重索引 Hom 及其选定运算。 *)

Definition FctPromonadOps : PromonadOps C
  := MakePromonadOps P FctHasPromonadOps.

(** Lowering computations returns the existing induced category. *)

(** 降低计算返回已有诱导范畴。 *)

Program Definition FctPromonadLowerF
  : Fct (PromonadCompCat P FctHasPromonadOps) (InducedCat (@Ob C) F)
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := lower f
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g E. exact (lower E). Qed.
Next Obligation. exact (@fmap_id _ _ _ _ (@isFct C K F) X). Qed.
Next Obligation. reflexivity. Qed.

(** Raising computations retains the original arrow rather than selecting
    any representative of its specified equality. *)

(** 提升计算保留原箭头，而不为指定相等另选代表。 *)

Program Definition FctPromonadRaiseF
  : Fct (InducedCat (@Ob C) F) (PromonadCompCat P FctHasPromonadOps)
  := MakeFct
    {|fobj X := X
    ; fmap X Y f := {|lower := f|}
    ; isFct := {|fmap_proper := _; fmap_id := _; fmap_comp := _|}
    |}.
Next Obligation. intros f g E. exact {|lower := E|}. Qed.
Next Obligation. refine {|lower := _|}. symmetry. exact (@fmap_id _ _ _ _ (@isFct C K F) X). Qed.
Next Obligation. refine {|lower := _|}. reflexivity. Qed.

(** Lowering pure lifting gives the standard induced pure inclusion. *)

(** 降低纯提升得到标准诱导纯嵌入。 *)

Lemma fct_promonad_lower_pure {X Y : C} (f : Hom X Y)
  : fmap FctPromonadLowerF (pureᵖ[FctHasPromonadOps; f]) ≈
      fmap (InducedF F) f.
Proof. reflexivity. Qed.

(** The pure functors compare by an identity-component natural
    isomorphism, rather than equality of their functor-law records. *)

(** 纯函子由恒等分量自然同构比较，而不要求函子定律记录相等。 *)

Program Definition FctPromonadPureN
  : (FctPromonadLowerF ∘F PromonadPureF P FctHasPromonadOps) ⇒ InducedF F
  := MakeNat {|nt X := id|} {|nat_naturality := _|}.
Next Obligation. rewrite comp_id_l, comp_id_r. reflexivity. Qed.

(** Retain identity inverse arrows for the pure comparison. *)

(** 为纯函子比较保留恒等逆箭头。 *)

Definition FctPromonadPureIso
  : (FctPromonadLowerF ∘F PromonadPureF P FctHasPromonadOps) ≅N InducedF F.
Proof.
  exists FctPromonadPureN. intro X. exists id.
  split; apply comp_id_l.
Defined.

(** Lowering after raising is naturally the identity, on the original
    induced category and with identity inverse components. *)

(** 先提升后降低自然同构于原诱导范畴上的恒等，逆分量为恒等。 *)

Program Definition FctPromonadLowerRaiseN
  : (FctPromonadLowerF ∘F FctPromonadRaiseF) ⇒
      (@IdF (InducedCat (@Ob C) F))
  := MakeNat {|nt X := id|} {|nat_naturality := _|}.
Next Obligation. rewrite comp_id_l, comp_id_r. reflexivity. Qed.

(** The comparison stores the same identity arrow as its specified inverse. *)

(** 比较将同一恒等箭头存为指定逆。 *)

Definition FctPromonadLowerRaiseIso
  : (FctPromonadLowerF ∘F FctPromonadRaiseF) ≅N
      (@IdF (InducedCat (@Ob C) F)).
Proof.
  exists FctPromonadLowerRaiseN. intro X. exists id.
  split; apply comp_id_l.
Defined.

(** Raising after lowering is naturally the identity on computations,
    without asking for equality of the lifted law witnesses. *)

(** 先降低后提升自然同构于计算上的恒等，不要求提升后的定律见证相等。 *)

Program Definition FctPromonadRaiseLowerN
  : (FctPromonadRaiseF ∘F FctPromonadLowerF) ⇒
      (@IdF (PromonadCompCat P FctHasPromonadOps))
  := MakeNat {|nt X := id|} {|nat_naturality := _|}.
Next Obligation.
  refine {|lower := _|}. cbn.
  rewrite !fmap_id, comp_id_l, comp_id_r. reflexivity.
Qed.

(** The reverse comparison also retains identity inverse components. *)

(** 反向比较也保留恒等逆分量。 *)

Definition FctPromonadRaiseLowerIso
  : (FctPromonadRaiseF ∘F FctPromonadLowerF) ≅N
      (@IdF (PromonadCompCat P FctHasPromonadOps)).
Proof.
  exists FctPromonadRaiseLowerN. intro X. exists id.
  split; apply comp_id_l.
Defined.

End FunctorOperations.
