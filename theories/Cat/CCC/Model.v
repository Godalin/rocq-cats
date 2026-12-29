From Cats.Cat Require Import
  Core
  Functor.Core
  Natural
  CCC.Core
  CCC.Functor
  CCC.Category.

(** * Cartesian Closed Models of a Signature

    Fix a type of generators. A model interprets each generator
    by a chosen object. A map carries a comparison from the
    target interpretation to the image of the source one. *)

(** * 签名的笛卡尔闭模型

    固定生成元类型。模型为每个生成元选定一个解释对象。
    模型映射给出从目标解释到源解释之像的比较同构。 *)

Minks.Mixin HasGenInterp (B : Type) (C : CCC)
  := { gen : B → C }.

Minks.Struct CCCModel (B : Type)
  over  modelCCC : CCC
  with  hasGenInterp : HasGenInterp [B, modelCCC].

Coercion CCCModel_hasGenInterp : CCCModel >-> HasGenInterp.
Arguments gen {_ _} _ _.
Arguments MakeCCCModel {_} _ _.

(** Keep the isomorphism for each generator as data. Its
    direction matches the extension property of a free model. *)

(** 保留每个生成元处的同构为数据，方向与自由模型的扩张性质一致。 *)

Minks.Mixin HasGenIso {B : Type} (X Y : CCCModel B)
    (F : CCCFct X Y)
  := { gen_iso : ∀ b, gen Y b ≅[Y] F (gen X b) }.

Minks.Struct CCCModelMap {B : Type} (X Y : CCCModel B)
  over  modelMap : CCCFct X Y
  with  hasGenIso : HasGenIso [B, X, Y, modelMap].

Coercion CCCModelMap_hasGenIso : CCCModelMap >-> HasGenIso.
Arguments gen_iso {_ _ _ _} _ _.
Arguments MakeCCCModelMap {_ _ _} _ _.

(** ** Maps and Their Equality

    Compare maps by a natural isomorphism whose components
    on generators commute with the chosen comparisons. *)

(** ** 映射及其相等

    用自然同构比较映射，要求它在生成元上的分量与选定的比较交换。 *)

Section Maps.
Context {B : Type} {X Y : CCCModel B}.

Definition CCCModelMapEq (F G : CCCModelMap X Y)
  := ∃ α : (F : Fct X Y) ≅N (G : Fct X Y),
       ∀ b, α.1 (gen X b) ∘ (gen_iso F b).1 ≈ (gen_iso G b).1.

#[global]
Instance CCCModelMapEq_Equivalence
  : Equivalence CCCModelMapEq.
Proof.
  split.
  - intro F. exists (IdN; nat_id_iso F).
    intro b. apply comp_id_l.
  - intros F G [[α h] e].
    exists (InvN α h; nat_inv_iso α h).
    intro b. rewrite <- e, <- comp_assoc.
    rewrite (fst (h (gen X b)).2). apply comp_id_l.
  - intros F G H [[α h] e] [[β k] d].
    exists (β ∘Nv α; nat_comp_iso β α k h).
    intro b. change ((β (gen X b) ∘ α (gen X b))
      ∘ (gen_iso F b).1 ≈ (gen_iso H b).1).
    rewrite comp_assoc, e. apply d.
Defined.

(** Equip a given CCC functor with its generator comparisons. *)

(** 为给定的笛卡尔闭函子配备生成元比较。 *)

Definition CCCModelMapOfIso (F : CCCFct X Y)
    (β : ∀ b, gen Y b ≅[Y] F (gen X b))
  : CCCModelMap X Y
  := MakeCCCModelMap F (Build_HasGenIso B X Y F β).

End Maps.

Definition IdCCCModelMap {B} (X : CCCModel B)
  : CCCModelMap X X
  := CCCModelMapOfIso (X := X) (Y := X) (IdCCCF X)
    (λ _, iso_refl).

(** First compare in the target, then map the comparison
    in the middle model through the second functor. *)

(** 先在目标中比较，再用第二个函子映射中间模型中的比较。 *)

Definition CompCCCModelMap {B} {X Y Z : CCCModel B}
    (G : CCCModelMap Y Z) (F : CCCModelMap X Y)
  : CCCModelMap X Z
  := CCCModelMapOfIso (X := X) (Y := Z) (CompCCCF G F)
    (λ b, iso_trans (gen_iso G b)
      (fmap G (gen_iso F b).1; fct_is_iso G _ (gen_iso F b).2)).

Definition CCCModelMapS {B} (X Y : CCCModel B)
  : SetC
  := MakeSetC (CCCModelMap X Y)
    {|set_equiv := CCCModelMapEq
    ; set_equivalence := CCCModelMapEq_Equivalence
    |}.

(** Composition pastes two commuting triangles by naturality.
    The category laws retain their natural isomorphisms so that
    clients can evaluate the comparisons at generators. *)

(** 复合利用自然性将两个交换三角形拼起来。
    范畴律保留自然同构，供后续在生成元处计算比较分量。 *)

#[program]
Definition CCCModelCat (B : Type)
  : Cat
  := MakeCat (CCCModel B)
    {|CatHomSet := CCCModelMapS
    ; cat_id := IdCCCModelMap
    ; cat_comp _ _ _ := CompCCCModelMap
    |}.
Next Obligation.
  intros G G' [[β k] d] F F' [[α h] e].
  exists (β ∘Nh α; nat_hcomp_iso β α k h).
  intro b.
  change ((β (F' (gen X b)) ∘ fmap G (α (gen X b)))
    ∘ (fmap G (gen_iso F b).1 ∘ (gen_iso G b).1)
    ≈ fmap G' (gen_iso F' b).1 ∘ (gen_iso G' b).1).
  rewrite comp_assoc, <- (comp_assoc (fmap G _)),
    <- fmap_comp, e, <- comp_assoc, (nat_naturality β),
    comp_assoc, d. reflexivity.
Defined.
Next Obligation.
  exists (CompF_id_r f). intro b.
  change (id ∘ (fmap f id ∘ (gen_iso f b).1)
    ≈ (gen_iso f b).1).
  rewrite fmap_id, !comp_id_l. reflexivity.
Defined.
Next Obligation.
  exists (CompF_id_l f). intro b.
  change (id ∘ ((gen_iso f b).1 ∘ id) ≈ (gen_iso f b).1).
  rewrite comp_id_l. apply comp_id_r.
Defined.
Next Obligation.
  exists (CompF_assoc f g h). intro b.
  change (id ∘ (fmap f (fmap g (gen_iso h b).1)
      ∘ (fmap f (gen_iso g b).1 ∘ (gen_iso f b).1))
    ≈ fmap f (fmap g (gen_iso h b).1 ∘ (gen_iso g b).1)
      ∘ (gen_iso f b).1).
  rewrite comp_id_l, fmap_comp, comp_assoc. reflexivity.
Defined.

(** The forgetful functor keeps the underlying natural
    isomorphism and drops its generator equations. *)

(** 遗忘函子保留底层自然同构，忘掉它在生成元上的方程。 *)

#[program]
Definition CCCModelForgetF (B : Type)
  : Fct (CCCModelCat B) CCCCat
  := MakeFct
    {|fobj X := (X : CCC)
    ; fmap X Y F := (F : CCCFct X Y)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros F G h. exact h.1. Defined.
Next Obligation. reflexivity. Defined.
Next Obligation. reflexivity. Defined.
