From Cats.DomainTheory.DCPO Require Export
  Function.
From Cats.Cat Require Export
  Terminal
  Product.Core
  Exponential.Core
  CCC.Core.

#[local]
Open Scope order_scope.

(** * Products and Exponentials of DCPOs

    The order, directed joins and pairing are componentwise.
    Equality compares both coordinates in both directions. *)

(** * 有向完备偏序的积与指数

    序、有向上确界与配对都逐分量给出。相等逐分量比较两个方向。 *)

Section Products.
Universes u i.
Constraint i < u.
Context (D E : DCPO@{u u u i}).

Definition DProdPoset
  : Poset@{u u u}
  := PairPoset D E.

Definition DProdPoset_HasDJoin
  : HasDJoin@{u u u i} DProdPoset.
Proof.
  assert (p : is_monotone DProdPoset D fst) by exact (λ _ _, fst).
  assert (q : is_monotone DProdPoset E snd) by exact (λ _ _, snd).
  refine {|djoin I a h := (djoin _ (directed_image p h),
            djoin _ (directed_image q h))
          ; djoin_universal := _|}.
  intros I a h. apply (pair_ajoin (D := D) (E := E));
    apply djoin_universal.
Defined.

Definition DProd
  : DCPO@{u u u i}
  := DCPOOfPoset DProdPoset DProdPoset_HasDJoin.

Definition ScottFst
  : ScottMap DProd D.
Proof.
  refine (MakeScottMap fst _). constructor.
  - exact (λ _ _, fst).
  - intros I a h. apply djoin_universal.
Defined.

Definition ScottSnd
  : ScottMap DProd E.
Proof.
  refine (MakeScottMap snd _). constructor.
  - exact (λ _ _, snd).
  - intros I a h. apply djoin_universal.
Defined.

End Products.

Definition ScottConst {D E : DCPO} (y : E)
  : ScottMap D E.
Proof.
  refine (MakeScottMap (λ _, y) _). constructor.
  - intros x z p. exact (reflexivity y).
  - intros I a h. split.
    + intro j. change (y ≤ y). reflexivity.
    + intros z b. exact (b (fst h)).
Defined.

Definition ScottPair {D E F : DCPO}
    (f : ScottMap F D) (g : ScottMap F E)
  : ScottMap F (DProd D E).
Proof.
  refine (MakeScottMap (λ x, (f x, g x)) _). constructor.
  - intros x y e. exact (scott_mono (f := f) _ _ e,
      scott_mono (f := g) _ _ e).
  - intros I a h. exact (pair_ajoin (D := D) (E := E)
      (λ j, (f (a j), g (a j))) (scott_join (f := f) a h)
      (scott_join (f := g) a h)).
Defined.

(** ** Evaluation and Currying

    The transpose is continuous because each evaluation at a
    fixed argument is continuous. *)

(** ** 求值与柯里化

    固定任意自变量的求值都连续，因而转置映射连续。 *)

Section Exponentials.
Universes u i.
Constraint i < u.
Context {D E F : DCPO@{u u u i}}.

Definition ScottEval
  : ScottMap (DProd (ScottExp D E) D) E.
Proof.
  refine (MakeScottMap (λ p, fst p (snd p)) _).
  constructor.
  - intros [f x] [g y] [a b].
    exact (leq_trans _ _ _ (a x) (scott_mono (f := g) _ _ b)).
  - intros I a h. apply eval_join.
    intros j k. destruct (snd h j k) as [l [p q]].
    exists l. exact (fst p, snd q).
Defined.

Definition ScottLambda (f : F → ScottExp D E)
    (h : ∀ x : D, IsScott F E (λ z, f z x))
  : ScottMap F (ScottExp D E).
Proof.
  refine (MakeScottMap f _). constructor.
  - intros z w p x. exact (@scott_mono _ _ _ (h x) z w p).
  - intros I a d. split.
    + intros j x. exact (fst (@scott_join _ _ _ (h x) I a d) j).
    + intros g b x. exact (snd (@scott_join _ _ _ (h x) I a d)
        (g x) (λ j, b j x)).
Defined.

Definition ScottCurry (f : ScottMap (DProd F D) E)
  : ScottMap F (ScottExp D E).
Proof.
  refine (ScottLambda
    (λ z, ScottComp f (ScottPair (ScottConst z) (ScottId D))) _).
  intro x. exact (ScottMap_isScott _ _
    (ScottComp f (ScottPair (ScottId F) (ScottConst x)))).
Defined.

End Exponentials.

(** ** The Cartesian Closed Category of Dcpos

    The singleton is terminal. Pairing and transposition use
    the selected products and compute on the underlying maps. *)

(** ** 有向完备偏序的笛卡尔闭范畴

    单点对象为终对象。配对与转置使用同一份选定积，
    在底层映射上直接计算。 *)

Definition UnitDCPO@{u i +}
  : DCPO@{u u u i}.
Proof.
  refine (DCPOOfPoset UnitPoset _).
  refine {|djoin _ _ _ := tt; djoin_universal := _|}.
  intros I a h. exact (λ _, tt, λ _ _, tt).
Defined.

Definition DCPOCat_HasTerminal
  : HasTerminal DCPOCat.
Proof.
  refine {|Term := UnitDCPO; terminal_universal := _|}.
  intro X. exists (@ScottConst X UnitDCPO tt).
  split; [exact I|]. intros f _ x. exact (tt, tt).
Defined.

Definition DCPOCat_HasProduct
  : HasProduct DCPOCat.
Proof.
  refine (@Build_HasProduct DCPOCat DProd ScottFst ScottSnd _).
  intros D E Z f g. exists (ScottPair f g). split.
  - split; intro z; reflexivity.
  - intros k [p q] z.
    destruct (fst (poset_equiv _ _) (p z)) as [a b].
    destruct (fst (poset_equiv _ _) (q z)) as [c d].
    exact ((a, c), (b, d)).
Defined.

Definition DCPOCat_HasExponential
  : HasExponential DCPOCat_HasProduct.
Proof.
  refine (@Build_HasExponential DCPOCat DCPOCat_HasProduct
    (λ Y X, ScottExp X Y) (λ _ _, ScottEval) _).
  intros D E Z f. exists (ScottCurry f). split.
  - intros [z x]. reflexivity.
  - intros k h z. split; intro x.
    + exact (fst (fst (poset_equiv _ _) (h (z, x)))).
    + exact (snd (fst (poset_equiv _ _) (h (z, x)))).
Defined.

Definition DCPOCCC
  : CCC
  := MakeCCC DCPOCat DCPOCat_HasTerminal
    DCPOCat_HasProduct DCPOCat_HasExponential.
