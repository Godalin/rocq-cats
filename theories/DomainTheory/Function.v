From Cats.DomainTheory Require Export Core.
From Cats.Cat Require Export
  Terminal Product.Core Exponential.Core CCC.Core.

#[local]
Open Scope order_scope.

(** * Function Domains

    The common ambient level accommodates points, comparisons
    and small families. A Scott map stores a law quantifying
    over index types, so their level is strictly smaller. *)

(** * 函数域

    共同的环境宇宙容纳点、比较见证和小族。Scott 映射保存
    对指标类型量化的定律，故指标宇宙严格小于环境宇宙。 *)

Section Functions.
Universes u i.
Constraint i < u.
Context (D E : DCPO@{u u u i}).

Definition ScottPoset
  : Poset@{u u u}.
Proof.
  refine (@PosetOfRelation (ScottMap D E)
    (λ f g, ∀ x, f x ≤ g x) _).
  split.
  - intros f x. reflexivity.
  - intros f g h a b x. exact (transitivity (a x) (b x)).
Defined.

(** Take the join separately at each argument. To show that
    the result preserves joins, bound each row by a common
    upper bound for the columns. *)

(** 在每个自变量处逐点取上确界。为证明所得映射保持上确界，
    用各列的公共上界逐行估计。 *)

Section Pointwise.
Context {I : Type@{i}} (f : I → ScottPoset) (h : is_directed f).

Definition eval_directed (x : D)
  : is_directed (λ j, f j x).
Proof.
  split; [exact (fst h)|]. intros j k.
  destruct (snd h j k) as [l [a b]]. exists l. exact (a x, b x).
Defined.

Definition point_join (x : D)
  : E
  := djoin _ (eval_directed x).

Definition point_join_mono
  : is_monotone D E point_join.
Proof.
  intros x y p. apply djoin_leq. intro j.
  transitivity (f j y).
  - exact (scott_mono (f := f j) _ _ p).
  - exact (leq_djoin _ (eval_directed y) j).
Defined.

Definition ScottJoin
  : ScottPoset.
Proof.
  refine (@MakeScottMap D E point_join _).
  constructor; [exact point_join_mono|].
  intros J a d. split.
  - intro j. exact (point_join_mono _ _ (leq_djoin a d j)).
  - intros z b. change (point_join (djoin a d) ≤ z).
    apply djoin_leq. intro j.
    apply (snd (scott_join (f := f j) a d)). intro k.
    exact (leq_trans _ _ _ (leq_djoin _ (eval_directed (a k)) j)
      (b k)).
Defined.

End Pointwise.

Definition ScottPoset_HasDJoin
  : HasDJoin@{u u u i} ScottPoset.
Proof.
  refine {|djoin := @ScottJoin; djoin_universal := _|}.
  intros I f h. split.
  - intros j x. exact (leq_djoin _ (eval_directed f h x) j).
  - intros g k x. exact (djoin_leq _ (eval_directed f h x)
      (g x) (λ j, k j x)).
Defined.

Definition ScottExp
  : DCPO@{u u u i}
  := DCPOOfPoset ScottPoset ScottPoset_HasDJoin.

End Functions.

(** ** Joint Continuity of Evaluation

    Given two indices, directedness supplies one above both.
    Hence the diagonal already has the same join as the full
    two-index family of evaluations. *)

(** ** 求值的联合连续性

    有向性为任意两个指标给出共同的上界指标。
    因而对角族与整个双指标求值族具有相同的上确界。 *)

Section Evaluation.
Universes u i.
Constraint i < u.
Context {D E : DCPO@{u u u i}}.

Lemma ScottExp_at (f g : ScottExp D E) (e : f ≈S g) (x : D)
  : f x ≈S g x.
Proof. exact (leq_antisym _ _ (fst e x) (snd e x)). Qed.

Lemma ScottExp_ext (f g : ScottExp D E) (e : ∀ x, f x ≈S g x)
  : f ≈S g.
Proof.
  split; intro x; apply leq_of_equiv; [apply e|symmetry; apply e].
Qed.

Lemma eval_join {I : Type@{i}} (f : I → ScottExp D E)
    (a : I → D) (h : is_directed f) (k : is_directed a)
    (both : ∀ j l, ∃ t, f j ≤ f t ∧ a l ≤ a t)
  : is_ajoin (λ j, f j (a j)) (djoin f h (djoin a k)).
Proof.
  split.
  - intro j. exact (leq_trans _ _ _
      (scott_mono (f := f j) _ _ (leq_djoin a k j))
      (leq_djoin f h j (djoin a k))).
  - intros z b.
    change (point_join D E f h (djoin a k) ≤ z).
    apply djoin_leq. intro j.
    apply (snd (scott_join (f := f j) a k)). intro l.
    destruct (both j l) as [t [p q]].
    exact (leq_trans _ _ _ (p (a l))
      (leq_trans _ _ _ (scott_mono (f := f t) _ _ q) (b t))).
Qed.

End Evaluation.

(** ** Binary Products

    The order, directed joins and pairing are componentwise.
    Equality compares both coordinates in both directions. *)

(** ** 二元积

    序、有向上确界与配对都逐分量给出。相等逐分量比较两个方向。 *)

Section Products.
Universes u i.
Constraint i < u.
Context (D E : DCPO@{u u u i}).

Definition DProdPoset
  : Poset@{u u u}.
Proof.
  refine (@PosetOfRelation (D * E)%type
    (λ x y, fst x ≤ fst y ∧ snd x ≤ snd y) _).
  split.
  - intro x. split; reflexivity.
  - intros x y z p q. exact (transitivity (fst p) (fst q),
      transitivity (snd p) (snd q)).
Defined.

Definition DProdPoset_HasDJoin
  : HasDJoin@{u u u i} DProdPoset.
Proof.
  assert (p : is_monotone DProdPoset D fst) by exact (λ _ _, fst).
  assert (q : is_monotone DProdPoset E snd) by exact (λ _ _, snd).
  refine {|djoin I a h := (djoin _ (directed_image p h),
            djoin _ (directed_image q h))
          ; djoin_universal := _|}.
  intros I a h. split.
  - intro j. exact (leq_djoin _ (directed_image p h) j,
      leq_djoin _ (directed_image q h) j).
  - intros z k. split.
    + exact (djoin_leq _ (directed_image p h) _ (λ j, fst (k j))).
    + exact (djoin_leq _ (directed_image q h) _ (λ j, snd (k j))).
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
  - intros I a h. split.
    + intro j. exact (fst (scott_join (f := f) a h) j,
        fst (scott_join (f := g) a h) j).
    + intros z b. exact (snd (scott_join (f := f) a h) _
        (λ j, fst (b j)), snd (scott_join (f := g) a h) _
        (λ j, snd (b j))).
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
  assert (r : PreOrder (λ _ _ : unit, unit)).
  { split; [exact (λ _, tt) | exact (λ _ _ _ _ _, tt)]. }
  refine (DCPOOfPoset (@PosetOfRelation unit _ r) _).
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
