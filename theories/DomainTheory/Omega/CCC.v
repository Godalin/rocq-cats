From Cats.DomainTheory.Omega Require Export
  Function.
From Cats.Cat Require Export
  Terminal
  Product.Core
  Exponential.Core
  CCC.Core.

#[local]
Open Scope order_scope.

(** * Products and Exponentials of ωCPOs

    All continuous maps are allowed. The product order and
    its joins are coordinatewise. *)

(** * ωCPO 的积与指数

    这里允许所有连续映射。积上的序及上确界逐坐标给出。 *)

Section Products.
Context (D E : OmegaCPO).

Definition PairPoset_HasOmegaJoin
  : HasOmegaJoin (PairPoset D E).
Proof.
  refine {|omega_join (a : nat → PairPoset D E)
             (h : is_omega_chain a) :=
             (omega_join (λ n, fst (a n)) (λ n, fst (h n)),
              omega_join (λ n, snd (a n)) (λ n, snd (h n)))
          ; omega_join_universal := _
          |}.
  intros a h. apply (pair_ajoin (D := D) (E := E));
    apply omega_join_universal.
Defined.

Definition OmegaProd
  : OmegaCPO
  := OmegaCPOOfPoset (PairPoset D E) PairPoset_HasOmegaJoin.

Definition OmegaFst
  : OmegaMap OmegaProd D.
Proof.
  refine (MakeOmegaMap fst _). constructor.
  - exact (λ _ _, fst).
  - intros a h. apply omega_join_universal.
Defined.

Definition OmegaSnd
  : OmegaMap OmegaProd E.
Proof.
  refine (MakeOmegaMap snd _). constructor.
  - exact (λ _ _, snd).
  - intros a h. apply omega_join_universal.
Defined.

End Products.

Definition OmegaConst {D E : OmegaCPO} (y : E)
  : OmegaMap D E.
Proof.
  refine (MakeOmegaMap (λ _, y) _). constructor.
  - intros x z p. reflexivity.
  - intros a h. split.
    + intro n. change (y ≤ y). reflexivity.
    + intros z b. exact (b O).
Defined.

(** A bottom in the codomain suffices for a least function.
    A pair needs a bottom in each factor. *)

(** 陪域有底即可给出最小函数。积则要求两个因子各自有底。 *)

Definition OmegaExp_HasBottom (D E : OmegaCPO) `{!HasBottom E}
  : HasBottom (OmegaExp D E).
Proof.
  refine (BottomOfLeast (S := OmegaExp D E) (OmegaConst ⊥) _).
  intros f x. apply bottom_leq.
Defined.

Definition OmegaProd_HasBottom (D E : OmegaCPO)
    `{!HasBottom D} `{!HasBottom E}
  : HasBottom (OmegaProd D E).
Proof.
  refine (BottomOfLeast (S := OmegaProd D E) (⊥, ⊥) _).
  intros [x y]. exact (bottom_leq x, bottom_leq y).
Defined.

Definition OmegaPair {D E F : OmegaCPO}
    (f : OmegaMap F D) (g : OmegaMap F E)
  : OmegaMap F (OmegaProd D E).
Proof.
  refine (MakeOmegaMap (λ x, (f x, g x)) _). constructor.
  - intros x y e. exact (omega_mono (f := f) _ _ e,
      omega_mono (f := g) _ _ e).
  - intros a h. exact (pair_ajoin (D := D) (E := E)
      (λ n, (f (a n), g (a n))) (omega_continuous (f := f) a h)
      (omega_continuous (f := g) a h)).
Defined.

(** ** Evaluation and Transposition

    Evaluation uses the diagonal chain. The transpose preserves
    joins because each of its evaluations at a fixed input does. *)

(** ** 求值与转置

    求值使用对角链。转置在每个固定输入处都保持上确界，
    所以它本身也保持上确界。 *)

Section Exponentials.
Context {D E F : OmegaCPO}.

Definition OmegaEval
  : OmegaMap (OmegaProd (OmegaExp D E) D) E.
Proof.
  refine (MakeOmegaMap (λ p, fst p (snd p)) _). constructor.
  - intros [f x] [g y] [p q].
    exact (leq_trans _ _ _ (p x) (omega_mono (f := g) _ _ q)).
  - intros a h. exact (omega_eval_join (λ n, fst (a n))
      (λ n, snd (a n)) (λ n, fst (h n)) (λ n, snd (h n))).
Defined.

Definition OmegaLambda (f : F → OmegaExp D E)
    (h : ∀ x : D, IsOmegaContinuous F E (λ z, f z x))
  : OmegaMap F (OmegaExp D E).
Proof.
  refine (MakeOmegaMap f _). constructor.
  - intros z w p x. exact (@omega_mono _ _ _ (h x) z w p).
  - intros a k. split.
    + intros n x. exact (fst (@omega_continuous _ _ _ (h x) a k) n).
    + intros g b x. exact (snd (@omega_continuous _ _ _ (h x) a k)
        (g x) (λ n, b n x)).
Defined.

Definition OmegaCurry (f : OmegaMap (OmegaProd F D) E)
  : OmegaMap F (OmegaExp D E).
Proof.
  refine (OmegaLambda
    (λ z, OmegaComp f (OmegaPair (OmegaConst z) (OmegaId D))) _).
  intro x. exact (OmegaMap_isOmegaContinuous _ _
    (OmegaComp f (OmegaPair (OmegaId F) (OmegaConst x)))).
Defined.

End Exponentials.

(** The singleton, binary products and the continuous function
    spaces give the chosen cartesian closed structure. *)

(** 单点对象、二元积与连续函数空间给出选定的笛卡尔闭结构。 *)

Definition UnitOmegaCPO
  : OmegaCPO.
Proof.
  refine (OmegaCPOOfPoset UnitPoset _).
  refine {|omega_join _ _ := tt; omega_join_universal := _|}.
  intros a h. exact (λ _, tt, λ _ _, tt).
Defined.

Definition OmegaCPOCat_HasTerminal
  : HasTerminal OmegaCPOCat.
Proof.
  refine {|Term := UnitOmegaCPO; terminal_universal := _|}.
  intro X. exists (@OmegaConst X UnitOmegaCPO tt).
  split; [exact I|]. intros f _ x. exact (tt, tt).
Defined.

Definition OmegaCPOCat_HasProduct
  : HasProduct OmegaCPOCat.
Proof.
  refine (@Build_HasProduct OmegaCPOCat OmegaProd
    OmegaFst OmegaSnd _).
  intros D E Z f g. exists (OmegaPair f g). split.
  - split; intro z; reflexivity.
  - intros k [p q] z.
    destruct (fst (poset_equiv _ _) (p z)) as [a b].
    destruct (fst (poset_equiv _ _) (q z)) as [c d].
    exact ((a, c), (b, d)).
Defined.

Definition OmegaCPOCat_HasExponential
  : HasExponential OmegaCPOCat_HasProduct.
Proof.
  refine (@Build_HasExponential OmegaCPOCat OmegaCPOCat_HasProduct
    (λ Y X, OmegaExp X Y) (λ _ _, OmegaEval) _).
  intros D E Z f. exists (OmegaCurry f). split.
  - intros [z x]. reflexivity.
  - intros k h z. split; intro x.
    + exact (fst (fst (poset_equiv _ _) (h (z, x)))).
    + exact (snd (fst (poset_equiv _ _) (h (z, x)))).
Defined.

Definition OmegaCPOCCC
  : CCC
  := MakeCCC OmegaCPOCat OmegaCPOCat_HasTerminal
    OmegaCPOCat_HasProduct OmegaCPOCat_HasExponential.
