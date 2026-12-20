From Cats Require Export
  Algebra.Monoid.Category
  Cat.Monoidal.Free.
From Cats Require Import
  Cat.Functor.Core
  Cat.FreeObject.Adjunction
  Cat.Monoidal.Cartesian
  Cat.Monoidal.Monoid
  Instance.Set.Core
  Instance.Set.Product
  Instance.Set.Terminal
  Instance.Set.Colimit
  Instance.Set.Distribution
  Instance.Set.Monoid.

Local Open Scope algebra_scope.

(** * Words on a Setoid

    Use the countable sum of finite cartesian powers. The setoid sum
    and the curried mediators share an ambient bound for letters and
    equivalences. A word keeps its length and its tuple of letters. *)

(** * 广集上的词

    取有限笛卡尔幂的可数余积。广集余积与柯里化的中介共用一个容纳
    字母与相等见证的宇宙上界。词保留长度和字母元组。 *)

Section Words.
Universe u.
Let C := SetCat@{u u _ _}.
Context (G : C).

Definition SetWordSum
  : HasWordSum G.
Proof.
  pose (H := SetCat_IndexedCoproductColimit (DiscreteF (TensorPower G))).
  refine (WordsOfCoproduct G (HC := H) _ _).
  - intros P W i S. exact (set_sum_l S G).
  - intros P W i S. exact (set_sum_r S _).
Defined.

Local Existing Instance SetWordSum.

(** Read the existing free monoid object as a setoid monoid. *)

(** 将已有的自由幺半群对象读作广集幺半群。 *)

Definition FreeMonoid
  : Monoid
  := SetObjMonoid (FreeMonoidObj G).

Definition letter_resp
  : G →r FreeMonoid
  := word_single G.

(** Every representative is empty or has a first letter. The
    multiplication by a singleton computes to prefixing that letter,
    so the induction principle needs no transport of its motive. *)

(** 每个代表要么为空，要么有首字母。单字词左乘直接计算为添加首字母，
    因而归纳原理不需要对动机作运输。 *)

Definition word_induction (P : FreeMonoid → Type)
    (empty : P 1)
    (step : ∀ (a : G) w, P w → P (letter_resp a ⋅ w))
  : ∀ w, P w.
Proof.
  intros [n w]. revert w. induction n as [|n IH].
  - intros []. exact empty.
  - intros [a w]. exact (step a _ (IH w)).
Defined.

(** A letter assignment extends by the categorical word fold. *)

(** 字母赋值通过范畴论中的词折叠延拓。 *)

Context (M : Monoid@{u u _}) (f : G →r M).

Definition extend_letters
  : MonoidMap FreeMonoid M
  := SetMonoidRoundtripN M
      ∘ fmap SetObjMonoidF
          (X := FreeMonoidObj G) (Y := SetMonoidObj M)
          (word_fold (SetMonoidObj M) f;
           word_fold_hom (SetMonoidObj M) f).

Lemma extend_letters_β (x : G)
  : extend_letters (letter_resp x) ≈S f x.
Proof. exact (word_fold_single (SetMonoidObj M) f x). Qed.

Lemma extend_letters_unique (g : MonoidMap FreeMonoid M)
    (E : g ∘r letter_resp ≈S f)
  : @HomEq MonoidCat FreeMonoid M g extend_letters.
Proof.
  refine (word_fold_unique (SetMonoidObj M) f g _ E).
  exact (fmap SetMonoidObjF g
    ∘ SetObjComparisonInv (FreeMonoidObj G)).2.
Qed.

End Words.

(** ** The Free and Forgetful Adjunction

    The forgetful functor retains the underlying setoid. Unique
    extension on generators supplies the functor and adjunction
    through the general free-object theorem. *)

(** ** 自由与忘却伴随

    忘却函子保留幺半群的底层广集。
    由生成元上的唯一延拓，通过一般自由对象定理得到函子和伴随。 *)

Section FreeWords.
Universe u.
Let U : Fct MonoidCat (SetCat@{u u _ _})
  := MonoidForgetF.

Definition letters_universal (G : SetCat@{u u _ _})
  : is_universal_arrow U (A := FreeMonoid G) (letter_resp G).
Proof.
  intros M f. exists (extend_letters G M f).
  refine {|this := extend_letters_β G M f; that := _|}.
  intros g E. exact (extend_letters_unique G M f g E).
Defined.

(** Finite words are the default free objects for [MonoidForgetF]. *)

(** 有限词是 [MonoidForgetF] 的默认自由对象。 *)

Global Instance MonoidForgetF_HasFreeObj
  : HasFreeObj U
  := FreeObjOfUniversal U FreeMonoid letter_resp letters_universal.

Definition FreeMonoidF
  : Fct SetCat MonoidCat
  := FreeFct U.

Definition FreeMonoidAdj
  : FreeMonoidF ⊣ U
  := FreeAdj U.

End FreeWords.
