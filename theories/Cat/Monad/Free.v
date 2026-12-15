From Cats Require Export
  Cat.Monad.Monoid
  Cat.Monoidal.Free.
From Cats Require Import
  Cat.Bicategory.Core
  Cat.Bicategory.Cat
  Cat.CatCat
  Cat.Monoidal.Endomorphism.

(** * Free Monads on Endofunctors

    The words are iterates of the generator under composition.
    Restrict to generators admitting the indicated tensor-stable sum.
    No strength or preservation by all endofunctors is assumed. *)

(** * 自函子上的自由 Monad

    词是生成自函子关于复合的迭代。只考虑存在指定张量稳定余积的生成元，
    无须强度，也不要求所有自函子都保持余积。 *)

Section Iterates.
Context {C : Cat} (F : Fct C C)
  `{HS : !@HasWordSum (FctCat C C) (EndofctMonoidal C) F}.

Definition FreeM : Monad C := MonoidMonad (FreeMonoidObj F).

Definition free_monad_inj : F ⇒ FreeM := word_single F.

(** Every natural transformation into a monad extends uniquely to a
    monad morphism, up to componentwise equality. *)

(** 到 Monad 的自然变换在逐分量相等意义下唯一延拓为 Monad 态射。 *)

Definition free_monad_extend (M : Monad C) (f : F ⇒ M)
  : ∃ g : FreeM ⇒ M,
      is_unique (λ g, is_monad_hom FreeM M g ∧
        (g ∘Nv free_monad_inj) ≈N f) g
  := word_extension (MonadMonoid M) (is_monad_hom FreeM M)
       (monad_monoid_hom FreeM M) f.

End Iterates.

(** ** Constructing the Word Sum

    Precomposition evaluates a pointwise coproduct at a different
    object. Only postcomposition needs a preservation hypothesis on
    the generator. Use the actual tensor of endofunctors throughout. *)

(** ** 构造词的余积

    预合成只把逐点余积的求值换到另一个对象。只有后合成需要生成元满足
    保持性条件。全程使用自函子上的实际张量。 *)

Section Pointwise.
Context {C : Cat}.
Let K := FctCat C C.
Let MC := EndofctMonoidal C.

Definition pointwise_legs (P : nat → K) (W : K) (i : ∀ n, Hom[K] (P n) W)
  := ∀ X, is_sum (P := λ n, P n X) (W := W X) (λ n, i n X).

Definition iterate_sum_r (G : K) (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W) (S : pointwise_legs P W i)
  : pointwise_legs (λ n, P n ∘F G) (W ∘F G)
      (λ n, tensor_map (IM := HasMonoidal_interchange MC) (i n) id[G]).
Proof.
  intro X. refine (sum_equiv (i := λ n, i n (G X)) _ (S (G X))).
  intro n. symmetry.
  etransitivity.
  - exact (@endomorphism_tensor_map CatBicat C G G (P n) W
      (i n) id[G] X).
  - change (i n (G X) ∘ fmap (P n) id ≈ i n (G X)).
    rewrite fmap_id. apply comp_id_r.
Defined.

Definition iterate_sum_l (F : K) (L : preserves_sums F)
    (P : nat → K) (W : K)
    (i : ∀ n, Hom[K] (P n) W) (S : pointwise_legs P W i)
  : pointwise_legs (λ n, F ∘F P n) (F ∘F W)
      (λ n, tensor_map (IM := HasMonoidal_interchange MC) id[F] (i n)).
Proof.
  intro X. refine (sum_equiv (i := λ n, fmap F (i n X)) _
    (L _ _ _ (S X))).
  intro n. symmetry. etransitivity.
  - exact (@endomorphism_tensor_map CatBicat C (P n) W F F
      id[F] (i n) X).
  - apply comp_id_l.
Defined.

(** A sum-preserving endofunctor on a category with countable
    coproducts therefore has a free monad. *)

(** 于是保持可数余积的自函子在具有可数余积的范畴上有自由 Monad。 *)

Definition IterateWords (F : K) (L : preserves_sums F)
    (HC : ∀ P : nat → C, HasColimit C (DiscreteF P))
  : @HasWordSum K MC F.
Proof.
  pose (P := @TensorPower K MC F).
  pose (H := λ X, HC (λ n, P n X)).
  pose (W := SumF P H).
  pose (i := SumInjN P H).
  pose (S := sum_fct_components P H).
  pose (SL := iterate_sum_l F L P W i S).
  pose (SR := iterate_sum_r W P W i S).
  refine {|words := W
          ; word_inj := i
          ; word_sum := pointwise_sum P W i S
          ; word_sum_l := pointwise_sum _ _ _ SL
          ; word_sum_r := pointwise_sum _ _ _ SR
          ; word_sum_lr := pointwise_sum _ _ _ (iterate_sum_r W _ _ _ SL)
          ; word_sum_rr := pointwise_sum _ _ _ (iterate_sum_r W _ _ _ SR)
          |}.
Defined.

End Pointwise.
