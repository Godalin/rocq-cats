From Cats Require Export
  Cat.Computational.Arrow.Applicative
  Cat.Computational.Arrow.Interchange
  Cat.Monad.Commutative.

Local Open Scope computation_scope.
Local Open Scope monad_scope.
Local Open Scope monoidal_scope.

(** * Interchange in the Kleisli Category

    Fix a strong monad on a cartesian category. Its Kleisli tensor actions
    commute exactly when [monad_pair] and [monad_pair_rev] agree. *)

(** * Kleisli 范畴中的交换律

    固定笛卡尔范畴上的强 Monad。其 Kleisli 张量作用满足交换律当且仅当
    [monad_pair] 与 [monad_pair_rev] 一致。 *)

Section KleisliInterchange.
Context {C : Cat} `{HC : !HasCart C}
  (M : @StrongMonad C CartCat_HasMonoidal).

Local Opaque context_bind monad_return.

(** Acting on the second factor first computes the reverse pairing. *)

(** 先作用于第二个因子得到反向配对。 *)

Lemma kleisli_arrow_split_rev {X X' Y Y' : C}
    (f : Hom X (M X')) (g : Hom Y (M Y'))
  : first[KleisliArrow M; f; Y'] ∘K[M] second[KleisliArrow M; g; X]
    ≈ monad_pair_rev M ∘ (f × g).
Proof.
  rewrite kleisli_arrow_first, kleisli_arrow_second.
  change (kleisli_extend M
      bind[M; f ∘ π1; return[M; ⟨π2, π2 ∘ π1⟩]]
    ∘ bind[M; g ∘ π2; return[M; ⟨π1 ∘ π1, π2⟩]]
    ≈ monad_pair_rev M ∘ (f × g)).
  rewrite <- context_bind_discard, monad_pair_rev_pre.
  monad_context_simpl M. reflexivity.
Qed.

Local Transparent context_bind monad_return.

(** Precompose the sequencing equation with arbitrary Kleisli arrows. *)

(** 用任意 Kleisli 态射预合成顺序组合方程。 *)

Program Definition KleisliArrow_IsMagmoidal `{H : !IsCommMonad M}
  : @IsMagmoidal _ (ArrowHasBinoidal (KleisliArrow M))
  := {|tensor_interchange := _|}.
Next Obligation.
  change (first[KleisliArrow M; f; Y'] ∘K[M] second[KleisliArrow M; g; X]
    ≈ f ***[KleisliArrow M] g).
  rewrite kleisli_arrow_split_rev, monad_pair_comm.
  symmetry. apply kleisli_arrow_split.
Qed.

(** Conversely, take the two identity maps on computation objects as
    Kleisli arrows to recover the two sequencing maps themselves. *)

(** 反过来，取计算对象的两个恒等映射作为 Kleisli 态射，
    恢复两种顺序组合映射。 *)

Program Definition KleisliArrow_IsCommMonad
    `{H : !@IsMagmoidal _ (ArrowHasBinoidal (KleisliArrow M))}
  : IsCommMonad M
  := {|monad_pair_comm := _|}.
Next Obligation.
  pose proof (@tensor_interchange _ _ H (M X) X (M Y) Y
    id[M X] id[M Y]) as E.
  change (first[KleisliArrow M; id[M X]; Y]
    ∘K[M] second[KleisliArrow M; id[M Y]; M X]
    ≈ id[M X] ***[KleisliArrow M] id[M Y]) in E.
  rewrite kleisli_arrow_split_rev, cross_id, comp_id_r in E.
  etransitivity; [exact E |]. apply kleisli_arrow_applicative_pair.
Qed.

(** Keep the pure associator, unitors and symmetry of the premonoidal
    category and supply only interchange. *)

(** 保留预幺半范畴的纯结合子、单位子与对称子，只补充交换律。 *)

Definition KleisliSymMonoidalCat `{H : !IsCommMonad M}
  : SymMonoidalCat
  := ArrowSymMonoidal (KleisliArrow M) (H := KleisliArrow_IsMagmoidal).

End KleisliInterchange.
