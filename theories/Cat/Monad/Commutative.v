From Cats Require Export
  Cat.Applicative.Commutative
  Cat.Monad.Applicative.
From Cats Require Import
  Cat.Isomorphism.

Local Open Scope monad_scope.
Local Open Scope monoidal_scope.

(** * Commutative Strong Monads

    Compare two orders of running independent computations. Both maps
    return their results in the original order. *)

(** * 交换强 Monad

    比较两个独立计算的不同执行次序。两个映射都按原来的顺序返回结果。 *)

(** Run the right computation first and retain its result while running
    the left computation. *)

(** 先执行右侧计算，保留其结果再执行左侧计算。 *)

Definition monad_pair_rev {C : Cat} `{HC : !HasCart C}
    (M : @StrongMonad C CartCat_HasMonoidal) {X Y : C}
  : Hom (M X × M Y) (M (X × Y)%ob)
  := bind[M; π2;
      bind[M; π1 ∘ π1;
        return[M; ⟨π2, π2 ∘ π1⟩]]].

(** Commutativity identifies the two sequencing maps. *)

(** 交换性要求两种顺序组合映射相等。 *)

Minks.Mixin IsCommMonad {C : Cat} `{HC : !HasCart C}
    (M : @StrongMonad C CartCat_HasMonoidal)
  :=
  { monad_pair_comm (X Y : C)
    : monad_pair_rev M (X := X) (Y := Y) ≈ monad_pair M
  }.

Arguments monad_pair_comm {_ _ _ _} _ _.

(** ** Exchanging Inputs and Results

    For a fixed strong monad, relate reverse sequencing to the symmetry
    square of its induced Applicative. *)

(** ** 交换输入与结果

    对固定的强 Monad，
    建立反向顺序组合与诱导 Applicative 的对称方块之间的联系。 *)

Section Exchange.
Context {C : Cat} `{HC : !HasCart C}
  (M : @StrongMonad C CartCat_HasMonoidal).

Local Opaque context_bind monad_return.

(** Substitute a shared input without unfolding either computation. *)

(** 代入共同输入，保持两个计算都不展开。 *)

Lemma monad_pair_rev_pre {W X Y : C} (p : Hom W (M X × M Y))
  : monad_pair_rev M ∘ p
    ≈ bind[M; π2 ∘ p;
      bind[M; π1 ∘ p ∘ π1;
        return[M; ⟨π2, π2 ∘ π1⟩]]].
Proof. unfold monad_pair_rev. monad_context_simpl M. reflexivity. Qed.

(** Swapping inputs and reversing the execution order changes only the
    order of the results. This holds even for noncommutative effects. *)

(** 交换输入并反转执行次序只改变结果的排列。此式对不交换的效应也成立。 *)

Lemma monad_pair_swap (X Y : C)
  : fmap M σₚ[X; Y] ∘ monad_pair M
    ≈ monad_pair_rev M ∘ σₚ[M X; M Y].
Proof.
  change (fmap M (⟨π2, π1⟩ : Hom (X × Y) (Y × X)) ∘ monad_pair M
    ≈ monad_pair_rev M ∘ ⟨π2, π1⟩).
  rewrite monad_pair_rev_pre. unfold monad_pair.
  monad_context_simpl M. reflexivity.
Qed.

Local Transparent context_bind monad_return.

(** The induced Applicative respects exchange precisely when the two
    computation orders agree. *)

(** 诱导 Applicative 保持交换当且仅当两种计算次序一致。 *)

Program Definition MonadA_IsCommApplicative `{H : !IsCommMonad M}
  : IsCommApplicative (MonadA M)
  := {|applicative_pair_comm := _|}.
Next Obligation.
  change (fmap M σₚ[X; Y] ∘ monad_pair M
    ≈ monad_pair M ∘ σₚ[M X; M Y]).
  rewrite monad_pair_swap, monad_pair_comm.
  reflexivity.
Qed.

(** Cancel the input swap to recover commutativity of the monad. *)

(** 消去输入交换，恢复 Monad 的交换性。 *)

Program Definition MonadA_IsCommMonad `{H : !IsCommApplicative (MonadA M)}
  : IsCommMonad M
  := {|monad_pair_comm := _|}.
Next Obligation.
  refine (iso_cancel_r (TensorSymIso (M Y) (M X))
    (f := monad_pair_rev M) (g := monad_pair M) _).
  pose proof (applicative_pair_comm (A := MonadA M) Y X) as E.
  change (fmap M σₚ[Y; X] ∘ monad_pair M
    ≈ monad_pair M ∘ σₚ[M Y; M X]) in E.
  rewrite monad_pair_swap in E. exact E.
Qed.

End Exchange.
