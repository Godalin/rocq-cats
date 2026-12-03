From Cats Require Export Instance.Bool.CocyclePairStableInverse.
From Cats Require Import Instance.Bool.CocycleModel Cat.Iteration Cat.Core Cat.Functor.Core Cat.Natural.

(** * Intertwining the Original Boolean-Pair Dynamics

    Reuse the general iteration theorem by conversion. The original
    iterate, projector and inverse definitions remain unchanged. *)

(** * 原 Boolean 对动力学的交织

    通过可转换性复用一般迭代定理，原迭代、投影及逆的定义保持不变。 *)

(** ** A Given Actual Intertwiner

    The two self-maps may differ and the intertwining map need not be
    invertible. All boundaries use the original specified NatEq. *)

(** ** 给定实际交织映射

    两个自映射可以不同，交织映射无需可逆；全部边界使用原指定 NatEq。 *)

Section Intertwining.
Context (a b h : BoolPairCocycleModel ⇒ BoolPairCocycleModel)
  (E : (h ∘Nv a) ≈N (b ∘Nv h)).

(** The original iterates are exactly the general endomorphism iterates. *)

(** 原迭代恰为一般自态射迭代。 *)

Lemma bool_pair_iterate_intertwine n
  : (h ∘Nv BoolPairIterateN a n) ≈N (BoolPairIterateN b n ∘Nv h).
Proof.
  exact (@end_iterate_intertwine (FctCat (Δ^op) SetCat@{Set Set _ _}) _ _ a b h E n).
Qed.

(** Specialize at the original sixth iterate without choosing an image object. *)

(** 特化到原第六次迭代，不选择像对象。 *)

Lemma bool_pair_stable_projector_intertwine
  : (h ∘Nv BoolPairStableProjectorN a) ≈N (BoolPairStableProjectorN b ∘Nv h).
Proof. exact (bool_pair_iterate_intertwine 6). Qed.

(** The same map intertwines the original fifth-iterate stable-part inverses. *)

(** 同一映射交织原第五次迭代稳定部分逆。 *)

Lemma bool_pair_stable_inverse_intertwine
  : (h ∘Nv BoolPairStableInverseN a) ≈N (BoolPairStableInverseN b ∘Nv h).
Proof. exact (bool_pair_iterate_intertwine 5). Qed.

End Intertwining.
