From Cats Require Export
  Cat.Comonad.Adjunction
  Cat.Exponential.Core.
From Cats Require Import
  Cat.Adjunction
  Cat.Product.Core.

Local Open Scope comonad_scope.

(** * The Store Comonad

    Fix a position object [R] in a category with products and exponentials.
    A store at [X] consists of a lookup map from [R] to [X] and a current
    position. The product-exponential adjunction supplies all the laws. *)

(** * 存储余 Monad

    在具有积和指数的范畴中固定位置对象 [R]。[X] 上的存储由从 [R] 到 [X]
    的查询映射和当前位置组成。积与指数的伴随给出全部定律。 *)

Section Store.
Context {C : Cat}
  `{HP : !HasProduct C}
  `{HE : !HasExponential HP}
  (R : C).

Definition StoreComonad : Comonad C := AdjComonad (ProdExpAdj R).

(** Extraction evaluates the lookup map at the current position. *)

(** 提取在当前位置求值。 *)

Lemma store_counit (X : C)
  : ε[StoreComonad] X ≈ eval[R,X].
Proof.
  transitivity (uncurry (id[X ^ R])).
  - reflexivity.
  - unfold uncurry. rewrite cross_id. apply comp_id_r.
Qed.

(** Duplication keeps the position and offers a store at every position. *)

(** 复制保留当前位置，并提供每个位置上的存储。 *)

Lemma store_comul (X : C)
  : δ[StoreComonad] X ≈ (ƛ id[(X ^ R) × R]) × id[R].
Proof. reflexivity. Qed.

End Store.
