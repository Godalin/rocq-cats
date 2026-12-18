From Cats.Set Require Export
  Morphism.

(** * Magmas on Sets

    A magma adds one respectful binary operation to a setoid,
    keeping its Type-valued equality. Stronger structures add
    associativity, units and inverses. *)

(** * 广集上的原群

    原群只提供保相等的二元运算，结合律、单位元及逆属于更强结构。
    相等始终是广集指定的 Type 值关系。 *)

(** Multiplicative and additive notation are independent readings
    of a single operation. Neither scope is opened on import. *)

(** 乘法和加法记号是同一运算的两种读法，导入时均不自动打开。 *)

Declare Scope algebra_scope.
Delimit Scope algebra_scope with alg.
Declare Scope additive_scope.
Delimit Scope additive_scope with add.

Reserved Infix "⋅"
  (at level 40, left associativity).

(** A chosen respectful multiplication on the supplied setoid. *)

(** 给定广集上的选定保相等乘法。 *)

Minks.Mixin HasMagma (S : SetC)
  :=
  { mul : S → S → S
  ; mul_proper
    :: Proper ([≈S] ==> [≈S] ==> [≈S]) mul
  }.

(** A magma bundles one setoid with its multiplication. *)

(** 完整原群拥有其广集及一份乘法扩充。 *)

Minks.Struct Magma@{u p l}
  over  baseSet : SetC@{u p}
  with  hasMagma as hasMagma : HasMagma@{l u p}.

Infix "⋅"
  := (@mul _ (hasMagma _))
  : algebra_scope.

Infix "+"
  := mul
  (at level 50, left associativity)
  : additive_scope.

#[local]
Open Scope algebra_scope.

(** Left multiplication is respectful without an
    associativity or unit assumption. *)

(** 左乘保持相等，无须结合律或单位元前提。 *)

#[program]
Definition mul_l_resp {M : Magma} (x : M)
  : M →r M
  := MakeFunS_resp {|resp_func y := x ⋅ y|}.
Next Obligation.
  intros y z H. rewrite H. reflexivity.
Qed.

(** Right multiplication needs the same assumptions. *)

(** 右乘在同样的较弱前提下保持相等。 *)

#[program]
Definition mul_r_resp {M : Magma} (y : M)
  : M →r M
  := MakeFunS_resp {|resp_func x := x ⋅ y|}.
Next Obligation.
  intros x z H. rewrite H. reflexivity.
Qed.

(** Sections of multiplication denote respectful maps: [(x ⋅−)]
    sends [y] to [x ⋅ y], and [(−⋅ y)] sends [x] to [x ⋅ y]. The
    vacant position indicates the argument of the map. *)

(** 乘法的偏应用记号表示保相等映射：[(x ⋅−)] 将 [y] 送到 [x ⋅ y]，
    [(−⋅ y)] 将 [x] 送到 [x ⋅ y]；空位表示映射的输入。 *)

Notation "'(' x '⋅−)'"
  := (mul_l_resp x)
  (at level 0)
  : algebra_scope.
Notation "'(−⋅' y ')'"
  := (mul_r_resp y)
  (at level 0)
  : algebra_scope.

(** Equal left factors give pointwise equal maps. *)

(** 相等的左因子给出逐点相等的左乘映射。 *)

#[global]
Instance mul_l_proper {M : Magma}
  : Proper ([≈S] ==> carrier_equiv (M →S M))
      (λ x : M, (x ⋅−)).
Proof.
  intros x y H z. cbn. rewrite H. reflexivity.
Qed.

(** Equal right factors give pointwise equal maps. *)

(** 相等的右因子给出逐点相等的右乘映射。 *)

#[global]
Instance mul_r_proper {M : Magma}
  : Proper ([≈S] ==> carrier_equiv (M →S M))
      (λ y : M, (−⋅ y)).
Proof.
  intros x y H z. cbn. rewrite H. reflexivity.
Qed.
