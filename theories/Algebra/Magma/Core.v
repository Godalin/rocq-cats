From Cats.Set Require Export
  Morphism.

(** * Magmas on Sets

    A magma adds one respectful binary operation to a setoid,
    keeping its Type-valued equality. Stronger structures add
    associativity, units and inverses. *)

(** * 广集上的原群

    原群只提供保相等的二元运算，结合律、单位元及逆属于更强结构。
    相等始终是广集指定的 Type 值关系。 *)

(** Open [algebra_scope] locally to write multiplication as [⋅]. *)

(** 在局部打开 [algebra_scope] 即可用 [⋅] 表示乘法。 *)

Declare Scope algebra_scope.
Delimit Scope algebra_scope with alg.

Reserved Infix "⋅"
  (at level 40, left associativity).

(** A chosen respectful multiplication on the supplied setoid. *)

(** 给定广集上的选定保相等乘法。 *)

Minks.Mixin HasMagma (S : SetC)
  :=
  { bop : S → S → S
  ; bop_proper
    :: Proper ([≈S] ==> [≈S] ==> [≈S]) bop
  }.

(** A magma bundles one setoid with its multiplication. *)

(** 完整原群拥有其广集及一份乘法扩充。 *)

Minks.Struct Magma@{u p l}
  over  baseSet : SetC@{u p}
  with  hasMagma : HasMagma@{l u p}.

Infix "⋅"
  := (@bop _ (Magma_hasMagma _))
  : algebra_scope.

#[local]
Open Scope algebra_scope.

(** Left multiplication is respectful without an
    associativity or unit assumption. *)

(** 左乘保持相等，无须结合律或单位元前提。 *)

#[program]
Definition bop_l_resp {M : Magma} (x : M)
  : M →r M
  := MakeFunS_resp {|resp_func y := x ⋅ y|}.
Next Obligation.
  intros y z H. rewrite H. reflexivity.
Qed.

(** Right multiplication needs the same assumptions. *)

(** 右乘在同样的较弱前提下保持相等。 *)

#[program]
Definition bop_r_resp {M : Magma} (y : M)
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
  := (bop_l_resp x)
  (at level 0)
  : algebra_scope.
Notation "'(−⋅' y ')'"
  := (bop_r_resp y)
  (at level 0)
  : algebra_scope.

(** Equal left factors give pointwise equal maps. *)

(** 相等的左因子给出逐点相等的左乘映射。 *)

#[global]
Instance bop_l_proper {M : Magma}
  : Proper ([≈S] ==> carrier_equiv (M →S M))
      (λ x : M, (x ⋅−)).
Proof.
  intros x y H z. cbn. rewrite H. reflexivity.
Qed.

(** Equal right factors give pointwise equal maps. *)

(** 相等的右因子给出逐点相等的右乘映射。 *)

#[global]
Instance bop_r_proper {M : Magma}
  : Proper ([≈S] ==> carrier_equiv (M →S M))
      (λ y : M, (−⋅ y)).
Proof.
  intros x y H z. cbn. rewrite H. reflexivity.
Qed.
