From Cats Require Export
  Meta.

Declare Scope stlc_ty_scope.
Delimit Scope stlc_ty_scope with sty.

(** * Simple Types

    The term calculus and cartesian closed presentations use the
    same freely generated types. This grammar requires only a
    type of labels. *)

(** * 简单类型

    项演算和笛卡尔闭呈现共用同一套自由生成的类型。
    文法只要求给定基类型标签。 *)

Inductive Ty (B : Type)
  : Type
  :=
  | ty_base : B → Ty B
  | ty_unit : Ty B
  | ty_prod : Ty B → Ty B → Ty B
  | ty_arr : Ty B → Ty B → Ty B.

Arguments ty_base {_} _.
Arguments ty_unit {_}.
Arguments ty_prod {_} _ _.
Arguments ty_arr {_} _ _.

Bind Scope stlc_ty_scope with Ty.

Notation "'⊤'"
  := ty_unit
  : stlc_ty_scope.

Infix "×"
  := ty_prod
  (at level 41, right associativity)
  : stlc_ty_scope.

Infix "⇒"
  := ty_arr
  (at level 50, no associativity)
  : stlc_ty_scope.
