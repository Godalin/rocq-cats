From Cats Require Export
  Cat.CCC.Presentation.Interpretation.
From Cats Require Import
  Cat.CCC.FixedPoint.

(** * A Recursive Lambda Theory

    One primitive per type, with the unfolding equation at
    the generic endomap. Substitution specializes this law. *)

(** * 带递归的 λ 理论

    每个类型有一个原始算子，在一般自映射上给出展开等式。
    代换将该等式特化到具体自映射。 *)

Section Recursion.
Context (B : Type).

Inductive FixOp : Ty B → Ty B → Type :=
  | fix_op (A : Ty B) : FixOp (ty_arr A A) A.

Definition FixSignature
  := MakeSignature B {|primitive := FixOp|}.

Definition fix_expr (A : Ty B)
  : @Expr FixSignature (ty_arr A A) A
  := @e_prim FixSignature _ _ (fix_op A).

Inductive FixEquation : ∀ {X Y : Ty B},
    @Expr FixSignature X Y → @Expr FixSignature X Y → Type :=
  | fix_unfold (A : Ty B) :
      FixEquation (fix_expr A) (e_apply e_var (fix_expr A)).

Definition FixTheory
  := MakeLambdaTheory FixSignature
    {|equation X Y := @FixEquation X Y|}.

Definition fix_omega (A : Ty B)
  : @Expr FixSignature ty_unit A
  := e_sub (fix_expr A) (e_lam e_snd).

Definition FixTheory_reach_eq
  := @fix_reach_eq (ExprCCC FixTheory) fix_expr.

End Recursion.
