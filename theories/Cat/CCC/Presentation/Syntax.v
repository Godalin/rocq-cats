From Cats Require Export
  SimpleType.Core.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope stlc_ty_scope.

(** * Cartesian Closed Presentations

    Expressions are arrows between type codes. Composition
    and evaluation are explicit. Each source is one input.
    An iterated product encodes a list of inputs. A primitive with
    input [ty_unit] is a constant. Operations need no prior
    interpretation. *)

(** * 笛卡尔闭呈现

    每个类型编码描述一个输入。有限多个输入由迭代积表示。
    输入为 [ty_unit] 的原始运算就是常量。声明运算无需预设解释。 *)

Minks.Mixin HasPrimitives (B : Type)
  := { primitive : Ty B → Ty B → Type }.

Minks.Struct Signature
  over  labels : Type
  with  hasPrimitives : HasPrimitives.

Arguments primitive {_ _} _ _.

(** ** Terms with Explicit Substitution

    Use one free variable of product type. Abstraction
    discharges the last factor. Substitution binds the
    intermediate variable and retains the composite tree. *)

(** ** 带显式代换的项

    使用一个积类型的自由变量。抽象消去最后一个因子。
    代换绑定中间变量，保留复合的语法树。 *)

Inductive Expr {S : Signature} : Ty S → Ty S → Type :=
  | e_prim {X Y} : primitive X Y → Expr X Y
  | e_var {X} : Expr X X
  | e_sub {X Y Z} : Expr Y Z → Expr X Y → Expr X Z
  | e_unit {X} : Expr X ⊤
  | e_pair {X Y Z} : Expr X Y → Expr X Z → Expr X (Y × Z)
  | e_fst {X Y} : Expr (X × Y) X
  | e_snd {X Y} : Expr (X × Y) Y
  | e_lam {X Y Z} : Expr (X × Y) Z → Expr X (Y ⇒ Z)
  | e_eval {X Y} : Expr ((X ⇒ Y) × X) Y.

Arguments e_prim {_ _ _} _.
Arguments e_var {_ _}.
Arguments e_sub {_ _ _ _} _ _.
Arguments e_unit {_ _}.
Arguments e_pair {_ _ _ _} _ _.
Arguments e_fst {_ _ _}.
Arguments e_snd {_ _ _}.
Arguments e_lam {_ _ _ _} _.
Arguments e_eval {_ _ _}.

Definition e_apply {S : Signature} {X Y Z : Ty S}
    (f : Expr X (Y ⇒ Z)) (a : Expr X Y)
  : Expr X Z
  := e_sub e_eval (e_pair f a).

Definition e_body {S : Signature} {X Y Z : Ty S}
    (f : Expr X (Y ⇒ Z))
  : Expr (X × Y) Z
  := e_apply (e_sub f e_fst) (e_sub e_var e_snd).

Minks.Mixin HasEquations (S : Signature)
  := { equation : ∀ {X Y : Ty S}, Expr X Y → Expr X Y → Type }.

Minks.Struct LambdaTheory
  over  signature : Signature
  with  hasEquations : HasEquations.

(** ** Equational Consequence

    Generate the least congruence containing the displayed
    axioms, the substitution laws and the three beta/eta
    rules. Uniqueness is the extensional form of eta. *)

(** ** 等式后承

    生成包含给定公理、代换律以及三组 βη 规则的最小同余。
    唯一性给出 η 规则的外延形式。 *)

Section Equality.
Context (T : LambdaTheory).

Inductive ExprEq : ∀ {X Y : Ty T}, Expr X Y → Expr X Y → Type :=
  | ee_given {X Y} {f g : Expr X Y} :
      @equation T (LambdaTheory_hasEquations T) X Y f g →
      ExprEq f g
  | ee_refl {X Y} {f : Expr X Y} : ExprEq f f
  | ee_sym {X Y} {f g : Expr X Y} : ExprEq f g → ExprEq g f
  | ee_trans {X Y} {f g h : Expr X Y} :
      ExprEq f g → ExprEq g h → ExprEq f h
  | ee_sub {X Y Z} {f g : Expr Y Z} {u v : Expr X Y} :
      ExprEq f g → ExprEq u v → ExprEq (e_sub f u) (e_sub g v)
  | ee_id_l {X Y} (f : Expr X Y) : ExprEq (e_sub e_var f) f
  | ee_id_r {X Y} (f : Expr X Y) : ExprEq (e_sub f e_var) f
  | ee_assoc {W X Y Z} (f : Expr Y Z) (g : Expr X Y)
      (h : Expr W X) :
      ExprEq (e_sub (e_sub f g) h) (e_sub f (e_sub g h))
  | ee_terminal {X} (f : Expr X ⊤) : ExprEq f e_unit
  | ee_fst {X Y Z} (f : Expr X Y) (g : Expr X Z) :
      ExprEq (e_sub e_fst (e_pair f g)) f
  | ee_snd {X Y Z} (f : Expr X Y) (g : Expr X Z) :
      ExprEq (e_sub e_snd (e_pair f g)) g
  | ee_pair {X Y Z} {f : Expr X Y} {g : Expr X Z}
      {h : Expr X (Y × Z)} :
      ExprEq (e_sub e_fst h) f → ExprEq (e_sub e_snd h) g →
      ExprEq h (e_pair f g)
  | ee_beta {X Y Z} (f : Expr (X × Y) Z) :
      ExprEq (e_body (e_lam f)) f
  | ee_lam {X Y Z} {h : Expr X (Y ⇒ Z)} {f : Expr (X × Y) Z} :
      ExprEq (e_body h) f → ExprEq h (e_lam f).

End Equality.

(** ** The Syntactic CCC

    Computation uses each constructor directly. The equality
    rules supply the universal properties, so respectfulness
    of pairing and currying follows from the general theory. *)

(** ** 语法笛卡尔闭范畴

    计算直接使用各个构造子。等式规则给出泛性质，
    因而配对和柯里化的保相等性可由一般理论推出。 *)

Section Syntax.
Context (T : LambdaTheory).

#[program]
Definition ExprS (X Y : Ty T)
  : SetC
  := MakeSetC (Expr X Y) {|set_equiv := @ExprEq T X Y|}.
Next Obligation.
  split.
  - intro f. apply ee_refl.
  - intros f g. apply ee_sym.
  - intros f g h. apply ee_trans.
Qed.

#[program]
Definition ExprCat
  : Cat
  := MakeCat (Ty T)
    {|CatHomSet := ExprS
    ; cat_id _ := e_var
    ; cat_comp _ _ _ := e_sub
    |}.
Next Obligation. intros f g h u v k. exact (ee_sub T h k). Qed.
Next Obligation. apply ee_id_r. Qed.
Next Obligation. apply ee_id_l. Qed.
Next Obligation. apply ee_assoc. Qed.

#[program]
Definition ExprCat_HasTerminal
  : HasTerminal ExprCat
  := {|Term := ty_unit|}.
Next Obligation.
  intro X. exists e_unit.
  split; [exact I | intros f _; apply ee_terminal].
Defined.

#[program]
Definition ExprCat_HasProduct
  : HasProduct ExprCat
  := {|Prod := ty_prod; π1 _ _ := e_fst; π2 _ _ := e_snd|}.
Next Obligation.
  intros Z f g. exists (e_pair f g). split.
  - split; [apply ee_fst | apply ee_snd].
  - intros h [p q]. exact (ee_pair T p q).
Defined.

#[program]
Definition ExprCat_HasExponential
  : HasExponential ExprCat_HasProduct
  := {|exp Y X := ty_arr X Y; eval _ _ := e_eval|}.
Next Obligation.
  intros Z f. exists (e_lam f). split.
  - exact (ee_beta T f).
  - intros h p. exact (ee_lam T p).
Defined.

Definition ExprCCC
  : CCC
  := MakeCCC ExprCat ExprCat_HasTerminal
    ExprCat_HasProduct ExprCat_HasExponential.

End Syntax.
