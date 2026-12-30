From Cats Require Export
  CHL.Theory.Interpretation.
From Cats Require Import
  CHL.Simple.Core
  STLC.Semantics
  DomainTheory.Function
  DomainTheory.FixedPoint
  Logic.IPC.Semantics
  Order.Reachability
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

#[local]
Open Scope hom_scope.
#[local]
Open Scope ipc_scope.
#[local]
Open Scope order_scope.
#[local]
Open Scope stlc_tm_scope.
#[local]
Open Scope stlc_var_scope.

(** * General Recursion and Provability

    Add the type of a fixed point operator at every formula.
    The collapse uses only its type, before any unfolding law. *)

(** * 一般递归与可证性

    为每个公式加入不动点算子的类型。
    可证性的退化只用到这个类型，无须展开律。 *)

Definition fix_formula {V} (A : Formula V)
  := (A ⇒ᵢ A) ⇒ᵢ A.

Inductive FixAxiom {V} : Formula V → Type :=
  | fix_rule (A : Formula V) : FixAxiom (fix_formula A).

Definition fix_deriv {V} (A : Formula V)
  : nil ⊢ₚ[FixAxiom] A
  := imp_e (extra (fix_rule A)) (imp_i newest).

Definition fix_false {V}
  : nil ⊢ₚ[@FixAxiom V] ⊥ᵢ
  := fix_deriv ⊥ᵢ.

(** ** Three Readings of the Same Obstruction

    The value of the schema at A is exactly the value of A.
    At falsity this forces the bounds to coincide. *)

(** ** 同一障碍的三种解释

    公理模式在 A 处的真值恰为 A 的真值。
    取假命题即迫使上下界相等。 *)

Lemma fix_value {H : HeytingAlgebra} (a : H)
  : ((a ⇒ₕ a) ⇒ₕ a) ≈S a.
Proof.
  apply leq_antisym.
  - refine (leq_trans _ _ _ _ (imply_eval (a ⇒ₕ a) a)).
    apply leq_meet; [reflexivity|].
    apply leq_imply. apply meet_leq_r.
  - apply leq_imply. apply meet_leq_l.
Qed.

Lemma fix_bounds {V} {H : HeytingAlgebra} (v : V → H)
    (h : ∀ A, ⊤ ≤ interpret v (fix_formula A))
  : (⊤ : H) ≈S ⊥.
Proof.
  apply leq_antisym; [|apply bottom_leq].
  exact (leq_trans _ _ _ (h ⊥ᵢ) (leq_of_equiv _ _ (fix_value ⊥))).
Qed.

Definition fix_no_point {V} {X : TopSpace} `{!HasBasis X}
    (v : V → OpenSet X) (x : X)
  : ¬ forces v x (fix_formula ⊥ᵢ)
  := λ h, forces_false v x
       (forces_apply v x _ _ h (forces_sound v (imp_i newest) x)).

Definition fix_no_world {V} {P : Preorder}
    (v : V → UpperSet P) (x : P)
  : ¬ kripke v (fix_formula ⊥ᵢ) x.
Proof.
  intro h. exact (h x (reflexivity x) (λ _ _ p, p)).
Defined.

Definition fix_not_ipc {V}
  : ¬ (⊢ᵢ fix_formula (@falsity V)).
Proof.
  pose (v := λ _ : V, PrincipalUpper (P := UnitDCPO) tt).
  intro p. exact (fix_no_world v tt (kripke_sound v p tt)).
Defined.

(** ** Collapse of Reachability

    Apply the operator to the name of the identity. Every
    object has a point, hence every pair admits an arrow.
    This does not identify parallel arrows. *)

(** ** 可达偏序的退化

    将算子作用于恒等态射的名字。每个对象都有全局元素，
    任意两对象之间就有态射。平行态射仍可互不相等。 *)

Section Reach.
Context {C : CCC} (r : ∀ A : C, Hom ((A ^ A)%ob) A).

Definition fix_point_at (A : C)
  : Hom (Term (C := C)) A
  := r A ∘ (ƛ π2).

Definition fix_reachable (X Y : C)
  : Hom X Y
  := fix_point_at Y ∘ !.

Definition fix_reach_eq (X Y : ReachPoset C)
  : X ≈S Y
  := (fix_reachable X Y, fix_reachable Y X).

End Reach.

(** ** A Recursive Lambda Theory

    One primitive per type, with the unfolding equation at
    the generic endomap. Substitution specializes this law. *)

(** ** 带递归的 λ 理论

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

(** ** Reading Programs as IPC Derivations

    Interpret a primitive by an admissible rule in every
    context. The translation acts on raw expressions. It
    makes no claim about equality of IPC derivation trees. *)

(** ** 把程序读作 IPC 推导

    在每个上下文中以一条可容许规则解释原始运算。
    翻译作用于原始表达式，不要求等式两端给出相同的推导树。 *)

Section Derivations.
Context {S : Signature} {L : Formula S → Type}
  (rule : ∀ X Y : Ty S, primitive X Y → ∀ Γ,
    (Γ ⊢ₚ[L] formula_of_ty X) → (Γ ⊢ₚ[L] formula_of_ty Y)).

Fixpoint expr_deriv {X Y : Ty S} (e : Expr X Y)
    {Γ} (p : Γ ⊢ₚ[L] formula_of_ty X)
  : Γ ⊢ₚ[L] formula_of_ty Y.
Proof.
  destruct e as [X Y c|X|X Y Z e1 e2|X|X Y Z e1 e2|
    X Y|X Y|X Y Z e|X Y].
  - exact (rule _ _ c _ p).
  - exact p.
  - exact (expr_deriv _ _ e1 _ (expr_deriv _ _ e2 _ p)).
  - exact truth_i.
  - exact (and_i (expr_deriv _ _ e1 _ p) (expr_deriv _ _ e2 _ p)).
  - exact (and_l p).
  - exact (and_r p).
  - exact (imp_i (expr_deriv _ _ e _ (and_i (weaken p) newest))).
  - exact (imp_e (and_l p) (and_r p)).
Defined.

End Derivations.

Definition fix_primitive {B} (X Y : Ty B) (c : FixOp B X Y)
    (Γ : list (Formula B))
  : (Γ ⊢ₚ[FixAxiom] formula_of_ty X) →
    (Γ ⊢ₚ[FixAxiom] formula_of_ty Y).
Proof.
  destruct c. exact (imp_e (extra (fix_rule _))).
Defined.

(** The projection in the identity function leaves a
    conjunction detour in the resulting proof tree. *)

(** 恒等函数中的投影在所得的原始证明树里留下了合取绕路。 *)

Lemma fix_omega_deriv {B} (A : Ty B)
  : expr_deriv (S := FixSignature B) (L := FixAxiom)
      fix_primitive (fix_omega B A) (Γ := nil) truth_i
    = imp_e (extra (fix_rule (formula_of_ty A)))
        (imp_i (and_r (and_i truth_i newest))).
Proof. reflexivity. Qed.

(** A single world with no true atoms already rules out a
    closed term at an arbitrary atom in the pure calculus. *)

(** 在纯演算中，只需一个不满足任何原子命题的世界，
    就能排除任一原子类型的闭项。 *)

Definition no_atomic_term {B} (b : B)
  : ¬ Tm ∅ (ty_base b).
Proof.
  pose (u := MakeUpperSet UnitDCPO (λ _, Empty_set)
    {|upper_closed := upper_const _ Empty_set|}).
  intro t. exact (kripke_sound (λ _ : B, u) (deriv_of_tm t) tt).
Defined.

Definition fix_not_stlc {B} (b : B)
  : ¬ Tm ∅ (ty_arr (ty_arr (ty_base b) (ty_base b)) (ty_base b))
  := λ t, no_atomic_term b (t · (ƛ (# 𝟘))).

(** ** A Scott Model

    Only the domains interpreting atoms require a chosen
    bottom. Products and function spaces inherit it. *)

(** ** Scott 模型

    只需为原子类型的解释选定最小元，积与函数空间均可继承。 *)

Section Domains.
Universes u i.
Constraint i < u.
Context {B : Type} (v : B → DCPO@{u u u i})
    (base : ∀ b, HasBottom (v b)).
Let C := DCPOCCC@{_ u _ i}.
Let V := TyI (C := C) v.

Local Definition least (A : Ty B) (x : V A)
    (h : ∀ y : V A, x ≤ y)
  : HasBottom (V A)
  := {|dualTop := @Build_HasTop (V A) DualOrder x h|}.

Fixpoint type_bottom (A : Ty B)
  : HasBottom (V A).
Proof.
  destruct A as [b| |X Y|X Y].
  - exact (base b).
  - exact (least ty_unit tt (λ _, tt)).
  - pose (x := type_bottom X). pose (y := type_bottom Y).
    refine (least (ty_prod X Y) (⊥, ⊥) _).
    intros [a b]. exact (bottom_leq a, bottom_leq b).
  - pose (y := type_bottom Y).
    refine (least (ty_arr X Y) (ScottConst ⊥) _).
    intros f a. apply bottom_leq.
Defined.

Definition fix_interp (X Y : Ty B) (c : FixOp B X Y)
  : Hom[C] (V X) (V Y).
Proof.
  destruct c as [A]. exact (@ScottFix (V A) (type_bottom A)).
Defined.

Lemma fix_interp_sound
  : satisfies_equations (T := FixTheory B) (C := C) v fix_interp.
Proof.
  intros X Y f g h. destruct h as [A].
  intro a. symmetry. exact (@kleene_fixed (V A) (type_bottom A) a).
Qed.

Definition FixInterpretF
  := ExprInterpretCCCF (T := FixTheory B) (C := C) v fix_interp
       fix_interp_sound.

Lemma fix_omega_bottom (A : Ty B)
  : expr_interp (C := C) (S := FixSignature B)
      v fix_interp (fix_omega B A) tt
    ≈S @bottom (V A) _ (type_bottom A).
Proof.
  pose (h := type_bottom A).
  apply leq_antisym; [|apply bottom_leq].
  apply kleene_leq. apply bottom_leq.
Qed.

(** Parallel arrows can still be distinguished by their action
    on a pair of elements of an atomic domain. *)

(** 在原子域中取一对元素，仍可用它们的像区分平行态射。 *)

Lemma fix_projections_distinct (b : B) (x y : v b)
    (h : ¬ (x ≈S y))
  : ¬ ExprEq (FixTheory B)
      (@e_fst (FixSignature B) (ty_base b) (ty_base b))
      (@e_snd (FixSignature B) (ty_base b) (ty_base b)).
Proof.
  intro p. apply h.
  exact (expr_interp_sound (T := FixTheory B) (C := C)
    v fix_interp fix_interp_sound p (x, y)).
Qed.

End Domains.
