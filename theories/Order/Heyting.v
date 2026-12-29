From Cats Require Export
  Order.Bounds
  Order.Galois.
From Cats Require Import
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.CCC.Core.

Local Open Scope order_scope.

(** * Heyting Implication

    Meeting with a fixed element has a right adjoint. The correspondence
    acts on the witnesses of the chosen order. *)

(** * 海廷蕴含

    与固定元素取下确界具有右伴随。对应作用于选定序的见证。 *)

Definition is_implication {S : SetC} `{!HasOrder S} `{!HasMeet S}
    (x y e : S)
  := ∀ z, z ⊓ x ≤ y ↔ z ≤ e.

Minks.Mixin HasImplication (S : SetC)
  extends HasMeet S
  :=
  { imply : S → S → S
  ; imply_universal (x y : S) : is_implication x y (imply x y)
  }.
Arguments imply {_ _ _ _} _ _.

Infix "⇒ₕ" := imply
  (at level 46, right associativity)
  : order_scope.

Minks.Struct HeytingAlgebra
  extends BoundedLattice
  with  hasImplication : HasImplication.

(** ** Residuation

    Evaluation and transposition only require meets and implication.
    The two-variable order law gives respectfulness on posets. *)

(** ** 剩余律

    求值与转置只需要下确界和蕴含。二元序律给出偏序上的保相等性。 *)

Section Implication.
Context {S : SetC} `{!HasOrder S} `{!HasMeet S} `{!HasImplication S}.

Definition leq_imply {x y z : S} : z ⊓ x ≤ y → z ≤ x ⇒ₕ y
  := fst (imply_universal x y z).

Definition imply_leq {x y z : S} : z ≤ x ⇒ₕ y → z ⊓ x ≤ y
  := snd (imply_universal x y z).

Context `{!IsPreorder S}.

Definition imply_eval (x y : S) : (x ⇒ₕ y) ⊓ x ≤ y
  := imply_leq (reflexivity (x ⇒ₕ y)).

Definition imply_mono {x x' y y' : S} (h : x' ≤ x) (k : y ≤ y')
  : x ⇒ₕ y ≤ x' ⇒ₕ y'.
Proof.
  apply leq_imply. transitivity y; [| exact k].
  transitivity ((x ⇒ₕ y) ⊓ x); [| apply imply_eval].
  apply meet_monotone; [reflexivity | exact h].
Defined.

Context `{!IsPoset S}.

Global Instance imply_proper
  : Proper ([≈S] ==> [≈S] ==> [≈S]) (@imply S _ _ _).
Proof.
  intros x x' e y y' f. apply leq_antisym; apply imply_mono;
    apply leq_of_equiv; [symmetry; exact e | exact f | exact e |
      symmetry; exact f].
Qed.

End Implication.

Definition imply_galois {P : Preorder} `{!HasMeet P}
    `{!HasImplication P} (x : P)
  : is_galois (λ z : P, z ⊓ x) (imply x)
  := λ z y, imply_universal x y z.

(** ** Distributivity from Implication

    Moving the meet across the comparison makes the join law applicable.
    Thus a Heyting algebra needs no extra distributivity witness. *)

(** ** 从蕴含得到分配律

    将下确界移至比较的另一侧即可应用上确界的泛性质。
    因此海廷代数无需额外给出分配律见证。 *)

(** Case analysis under a shared assumption. Keep the map
    transparent so a proof can compute its chosen branch. *)

(** 在共同假设下分类讨论。保持映射透明，证明才能算出所选分支。 *)

Definition meet_join_cases {P : Preorder} `{!HasMeet P}
    `{!HasJoin P} `{!HasImplication P} {x y z u : P}
    (f : x ⊓ y ≤ u) (g : x ⊓ z ≤ u)
  : x ⊓ (y ⊔ z) ≤ u.
Proof.
  assert (swap : ∀ a b : P, a ⊓ b ≤ b ⊓ a).
  { exact (λ a b, leq_meet (meet_leq_r a b) (meet_leq_l a b)). }
  transitivity ((y ⊔ z) ⊓ x).
  - apply swap.
  - apply imply_leq, join_leq; apply leq_imply.
    + exact (transitivity (swap y x) f).
    + exact (transitivity (swap z x) g).
Defined.

(** In a poset, case analysis gives one bound and monotonicity
    gives the other. Antisymmetry yields distributivity. *)

(** 在偏序中，分类讨论和单调性各给出一个方向的界，
    由反对称性得到分配律。 *)

Section Distributivity.
Context {P : Poset} `{!HasMeet P} `{!HasJoin P} `{!HasImplication P}.

Lemma imply_distributes (x y z : P)
  : x ⊓ (y ⊔ z) ≈S (x ⊓ y) ⊔ (x ⊓ z).
Proof.
  apply leq_antisym.
  - apply meet_join_cases; [apply leq_join_l | apply leq_join_r].
  - apply join_leq; apply meet_monotone;
      [reflexivity | apply leq_join_l | reflexivity | apply leq_join_r].
Qed.

Definition Implication_IsDistributiveLattice : IsDistributiveLattice P
  := {|meet_join_distr := imply_distributes|}.

End Distributivity.

Definition HeytingAlgebraToBoundedDistributiveLattice (H : HeytingAlgebra)
  : BoundedDistributiveLattice
  := BoundedDistributiveLatticeOfBoundedLattice H
       (Implication_IsDistributiveLattice (P := H)).

(** ** Exponentials in a Preorder

    Fix the product supplied by the chosen meet. Transposition computes
    to the forward implication law. Thinness gives uniqueness. *)

(** ** 预序中的指数对象

    固定由选定下确界给出的积。转置计算为蕴含泛性质的正向映射，
    唯一性由薄性给出。 *)

Section Exponentials.
Context (P : Preorder) `{!HasMeet P}.

Definition implication_iff_exp {x y e : P} (ev : e ⊓ x ≤ y)
  : is_implication x y e
    ↔ @is_exp (OrderCatAt P) (OrderCat_HasProduct P) x y e ev.
Proof.
  split.
  - intros H z f. exists (fst (H z) f).
    split; [exact tt | intros k E; exact tt].
  - intros H z. split.
    + intro f. exact (H z f).1.
    + intro h. transitivity (e ⊓ x); [| exact ev].
      apply meet_monotone; [exact h | reflexivity].
Defined.

Definition OrderCat_HasExponential `{!HasImplication P}
  : HasExponential (OrderCat_HasProduct P)
  := @Build_HasExponential (OrderCatAt P) (OrderCat_HasProduct P)
       (λ y x, x ⇒ₕ y) imply_eval
       (λ x y, fst (implication_iff_exp (imply_eval x y))
         (imply_universal x y)).

Definition HasImplicationOfExp
    `{HE : !HasExponential (OrderCat_HasProduct P)}
  : HasImplication P
  :=
  {|imply (x y : P) := @exp (OrderCat P) _ HE y x
  ; imply_universal x y :=
      snd (implication_iff_exp (@eval (OrderCat P) _ HE x y))
        (@exp_universal (OrderCat P) _ HE x y)
  |}.

End Exponentials.

(** The cartesian closed category of a Heyting algebra uses its own
    top, meet and implication. *)

(** 海廷代数的笛卡尔闭范畴直接使用其顶元、下确界与蕴含。 *)

Definition HeytingCCC (H : HeytingAlgebra) : CCC
  := MakeCCC (OrderCat H) (OrderCat_HasTerminal H)
       (OrderCat_HasProduct H) (OrderCat_HasExponential H).

(** ** Boolean Algebras

    Double negation is relative to the chosen bottom. *)

(** ** 布尔代数

    双重否定相对于选定的底元定义。 *)

Minks.Mixin IsBooleanAlgebra (S : SetC)
  extends HasImplication S, HasBottom S
  :=
  { double_negation (x : S) : ((x ⇒ₕ ⊥) ⇒ₕ ⊥) ≈S x }.

Minks.Struct BooleanAlgebra
  extends HeytingAlgebra
  with  isBooleanAlgebra : IsBooleanAlgebra.

(** Negating excluded middle gives bottom in any Heyting algebra.
    Double negation elimination then gives excluded middle itself. *)

(** 在任意海廷代数中，排中律的否定都是底元。
    再用双重否定消去即可得到排中律本身。 *)

Lemma neg_excluded_middle {H : HeytingAlgebra} (x : H)
  : (x ⊔ (x ⇒ₕ ⊥) ⇒ₕ ⊥) ≈S ⊥.
Proof.
  apply leq_antisym; [| apply bottom_leq].
  set (p := x ⊔ (x ⇒ₕ ⊥)).
  transitivity ((p ⇒ₕ ⊥) ⊓ p); [| apply imply_eval].
  apply leq_meet; [reflexivity |].
  transitivity (x ⇒ₕ ⊥); [| apply leq_join_r].
  apply imply_mono; [apply leq_join_l | reflexivity].
Qed.

Lemma boolean_excluded_middle {B : BooleanAlgebra} (x : B)
  : x ⊔ (x ⇒ₕ ⊥) ≈S ⊤.
Proof.
  apply leq_antisym; [apply leq_top |].
  rewrite <- (double_negation (x ⊔ (x ⇒ₕ ⊥))).
  apply leq_imply. rewrite (neg_excluded_middle x). apply meet_leq_r.
Qed.
