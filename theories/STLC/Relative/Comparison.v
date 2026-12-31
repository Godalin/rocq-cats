From Cats Require Export
  STLC.Relative.Tuples.
From Cats Require Import
  Cat.Core
  Cat.Isomorphism
  Cat.Terminal
  Cat.Product.Core
  Cat.Exponential.Core
  Cat.Functor.Core
  Cat.CCC.Core
  Cat.CCC.Functor
  Cat.Natural
  Cat.Exponential.Functor.

#[local]
Open Scope cat_scope.
#[local]
Open Scope hom_scope.

(** * Relative Comparison on Type Codes

    The input family [R] represents raw types. A constructor
    and an observer relate each compound type to a chosen CCC
    operation. Neither composite has to be the identity. *)

(** * 类型编码上的相对比较

    输入族 [R] 表示原始类型。各复合类型由构造和观察两个方向
    联系到选定的笛卡尔闭运算，不要求两个复合为恒等。 *)

Minks.Mixin HasRawConnectives {B : Type} {C : CCC}
    (R : Ty B → C)
  :=
  { raw_unit : Hom (1%ob : C) (R ty_unit)
  ; raw_pair X Y : Hom (R X × R Y)%ob (R (ty_prod X Y))
  ; raw_split X Y : Hom (R (ty_prod X Y)) (R X × R Y)%ob
  ; raw_lam X Y : Hom (R Y ^ R X)%ob (R (ty_arr X Y))
  ; raw_app X Y : Hom (R (ty_arr X Y)) (R Y ^ R X)%ob
  }.

Arguments raw_unit {_ _ _ _}.
Arguments raw_pair {_ _ _ _} _ _.
Arguments raw_split {_ _ _ _} _ _.
Arguments raw_lam {_ _ _ _} _ _.
Arguments raw_app {_ _ _ _} _ _.

(** On function types quotation uses reflection in the domain
    and reflection uses quotation there. The two maps fix
    every atom. *)

(** 在函数类型处，引用在定义域使用反映，反映在定义域使用引用。
    两个映射均固定所有原子。 *)

Section Mixed.
Context {B : Type} {C : CCC} (R : Ty B → C)
    `{H : !HasRawConnectives R}.

Let V (A : Ty B) := TyI (C := C) (λ b, R (ty_base b)) A.

Fixpoint comparison_pair (A : Ty B)
  : Hom (V A) (R A) ∧ Hom (R A) (V A)
  := match A as A return Hom (V A) (R A) ∧ Hom (R A) (V A) with
     | ty_base _ => (id, id)
     | ty_unit => (raw_unit, !)
     | ty_prod X Y =>
         let x := comparison_pair X in
         let y := comparison_pair Y in
         (raw_pair X Y ∘ (fst x × fst y),
          (snd x × snd y) ∘ raw_split X Y)
     | ty_arr X Y =>
         let x := comparison_pair X in
         let y := comparison_pair Y in
         (raw_lam X Y ∘ (fst y ^ snd x),
          (snd y ^ fst x) ∘ raw_app X Y)
     end.

Definition relative_quote (A : Ty B)
  : Hom (V A) (R A)
  := fst (comparison_pair A).

Definition relative_reflect (A : Ty B)
  : Hom (R A) (V A)
  := snd (comparison_pair A).

(** Compatibility equations determine both maps. In particular,
    at function types the argument is always transported in
    the opposite direction. *)

(** 相容方程确定两个映射。尤其在函数类型处，
    参数总是沿相反方向搬运。 *)

Definition mixed_laws
    (q : ∀ A, Hom (V A) (R A)) (u : ∀ A, Hom (R A) (V A))
  := (∀ b, q (ty_base b) ≈ id ∧ u (ty_base b) ≈ id)
   ∧ (q ty_unit ≈ raw_unit ∧ u ty_unit ≈ !)
   ∧ (∀ X Y,
       q (ty_prod X Y) ≈ raw_pair X Y ∘ (q X × q Y)
       ∧ u (ty_prod X Y) ≈ (u X × u Y) ∘ raw_split X Y)
   ∧ (∀ X Y,
       q (ty_arr X Y) ≈ raw_lam X Y ∘ (q Y ^ u X)
       ∧ u (ty_arr X Y) ≈ (u Y ^ q X) ∘ raw_app X Y).

Lemma comparison_mixed
  : mixed_laws relative_quote relative_reflect.
Proof. repeat split; reflexivity. Qed.

Lemma comparison_unique (q : ∀ A, Hom (V A) (R A))
    (u : ∀ A, Hom (R A) (V A)) (h : mixed_laws q u) (A : Ty B)
  : q A ≈ relative_quote A ∧ u A ≈ relative_reflect A.
Proof.
  destruct h as [b [t [p a]]].
  induction A as [x| |X [qX uX] Y [qY uY]|X [qX uX] Y [qY uY]].
  - apply b.
  - exact t.
  - destruct (p X Y) as [r s].
    split; first [rewrite r | rewrite s];
      rewrite ?qX, ?qY, ?uX, ?uY; reflexivity.
  - destruct (a X Y) as [r s].
    split; first [rewrite r | rewrite s];
      rewrite ?qX, ?qY, ?uX, ?uY; reflexivity.
Qed.

End Mixed.

(** ** Relative Universal Property

    Restrict a raw interpretation [J] to variables. Two
    transformations compare it to ordinary interpretation
    after quotienting. Competitors commute with projections
    and satisfy the mixed laws on individual types. *)

(** ** 相对泛性质

    将原始解释 [J] 限制到变量。两个变换将其与取商后的普通
    解释比较。参与唯一性比较的变换须与投影交换，并逐类型
    满足混合定律。 *)

Section Relative.
Context {B : Type} {C : CCC} (R : Ty B → C)
    `{H : !HasRawConnectives R}
    {J : Fct (RenamingCat B) C} (P : HasTuples R J).

Let v (b : B) := R (ty_base b).
Let K := InterpretF (C := C) v ∘F RenamingToContextF B.

Definition RelativeQuoteN
  : K ⇒ J
  := TupleN (SemanticTuples v) P (relative_quote R).

Definition RelativeReflectN
  : J ⇒ K
  := TupleN P (SemanticTuples v) (relative_reflect R).

Definition relative_laws (α : K ⇒ J) (β : J ⇒ K)
  := mixed_laws R (at_type (SemanticTuples v) P α)
       (at_type P (SemanticTuples v) β).

Lemma relative_comparison
  : relative_laws RelativeQuoteN RelativeReflectN.
Proof.
  unfold relative_laws, mixed_laws, RelativeQuoteN, RelativeReflectN.
  repeat split; rewrite !at_type_tuple; reflexivity.
Qed.

Theorem relative_unique (α : K ⇒ J) (β : J ⇒ K)
    (h : relative_laws α β)
  : α ≈N RelativeQuoteN ∧ β ≈N RelativeReflectN.
Proof.
  pose (k := comparison_unique R _ _ h).
  split.
  - apply tuple_unique. intros Γ A x.
    etransitivity; [exact (at_type_law (SemanticTuples v) P α Γ A x) |].
    apply comp_proper; [exact (fst (k A)) |reflexivity].
  - apply tuple_unique. intros Γ A x.
    etransitivity; [exact (at_type_law P (SemanticTuples v) β Γ A x) |].
    apply comp_proper; [exact (snd (k A)) |reflexivity].
Qed.

End Relative.
