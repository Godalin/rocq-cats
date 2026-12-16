From Cats Require Export
  Algebra.Linear.Morphism
  Cat.Preadditive.
From Cats.Set Require Import
  Constant
  Subset.

Local Open Scope algebra_scope.

(** * Pointwise Addition

    Two maps into an additive group can be added and negated
    pointwise. Use these operations on any subset closed under
    them and containing the zero map. *)

(** * 逐点加法

    到加法群的映射可以逐点相加和取负。
    对这些运算封闭且包含零映射的任意子集都继承加法群结构。 *)

Section Pointwise.
Context {A : SetC} {B : AddGroup}.

Program Definition sum_resp (f g : A →r B) : A →r B
  := MakeFunS_resp {|resp_func x := f x + g x|}.
Next Obligation. intros x y H. rewrite H. reflexivity. Qed.

Program Definition neg_resp (f : A →r B) : A →r B
  := MakeFunS_resp {|resp_func x := - (f x)|}.
Next Obligation. intros x y H. rewrite H. reflexivity. Qed.

Context (P : (A →r B) → Type)
  (Psum : ∀ f g, P f → P g → P (sum_resp f g))
  (Pzero : P (const[A] (0 : B)))
  (Pneg : ∀ f, P f → P (neg_resp f)).

Program Definition PointwiseAddition
  : HasAddGroup (SubsetS (A →S B) P)
  := MakeHasAddGroup _
    {|mul f g := (sum_resp f.1 g.1; Psum f.1 g.1 f.2 g.2)
    ; mul_proper := _
    |}
    {|mul_assoc := _|}
    {|mul_unit := (const[A] (0 : B); Pzero)
    ; isUnit :=
        {|mul_unit_l := _
        ; mul_unit_r := _
        |}
    |}
    {|mul_comm := _|}
    {|inv f := (neg_resp f.1; Pneg f.1 f.2)
    ; isInverse :=
        {|mul_inv_l := _
        ; mul_inv_r := _
        |}
    |}.
Next Obligation.
  intros f f' E g g' H x. apply mul_proper; [apply E|apply H].
Qed.
Next Obligation. intro t. apply add_assoc. Qed.
Next Obligation. intro t. apply add_zero_l. Qed.
Next Obligation. intro t. apply add_zero_r. Qed.
Next Obligation. intro t. apply add_comm. Qed.
Next Obligation. intro t. apply add_neg_l. Qed.
Next Obligation. intro t. apply add_neg_r. Qed.

End Pointwise.

(** ** Closure of Additive Maps

    Commutativity exchanges the middle terms in a sum of sums.
    Inversion on the abelian group preserves their order. *)

(** ** 加法映射的封闭性

    交换律允许交换四项和的中间两项。阿贝尔群的逆运算保持相加的次序。 *)

Section Sums.
Context {A B : AddGroup}.

Lemma sum_additive {f g : A →r B}
    (H : is_additive f) (K : is_additive g)
  : is_additive (sum_resp f g).
Proof.
  intros x y. cbn. rewrite (H x y), (K x y).
  exact (@mul_interchange (AddGroupToAbGroup B) _
    (f x) (f y) (g x) (g y)).
Qed.

Lemma neg_additive {f : A →r B} (H : is_additive f)
  : is_additive (neg_resp f).
Proof.
  intros x y. cbn. rewrite (H x y).
  exact (@inv_mul_comm (AddGroupToAbGroup B) _ (f x) (f y)).
Qed.

Lemma zero_additive : @is_additive A B (const[A] (0 : B)).
Proof. intros x y. symmetry. apply add_zero_l. Qed.

End Sums.

(** The two composition laws are pointwise evaluation and
    preservation of sums by the outer map. *)

(** 复合的两条分配律分别来自逐点求值和外层映射保持和。 *)

Program Definition AddMapsAddition (A B : AddGroup)
  : HasAddGroup (AddMapS A B)
  := @PointwiseAddition A B
       (is_monoid_map (AddGroupToAbGroup A) (AddGroupToAbGroup B))
       _ _ _.
Next Obligation.
  rename X into Hf, X0 into Hg.
  exact (AddMapOfSums (sum_additive (snd Hf) (snd Hg))).2.
Qed.
Next Obligation. exact (AddMapOfSums (@zero_additive A B)).2. Qed.
Next Obligation.
  rename X into Hf. exact (AddMapOfSums (neg_additive (snd Hf))).2.
Qed.

Global Program Instance AddGroups_HasHomAddition : HasHomAddition AddGroups
  := {|hom_add_group := AddMapsAddition|}.

Global Program Instance AddGroups_IsBilinear : IsBilinear AddGroups
  := {|comp_add_l := _
     ; comp_add_r := _
     |}.
Next Obligation. intro x. apply (snd h.2). Qed.
Next Obligation. intro x. reflexivity. Qed.

(** ** Preadditivity of Modules

    Each scalar distributes over vector sums. This ensures that
    pointwise sums and negatives remain linear over any ring. *)

(** ** 模范畴的预加性

    每个标量的作用对向量加法满足分配律。
    因此在任意环上，逐点和与相反映射仍然线性。 *)

Section LinearAddition.
Context {R : Ring}.

Program Definition LinearMapsAddition (V W : LeftModule R)
  : HasAddGroup (LinearMapS V W)
  := @PointwiseAddition V W (@is_linear R V W) _ _ _.
Next Obligation.
  rename X into Hf, X0 into Hg. split.
  - exact (sum_additive (fst Hf) (fst Hg)).
  - intros a x. cbn. rewrite (snd Hf a x), (snd Hg a x).
    symmetry. apply scale_sum.
Qed.
Next Obligation.
  split; [apply zero_additive|].
  intros a x. symmetry. apply scale_zero_r.
Qed.
Next Obligation.
  rename X into Hf. split; [exact (neg_additive (fst Hf))|].
  intros a x. cbn. rewrite (snd Hf a x). symmetry. apply scale_neg_r.
Qed.

Global Program Instance Modules_HasHomAddition
  : HasHomAddition (Modules R)
  := {|hom_add_group := LinearMapsAddition|}.

Global Program Instance Modules_IsBilinear : IsBilinear (Modules R)
  := {|comp_add_l := _
     ; comp_add_r := _
     |}.
Next Obligation. intro x. apply (fst h.2). Qed.
Next Obligation. intro x. reflexivity. Qed.

Global Instance ModuleForgetF_IsAdditiveF
  : IsAdditiveF (ModuleForgetF R).
Proof. constructor. intros V W f g x. reflexivity. Qed.

End LinearAddition.
