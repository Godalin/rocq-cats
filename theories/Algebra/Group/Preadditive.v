From Cats Require Export
  Algebra.Group.Morphism
  Cat.Preadditive.
From Cats Require Import
  Cat.Induced.
From Cats.Set Require Import
  Constant
  Subset.

Local Open Scope additive_scope.

(** * The Category of Abelian Groups

    Abelian groups form a full subcategory of groups. A map
    preserving sums automatically preserves zero. *)

(** * 阿贝尔群范畴

    阿贝尔群构成群范畴的满子范畴。保持和的映射自动保持零元。 *)

Definition AbGroupCat : Cat
  := @InducedCat GroupCat AbGroup AbGroupToGroup.

Definition AddMapS (A B : AbGroup)
  := MonoidMapS A B.

Definition AddMapOfSums {A B : AbGroup} {f : A →r B}
    (H : is_additive f)
  : AddMapS A B
  := (f; (additive_zero H, H)).

(** ** Pointwise Addition

    Two maps into an additive group can be added and negated
    pointwise. Use these operations on any subset closed under
    them and containing the zero map. *)

(** ** 逐点加法

    到加法群的映射可以逐点相加和取负。
    对这些运算封闭且包含零映射的任意子集都继承加法群结构。 *)

Section Pointwise.
Context {A : SetC} {B : AbGroup}.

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
  : HasAbGroup (SubsetS (A →S B) P)
  := MakeHasAbGroup _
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
    {|inv f := (neg_resp f.1; Pneg f.1 f.2)
    ; isInverse :=
        {|mul_inv_l := _
        ; mul_inv_r := _
        |}
    |}
    {|mul_comm := _|}.
Next Obligation.
  intros f f' E g g' H x. apply mul_proper; [apply E|apply H].
Qed.
Next Obligation. intro t. apply mul_assoc. Qed.
Next Obligation. intro t. apply mul_unit_l. Qed.
Next Obligation. intro t. apply mul_unit_r. Qed.
Next Obligation. intro t. apply mul_inv_l. Qed.
Next Obligation. intro t. apply mul_inv_r. Qed.
Next Obligation. intro t. apply mul_comm. Qed.

End Pointwise.

(** ** Closure of Additive Maps

    Commutativity exchanges the middle terms in a sum of sums.
    Inversion on the abelian group preserves their order. *)

(** ** 加法映射的封闭性

    交换律允许交换四项和的中间两项。阿贝尔群的逆运算保持相加的次序。 *)

Section Sums.
Context {A B : AbGroup}.

Lemma sum_additive {f g : A →r B}
    (H : is_additive f) (K : is_additive g)
  : is_additive (sum_resp f g).
Proof.
  intros x y. cbn. rewrite (H x y), (K x y).
  exact (@mul_interchange B _ (f x) (f y) (g x) (g y)).
Qed.

Lemma neg_additive {f : A →r B} (H : is_additive f)
  : is_additive (neg_resp f).
Proof.
  intros x y. cbn. rewrite (H x y).
  exact (@inv_mul_comm B _ (f x) (f y)).
Qed.

Lemma zero_additive : @is_additive A B (const[A] (0 : B)).
Proof. intros x y. symmetry. apply mul_unit_l. Qed.

End Sums.

(** The two composition laws are pointwise evaluation and
    preservation of sums by the outer map. *)

(** 复合的两条分配律分别来自逐点求值和外层映射保持和。 *)

Program Definition AddMapsAddition (A B : AbGroup)
  : HasAbGroup (AddMapS A B)
  := @PointwiseAddition A B (is_monoid_map A B) _ _ _.
Next Obligation.
  rename X into Hf, X0 into Hg.
  exact (AddMapOfSums (sum_additive (snd Hf) (snd Hg))).2.
Qed.
Next Obligation. exact (AddMapOfSums (@zero_additive A B)).2. Qed.
Next Obligation.
  rename X into Hf. exact (AddMapOfSums (neg_additive (snd Hf))).2.
Qed.

Global Program Instance AbGroupCat_HasHomAddition
  : HasHomAddition AbGroupCat
  := {|hom_add_group := AddMapsAddition|}.

Global Program Instance AbGroupCat_IsBilinear : IsBilinear AbGroupCat
  := {|comp_add_l := _
     ; comp_add_r := _
     |}.
Next Obligation. intro x. apply (snd h.2). Qed.
Next Obligation. intro x. reflexivity. Qed.
