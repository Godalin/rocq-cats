From Cats Require Export
  Algebra.Group.Abelian
  Algebra.Monoid.Morphism.
From Cats Require Import
  Algebra.Group.Equation.
From Cats.Set Require Import
  Constant
  Subset.

#[local]
Open Scope algebra_scope.

(** * Homomorphisms of Setoid Groups

    A homomorphism of the underlying monoids sends a left inverse to
    a left inverse. Uniqueness in the target identifies it with the
    chosen inverse, using only the specified equality. *)

(** * 广集群的同态

    底层幺半群的同态把左逆送到左逆。目标群中逆的唯一性保证它与选定
    的逆按指定相等关系相等。 *)

Lemma group_map_inv {G H : Group}
    (f : MonoidMapS G H) (x : G)
  : f.1 (x⁻¹) ≈S (f.1 x)⁻¹.
Proof.
  apply inv_unique.
  rewrite <- (snd f.2), mul_inv_l. exact (fst f.2).
Qed.

(** The image of the unit is idempotent. Cancellation in the target
    group forces it to be the unit, even if the
    source is only a monoid. *)

(** 单位元的像是幂等元。由目标群的消去律，它必为单位元，
    源端只需是幺半群。 *)

Lemma magma_map_unit {G : Group} {M : Monoid}
    {f : M →r G}
    (H : is_magma_map M G f)
  : f 1 ≈S 1.
Proof.
  apply (mul_cancel_l (f 1)).
  rewrite <- (H 1 1), mul_unit_l, mul_unit_r. reflexivity.
Qed.

(** ** Additive Maps

    A respectful map preserving sums preserves zero by cancellation.
    It then takes negatives to negatives by uniqueness. *)

(** ** 加法映射

    保持和的保相等映射由消去律保持零元，再由唯一性保持相反数。 *)

#[local]
Open Scope additive_scope.

Section AdditiveMaps.
Context {A B : AbGroup}.

Definition is_additive (f : A →r B)
  := is_magma_map A B f.

Context {f : A →r B} (H : is_additive f).

Lemma additive_zero
  : f 0 ≈S 0.
Proof. exact (magma_map_unit H). Qed.

Lemma additive_neg (x : A)
  : f (- x) ≈S - (f x).
Proof.
  apply (@inv_unique B). rewrite <- (H (- x) x), mul_inv_l.
  apply additive_zero.
Qed.

End AdditiveMaps.

Definition AddMapS (A B : AbGroup)
  := MonoidMapS A B.

Definition AddMapOfSums {A B : AbGroup}
    {f : A →r B}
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

#[program]
Definition sum_resp (f g : A →r B)
  : A →r B
  := MakeFunS_resp {|resp_func x := f x + g x|}.
Next Obligation. intros x y H. rewrite H. reflexivity. Qed.

#[program]
Definition neg_resp (f : A →r B)
  : A →r B
  := MakeFunS_resp {|resp_func x := - (f x)|}.
Next Obligation. intros x y H. rewrite H. reflexivity. Qed.

Context (P : (A →r B) → Type)
  (Psum : ∀ f g, P f → P g → P (sum_resp f g))
  (Pzero : P (const[A] (0 : B)))
  (Pneg : ∀ f, P f → P (neg_resp f)).

(** The three closure witnesses select the subgroup of maps. *)

(** 三项封闭性见证给出映射的子群结构。 *)

#[program]
Definition SubsetS_HasAbGroup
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
    ; isInv :=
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

Lemma neg_additive {f : A →r B}
    (H : is_additive f)
  : is_additive (neg_resp f).
Proof.
  intros x y. cbn. rewrite (H x y).
  exact (@inv_mul_comm B _ (f x) (f y)).
Qed.

Lemma zero_additive
  : @is_additive A B (const[A] (0 : B)).
Proof. intros x y. symmetry. apply mul_unit_l. Qed.

End Sums.

(** Additive maps form an abelian group under pointwise addition. *)

(** 加性映射按逐点加法构成阿贝尔群。 *)

#[global, program]
Instance AddMapS_HasAbGroup
    (A B : AbGroup)
  : HasAbGroup (AddMapS A B)
  := @SubsetS_HasAbGroup A B (is_monoid_map A B) _ _ _.
Next Obligation.
  rename X into Hf, X0 into Hg.
  exact (AddMapOfSums (sum_additive (snd Hf) (snd Hg))).2.
Qed.
Next Obligation. exact (AddMapOfSums (@zero_additive A B)).2. Qed.
Next Obligation.
  rename X into Hf. exact (AddMapOfSums (neg_additive (snd Hf))).2.
Qed.
