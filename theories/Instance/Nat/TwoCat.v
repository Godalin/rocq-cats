From Stdlib Require Import
  Arith.PeanoNat
  Lia.
From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Bicategory.Strict.

Local Open Scope nat_scope.

(** * A Bicategory from Addition

    There is one 0-cell and one 1-cell. The 2-cells are natural numbers; both
    compositions add them. Commutativity supplies interchange. Positive
    2-cells are not invertible, so this example is not locally a groupoid. The
    singleton 1-cell setoid gives a strict presentation. *)

(** * 由加法构造双范畴

    仅有一个零胞与一个一胞，二胞是自然数，水平与垂直复合都用加法，交换律保证交
    换律图成立。正二胞不可逆，故此例并非局部群胚；单元素一胞广集给出严格表示。 *)

Program Definition NatHomCat
  : Cat
  := MakeCat unit
    {|CatHomSet _ _ :=
      {|carrier := nat
      ; carrier_equiv := eq
      ; carrier_setoid := eq_equivalence
      |}
    ; cat_id _ := 0
    ; cat_comp _ _ _ m n := m + n
    |}.
Next Obligation. lia. Defined.
Next Obligation. reflexivity. Defined.
Next Obligation. lia. Defined.

(** Add the two natural-number two-cells to compose horizontally. *)

(** 将两个自然数二胞相加，给出水平复合。 *)

Program Definition nat_horizontalF
  : Fct (NatHomCat ×C NatHomCat) NatHomCat
  := MakeFct
    {|fobj _ := tt
    ; fmap _ _ p := fst p + snd p
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros [a b] [a' b'] [Ha Hb]. cbn in *. now subst.
Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. destruct f, g. cbn. lia. Qed.

(** One zero-cell and one one-cell, with natural numbers as additive
    two-cells. *)

(** 一个零胞和一个一胞，二胞为按加法复合的自然数。 *)

Program Definition NatBicat
  : Bicat
  := MakeBicat unit
    {|HomCat _ _ := NatHomCat|}
    {|comp1F _ _ _ := nat_horizontalF|}
    {|associator _ _ _ _ _ _ _ := 0|}
    {|id1 _ := tt
    ; unitor_l _ _ _ := 0
    ; unitor_r _ _ _ := 0
    |}
    {|bicat_triangle := _|}.
Next Obligation. exists 0. split; reflexivity. Defined.
Next Obligation. cbn. lia. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. exists 0. split; reflexivity. Defined.
Next Obligation. exists 0. split; reflexivity. Defined.
Next Obligation. cbn. lia. Qed.
Next Obligation. cbn. lia. Qed.
Next Obligation. reflexivity. Qed.

(** The singleton one-cell carrier has a unique comparison, the zero
    two-cell. Other endomorphisms of the one-cell need not be invertible. *)

(** 单元素一胞载体的唯一指定比较为零二胞。一胞的其他自态射无需可逆。 *)

Program Definition NatStrictTwoCat
  : StrictTwoCat
  := StrictTwoCatOfBicat NatBicat
    {|hom_hasObEq _ _ :=
      {|ObEq _ _ := unit
      ; ob_eq_hom _ _ _ := 0
      ; isObEq := {|ObEq_Equivalence := _|}
      |}
    |}
    {|comp1_id_l _ _ _ := tt
    ; comp1_id_r _ _ _ := tt
    ; comp1_assoc _ _ _ _ _ _ _ := tt
    |}.
Next Obligation. split; red; intros; exact tt. Defined.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. intros g g' p f f' q. exact tt. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. reflexivity. Qed.

(** A positive natural-number two-cell has no additive inverse. *)

(** 正自然数二胞没有加法逆。 *)

Theorem nat_2cell_not_iso (n : nat)
  : 0 < n → ¬ @is_iso NatHomCat tt tt n.
Proof.
  intros H [m [Hm _]]. cbn in Hm. lia.
Qed.
