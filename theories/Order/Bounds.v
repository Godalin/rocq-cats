From Cats Require Export
  Order.Lattice
  Order.Category.
From Cats Require Import
  Cat.Terminal
  Cat.Product.Core
  Cat.Coproduct.Core.

Local Open Scope order_scope.

(** * Finite Bounds in a Preorder Category

    Work in an arbitrary preorder. Parallel comparisons always agree as
    arrows. Each universal mediator still computes to a comparison. *)

(** * 预序范畴中的有限界

    在任意预序中，平行比较作为箭头总是相等。每个泛中介仍可计算为
    一个比较见证。 *)

(** The two given lower-bound witnesses are the legs of the cone. *)

(** 给定的两个下界见证就是锥的两条边。 *)

Definition meet_iff_product (P : Preorder) {x y m : P} (p : m ≤ x) (q : m ≤ y)
  : is_meet x y m ↔ @is_product (OrderCat P) x y m p q.
Proof.
  split.
  - intros H z f g. exists (snd H z f g).
    split; [exact (tt,tt) | intros k E; exact tt].
  - intro H. exact ((p,q), λ z f g, (H z f g).1).
Defined.

(** Reversing the order reverses exactly the comparison arrows. *)

(** 反转序恰好反转比较箭头。 *)

Definition join_iff_coproduct (P : Preorder) {x y j : P}
    (i : x ≤ j) (k : y ≤ j)
  : is_join x y j ↔ @is_coproduct (OrderCat P) x y j i k
  := @meet_iff_product (DualPreorder P) x y j i k.

Definition top_iff_terminal (P : Preorder) (t : P)
  : is_top t ↔ @is_terminal (OrderCat P) t.
Proof.
  split.
  - intros H x. exists (H x). split; [exact I | intros f _; exact tt].
  - intros H x. exact (H x).1.
Defined.

Definition bottom_iff_initial (P : Preorder) (b : P)
  : is_bottom b ↔ @is_initial (OrderCat P) b
  := top_iff_terminal (DualPreorder P) b.


(** ** Transferring Choices

    Each construction uses the selected witnesses in its input. Keep both
    directions explicit so that instance search cannot cycle. *)

(** ** 传递选定结构

    每个构造使用输入中选定的见证。两个方向都显式使用，避免实例搜索循环。 *)

Section Choices.
Context (P : Preorder).

Definition OrderCat_HasProduct `{!HasMeet P}
  : HasProduct (OrderCat P)
  :=
  {|Prod (x y : OrderCat P) := x ⊓ y
  ; π1 x y := meet_leq_l x y
  ; π2 x y := meet_leq_r x y
  ; product_universal x y :=
      fst (meet_iff_product P (meet_leq_l x y) (meet_leq_r x y))
        (meet_universal x y)
  |}.

Definition HasMeetOfProduct `{!HasProduct (OrderCat P)}
  : HasMeet P
  :=
  {|meet (x y : P) := @Prod (OrderCat P) _ x y
  ; meet_universal x y :=
      snd (meet_iff_product P π1[x,y] π2[x,y]) product_universal
  |}.

Definition OrderCat_HasTerminal `{!HasTop P}
  : HasTerminal (OrderCat P)
  :=
  {|Term := (top : OrderCat P)
  ; terminal_universal := fst (top_iff_terminal P top) leq_top
  |}.

Definition HasTopOfTerminal `{!HasTerminal (OrderCat P)}
  : HasTop P
  :=
  {|top := (@Term (OrderCat P) _ : P)
  ; leq_top := @term (OrderCat P) _
  |}.

End Choices.

(** The dual choices reuse exactly the opposite products and terminal. *)

(** 对偶选择直接复用反范畴中的积和终对象。 *)

Definition OrderCat_HasCoproduct (P : Preorder) `{!HasJoin P}
  : HasCoproduct (OrderCat P)
  :=
  {|hasOpProduct :=
      {|Prod (x y : (OrderCat P)^op) := x ⊔ y
      ; π1 x y := leq_join_l x y
      ; π2 x y := leq_join_r x y
      ; product_universal x y :=
          fst (join_iff_coproduct P (leq_join_l x y) (leq_join_r x y))
            (join_universal x y)
      |}
  |}.

Definition HasJoinOfCoproduct (P : Preorder)
    `{!HasCoproduct (OrderCat P)}
  : HasJoin P
  := JoinOfUniversal (@Coprod (OrderCat P) _)
       (λ x y, snd (join_iff_coproduct P (x := x) (y := y) ι1 ι2)
         coproduct_universal).

Definition OrderCat_HasInitial (P : Preorder) `{!HasBottom P}
  : HasInitial (OrderCat P)
  :=
  {|hasOpTerminal :=
      {|Term := (bottom : (OrderCat P)^op)
      ; terminal_universal := fst (bottom_iff_initial P bottom) bottom_leq
      |}
  |}.

Definition HasBottomOfInitial (P : Preorder)
    `{!HasInitial (OrderCat P)}
  : HasBottom P
  := BottomOfLeast (@Init (OrderCat P) _) (@init (OrderCat P) _).
