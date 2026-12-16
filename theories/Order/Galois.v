From Cats Require Export
  Order.Category
  Order.Complete.
From Cats Require Import
  Cat.Functor.Core
  Cat.Adjunction
  Cat.Logic.Adjunction.
From Cats.Set.Closure Require Import Core.

Local Open Scope order_scope.

(** * Galois Connections

    A correspondence gives maps between comparison witnesses. It also
    implies monotonicity of both operations, so no such hypotheses are
    needed to construct the adjunction. *)

(** * 伽罗瓦连接

    对应给出比较见证间的映射，并蕴含两边运算的单调性。因此构造伴随时
    无须额外假设单调性。 *)

Definition is_galois {P Q : Preorder} (f : P → Q) (g : Q → P)
  := ∀ x y, f x ≤ y ↔ x ≤ g y.

(** ** Unit, Counit and the Induced Closure

    Work with the two given maps of preorders and their correspondence. *)

(** ** 单位、余单位与诱导的闭包

    固定两个预序间的两张映射和它们的对应。 *)

Section Correspondence.
Context {P Q : Preorder} {f : P → Q} {g : Q → P} (H : is_galois f g).

Definition galois_unit (x : P) : x ≤ g (f x)
  := fst (H x (f x)) (reflexivity (f x)).

Definition galois_counit (y : Q) : f (g y) ≤ y
  := snd (H (g y) y) (reflexivity (g y)).

Definition galois_monotone_l : is_monotone P Q f
  := λ x y h, snd (H x (f y)) (transitivity h (galois_unit y)).

Definition galois_monotone_r : is_monotone Q P g
  := λ x y h, fst (H (g x) y) (transitivity (galois_counit x) h).

Definition GaloisAdj
  : MonotoneF galois_monotone_l ⊣ MonotoneF galois_monotone_r
  := PreorderFAdj f g galois_monotone_l galois_monotone_r H.

(** The right adjoint applied to the counit flattens two closures. *)

(** 对余单位作用右伴随，得到两次闭包的压平映射。 *)

Definition GaloisClos : Clos (@leq P _)
  := MakeClos (λ x, g (f x))
       {|closure_monotone x y h :=
           galois_monotone_r _ _ (galois_monotone_l x y h)
       ; closure_inflate := galois_unit
       ; closure_flatten x := galois_monotone_r _ _ (galois_counit (f x))
       |}.

End Correspondence.

(** Transpose the actual comparison arrows of an adjunction. *)

(** 转置伴随中的实际比较箭头。 *)

Definition adj_galois {P Q : Preorder}
    {F : Fct (OrderCat P) (OrderCat Q)}
    {G : Fct (OrderCat Q) (OrderCat P)}
    (A : F ⊣ G)
  : @is_galois P Q F G
  := preorder_adj_correspondence A.

(** A right adjoint preserves all existing meets of the given size.
    There is no requirement that either preorder be complete. *)

(** 右伴随保持给定大小的所有已有下确界，无须假设任一预序完备。 *)

Definition galois_preserves_ameet {P Q : Preorder}
    {f : P → Q} {g : Q → P} (H : is_galois f g)
    {I : Type} {d : I → Q} {m : Q} (M : is_ameet d m)
  : is_ameet (λ i, g (d i)) (g m).
Proof.
  split.
  - intro i. exact (galois_monotone_r H m (d i) (fst M i)).
  - intros z h. apply (fst (H z m)), (snd M).
    intro i. exact (snd (H z (d i)) (h i)).
Defined.

(** Reverse both orders and exchange the two maps to obtain the dual law. *)

(** 反转两边的序并交换两张映射，得到对偶定律。 *)

Definition dual_galois {P Q : Preorder}
    {f : P → Q} {g : Q → P} (H : is_galois f g)
  : @is_galois (DualPreorder Q) (DualPreorder P) g f
  := λ y x, (snd (H x y), fst (H x y)).

Definition galois_preserves_ajoin {P Q : Preorder}
    {f : P → Q} {g : Q → P} (H : is_galois f g)
    {I : Type} {d : I → P} {j : P} (J : is_ajoin d j)
  : is_ajoin (λ i, f (d i)) (f j)
  := galois_preserves_ameet (dual_galois H) J.
