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
  : @is_galois Q^od P^od g f
  := λ y x, (snd (H x y), fst (H x y)).

Definition galois_preserves_ajoin {P Q : Preorder}
    {f : P → Q} {g : Q → P} (H : is_galois f g)
    {I : Type} {d : I → P} {j : P} (J : is_ajoin d j)
  : is_ajoin (λ i, f (d i)) (f j)
  := galois_preserves_ameet (dual_galois H) J.

(** ** Fixed Points of a Galois Connection

    Restricting both maps to their closed elements gives an
    order isomorphism. The right side carries the closure for
    the dual correspondence, with the original order restored. *)

(** ** 伽罗瓦连接的不动点

    两个映射限制到各自的闭元上给出序同构。右侧的闭包来自
    对偶连接，而闭元之间仍按原来的序比较。 *)

Definition ClosedPoset {P : Poset} (c : Clos (@leq P _))
  : Poset
  := SubsetPoset P (is_closed c).

(** Restrict the left and right adjoints to their images. *)

(** 将左右伴随分别限制到对应的像上。 *)

Section FixedPoints.
Context {P Q : Poset} {f : P → Q} {g : Q → P}
    (H : @is_galois P Q f g).
Let L := ClosedPoset (P := P) (GaloisClos H).
Let R := SubsetPoset Q (is_closed (GaloisClos (dual_galois H))).

Lemma galois_closed_l (x : P)
  : is_closed (GaloisClos (dual_galois H)) (f x).
Proof. exact (galois_monotone_l H _ _ (galois_unit H x)). Qed.

Lemma galois_closed_r (y : Q)
  : is_closed (GaloisClos H) (g y).
Proof. exact (galois_monotone_r H _ _ (galois_counit H y)). Qed.

Let l (x : L)
  : R
  := (f x.1; galois_closed_l x.1).

Let r (y : R)
  : L
  := (g y.1; galois_closed_r y.1).

Definition galois_fixed_iso
  : L ≅[PosetCat] R.
Proof.
  assert (a : is_monotone L R l).
  { exact (λ x y, galois_monotone_l H x.1 y.1). }
  assert (b : is_monotone R L r).
  { exact (λ x y, galois_monotone_r H x.1 y.1). }
  exists (monotone_resp a; a), (monotone_resp b; b).
  split.
  - intro x. exact (leq_antisym (S := P) _ _
      x.2 (galois_unit H x.1)).
  - intro y. exact (leq_antisym (S := Q) _ _
      (galois_counit H y.1) y.2).
Defined.

End FixedPoints.
