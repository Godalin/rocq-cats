From Cats Require Export
  Order.Category.
From Cats Require Import
  Cat.FreeObject.Adjunction.

#[local]
Open Scope order_scope.

(** * The Poset Reflection of a Preorder

    Replace equality by mutual comparison. The representatives
    and the comparison witnesses themselves do not change. *)

(** * 预序的偏序反射

    取双向比较为相等。代表和比较见证本身均保持不变。 *)

Definition ReflectedPoset (P : Preorder)
  : Poset
  := PosetOfRelation (@leq P _).

(** ** Factorization into a Poset

    A map into a poset identifies mutually comparable elements
    by antisymmetry. Its factorization keeps the same function
    and the same action on comparisons. *)

(** ** 到偏序的分解

    由反对称性，到偏序的单调映射将双向可比的元素识别为相等。
    分解后的映射沿用原函数和它在比较见证上的作用。 *)

Section Reflection.
Context (P : Preorder).

Definition reflection_unit
  : MonotoneMapS P (ReflectedPoset P)
  := (monotone_resp (P := P) (Q := ReflectedPoset P)
        (f := λ x, x) (λ x y h, h); λ x y h, h).

Definition reflection_lift {Q : Poset} (f : P → Q)
    (H : is_monotone P Q f)
  : MonotoneMapS (ReflectedPoset P) Q
  := (monotone_resp (P := ReflectedPoset P) (Q := Q) (f := f) H; H).

Definition reflection_universal
  : is_universal_arrow PosetForgetF
      (X := P) (A := ReflectedPoset P) reflection_unit.
Proof.
  intros Q f. exists (reflection_lift f.1 f.2).
  refine {|this := _; that := _|}.
  - intro x. reflexivity.
  - intros g E x. exact (E x).
Defined.

End Reflection.

(** The free-object construction supplies the reflector and
    its adjunction to the inclusion of posets into preorders. *)

(** 自由对象构造给出反射函子以及它与偏序嵌入预序的伴随。 *)

#[global]
Instance PosetForgetF_HasFreeObj
  : HasFreeObj PosetForgetF
  := FreeObjOfUniversal PosetForgetF ReflectedPoset
    reflection_unit reflection_universal.

Definition PosetReflectionF
  : Fct PreorderCat PosetCat
  := FreeFct PosetForgetF.

Definition PosetReflectionAdj
  : PosetReflectionF ⊣ PosetForgetF
  := FreeAdj PosetForgetF.
