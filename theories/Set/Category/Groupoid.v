From Cats Require Export
  Cat.Groupoid.Core.
From Cats Require Import
  Cat.Functor.Core
  Cat.ObjectEquality
  Cat.Groupoid.Preorder
  Cat.Preorder.
From Cats.Set Require Import
  Core.

(** * The Equality Groupoid of a Setoid

    Objects are elements and arrows are specified equality witnesses. All
    parallel witnesses are equal in the hom-setoid. The resulting groupoid
    is thin even when equality witnesses form a nontrivial Type. *)

(** * 广集的相等群胚

    对象是元素，箭头是指定相等的见证，全部平行见证在 Hom 广集中相等。因此，
    即使相等见证构成非平凡的 Type，所得群胚仍是薄群胚。 *)

Definition EqGpd (X : SetC)
  : Gpd
  := @PreorderGpd X (carrier_equiv X)
      (equivalence_preorder (carrier_equiv X)) Equivalence_Symmetric.

(** Read the inverses already stored by the equality groupoid. This explicit
    property view uses exactly the same category and symmetry witnesses. *)

(** 读取相等群胚已保存的逆；此显式性质视图使用恰好相同的范畴与对称见证。 *)

Definition EqGpd_IsGpd (X : SetC)
  : (EqGpd X) ⦂ Gpd
  := @Gpd_isGpd (EqGpd X).

(** Parallel equality witnesses agree in the hom-setoid, regardless of their
    native equality. This is the thinness used by coherent families. *)

(** 平行相等见证在 Hom 广集中相等，无论其原生相等如何；相干族使用的正是此
    薄性。 *)

Lemma eq_gpd_thin {X : SetC} {x y : X} (p q : x ≈S y)
  : @HomEq (EqGpd X) x y p q.
Proof. exact tt. Defined.

(** A respectful map induces a functor of equality groupoids. *)

(** 保相等映射诱导相等群胚之间的函子。 *)

Definition EqGpdF {X Y : SetC} (f : X →r Y)
  : Fct (EqGpd X) (EqGpd Y)
  := PreorderF
      (HR := equivalence_preorder (carrier_equiv X))
      (HS := equivalence_preorder (carrier_equiv Y))
      f (λ x y p, @func_proper X Y f x y p).

(** ** Object Equality and Equality Groupoids

    Each setoid acts on its equality groupoid by the witnesses themselves.
    Conversely the chosen comparisons of any category with object equality
    give a functor from the equality groupoid of its objects. *)

(** ** 对象相等与相等群胚

    每个广集通过见证本身作用于其相等群胚。反过来，带对象相等的范畴的
    比较箭头给出从其对象相等群胚出发的函子。 *)

Definition EqGpd_HasObEq (X : SetC)
  : HasObEq (EqGpd X).
Proof.
  refine {|ObEq (x y : EqGpd X) := x ≈S y
          ; ob_eq_hom x y p := p
          ; isObEq := _
          |}.
  constructor.
  - exact (carrier_setoid X).
  - intros. exact tt.
  - intros. exact tt.
Defined.

Program Definition ObEqF (C : Cat) `{E : !HasObEq C}
  : Fct (EqGpd (ObSet C)) C
  := MakeFct
    {|fobj X := X
    ; fmap X Y p := ob_eq_hom p
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros p q _. apply ob_eq_hom_unique. Qed.
Next Obligation. apply ob_eq_hom_id. Qed.
Next Obligation. apply ob_eq_hom_comp. Qed.
