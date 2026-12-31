From Cats Require Export
  Order.Reachability.Structure
  Order.Heyting.
From Cats.Cat Require Import
  Core
  Terminal
  Product.Core
  Coproduct.Core
  Exponential.Core
  CCC.Core
  CCC.Functor
  Functor.Core
  Isomorphism
  Natural.

#[local]
Open Scope order_scope.
#[local]
Open Scope ob_scope.
#[local]
Open Scope hom_scope.

(** Currying and evaluation give the two directions of
    residuation. No equality of comparison witnesses is used. *)

(** 柯里化与求值给出剩余律的两个方向，不使用比较见证的相等。 *)

Definition ReachPoset_HasImplication (C : Cat)
    `{P : !HasProduct C} `{!HasExponential P}
  : @HasImplication (ReachPoset C) _ (ReachPoset_HasMeet C).
Proof.
  refine (@Build_HasImplication (ReachPoset C) _
    (ReachPoset_HasMeet C) (λ x y : C, y ^ x) _).
  intros x y z. split.
  - exact (λ f, ƛ f).
  - exact (λ f, @Cat.Exponential.Core.uncurry C P _ x y z f).
Defined.

Minks.Struct ImpMeetSemilattice
  extends MeetSemilattice
  with  hasTop, hasImplication.

Definition ReachImpMeet (C : CCC)
  : ImpMeetSemilattice
  := ImpMeetSemilatticeOfMeetSemilattice
    (MeetSemilatticeOfPoset (ReachPoset C)
      (ReachPoset_HasMeet C))
    (ReachPoset_HasTop C) (ReachPoset_HasImplication C).

(** When finite coproducts are available, the same
    implication extends the resulting bounded lattice. *)

(** 若另有有限余积，同一蕴含运算将所得有界格扩张为海廷代数。 *)

Definition ReachHeyting (C : CCC)
    `{!HasInitial C} `{!HasCoproduct C}
  : HeytingAlgebra
  := HeytingAlgebraOfBoundedLattice
    (BoundedLatticeOfLattice
      (LatticeOfPoset (ReachPoset C)
        (ReachPoset_HasMeet C) (ReachPoset_HasJoin C))
      (ReachPoset_HasTop C) (ReachPoset_HasBottom C))
    (ReachPoset_HasImplication C).

(** The hom equality of the thin model can be placed at
    the same bound as that of a given syntactic CCC. *)

(** 薄模型的态射相等可以放在给定语法笛卡尔闭范畴的相等宇宙。 *)

Definition ImpMeetCCC (P : ImpMeetSemilattice)
  : CCC
  := MakeCCC (OrderCatAt P) (OrderCat_HasTerminal P)
    (OrderCat_HasProduct P) (OrderCat_HasExponential P).

(** ** Factoring through Reachability

    For a thin target, inverse comparisons suffice to
    preserve all three choices. Thinness discharges the
    equations and uniqueness in the universal properties. *)

(** ** 经可达偏序分解

    对薄目标，给出反向比较就能证明保持三种选定结构。
    薄性保证泛性质中的等式和唯一性。 *)

Section ThinComparisons.
Context {C D : CCC} `{!IsThin D} (F : Fct C D).

Definition ThinCCCF
    (t : Hom[D] 1 (F 1))
    (p : ∀ X Y : C, Hom (F X × F Y) (F (X × Y)%ob))
    (e : ∀ X Y : C, Hom (F Y ^ F X) (F (Y ^ X)))
  : CCCFct C D.
Proof.
  unshelve refine (MakeCCCFct F
    {|fct_terminal := _|} {|fct_product := _|}
    {|fct_exp := _|}).
  - intros X Y Z f g. exists (p X Y ∘ ⟨f, g⟩).
    split; [split | intros h _]; apply thin_eq.
  - intro X. exists (t ∘ !). split; [exact I |].
    intros g _. apply thin_eq.
  - intros X Y. exists (e X Y). split; apply thin_eq.
Defined.

End ThinComparisons.

(** The unit keeps each object and each individual arrow.
    Only the specified equality of parallel arrows changes. *)

(** 单位保持每个对象和每条具体箭头，只改变平行箭头的指定相等。 *)

Definition ReachUnit (C : CCC)
  : CCCFct C (ImpMeetCCC (ReachImpMeet C))
  := ThinCCCF (D := ImpMeetCCC (ReachImpMeet C))
    (ReachPosetUnit C)
    id (λ _ _, id) (λ _ _, id).

Definition ReachLift {C D : CCC} `{H : !IsThin D}
    (F : CCCFct C D)
  : CCCFct (ImpMeetCCC (ReachImpMeet C)) D
  := ThinCCCF
    (@ThinF (ImpMeetCCC (ReachImpMeet C)) D H
      F (λ X Y f, fmap F f))
    (fct_terminal (F := F) 1).1 (fct_product_inv F)
    (λ X Y, (fct_exp (F := F) X Y).1).
