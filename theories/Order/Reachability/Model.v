From Cats Require Export
  Order.Reachability.CCC.
From Cats.Cat Require Import
  Core
  Terminal
  Product.Core
  Coproduct.Core
  Exponential.Core
  CCC.Core
  CCC.Functor
  CCC.Category
  CCC.Model
  Functor.Core
  Isomorphism
  Natural
  Induced
  FreeObject.Adjunction
  Colimit.Initial.

#[local]
Open Scope order_scope.
#[local]
Open Scope ob_scope.
#[local]
Open Scope hom_scope.

(** * Models with Named Generators

    Use the full subcategory on implicative meet-semilattices
    with an assignment. Morphisms preserve the chosen operations
    and generators up to the specified equality. In a poset
    target this amounts to pointwise equality. *)

(** * 带指定生成元的模型

    取配有赋值的带蕴含交半格所确定的满子范畴。态射在指定相等
    意义下保持选定运算与生成元。在偏序目标中按逐点相等比较。 *)

Minks.Mixin HasValuation (B : Type) (P : ImpMeetSemilattice)
  := { valuation : B → P }.

Minks.Struct ImpMeetModel (B : Type)
  over  modelOrder : ImpMeetSemilattice
  with  hasValuation : HasValuation [B, modelOrder].

Arguments ImpMeetModel_hasValuation {_} _.
Arguments valuation {_ _} _ _.
Arguments MakeImpMeetModel {_} _ _.

Definition ImpMeetToModel {B} (P : ImpMeetModel B)
  : CCCModel B
  := MakeCCCModel (ImpMeetCCC P)
    (Build_HasGenInterp B (ImpMeetCCC P)
      (valuation (ImpMeetModel_hasValuation P))).

Definition ImpMeetModelCat (B : Type)
  : Cat
  := @InducedCat (CCCModelCat B) (ImpMeetModel B)
    ImpMeetToModel.

Definition ImpMeetInclusionF (B : Type)
  : Fct (ImpMeetModelCat B) (CCCModelCat B)
  := @InducedInclusionF (CCCModelCat B) (ImpMeetModel B)
    ImpMeetToModel.

Definition ImpMeetInclusionF_fully_faithful (B : Type)
  : is_fully_faithful (ImpMeetInclusionF B)
  := @induced_inclusion_fully_faithful (CCCModelCat B)
    (ImpMeetModel B) ImpMeetToModel.

Definition ReachModel {B} (M : CCCModel B)
  : ImpMeetModel B
  := MakeImpMeetModel (ReachImpMeet M)
    (Build_HasValuation B (ReachImpMeet M) (gen M)).

Definition ReachModelUnit {B} (M : CCCModel B)
  : CCCModelMap M (ImpMeetToModel (ReachModel M))
  := CCCModelMapOfIso (X := M)
    (Y := ImpMeetToModel (ReachModel M))
    (ReachUnit M) (λ _, iso_refl).

(** The factorization reuses both the action and the
    generator comparisons. Uniqueness only needs the
    components of the given natural isomorphism. *)

(** 分解沿用函子作用和生成元比较。唯一性只需要给定自然同构
    的各分量。 *)

Definition ReachModel_universal {B} (M : CCCModel B)
  : is_universal_arrow (ImpMeetInclusionF B)
      (X := M) (A := ReachModel M) (ReachModelUnit M).
Proof.
  intros P F.
  pose (G := CCCModelMapOfIso
    (X := ImpMeetToModel (ReachModel M))
    (Y := ImpMeetToModel P) (ReachLift F) (gen_iso F)).
  exists G. split.
  - unshelve eexists.
    + apply thin_nat_iso. intro X. exact iso_refl.
    + intro b. exact tt.
  - intros H [[α i] E].
    unshelve eexists.
    + apply thin_nat_iso. intro x. exact (α x; i x).
    + intro b. exact tt.
Defined.

#[global]
Instance ImpMeetInclusionF_HasFreeObj (B : Type)
  : HasFreeObj (ImpMeetInclusionF B)
  := FreeObjOfUniversal (ImpMeetInclusionF B) ReachModel
    ReachModelUnit ReachModel_universal.

Definition ReachModelF (B : Type)
  : Fct (CCCModelCat B) (ImpMeetModelCat B)
  := FreeFct (ImpMeetInclusionF B).

Definition ReachModelAdj (B : Type)
  : ReachModelF B ⊣ ImpMeetInclusionF B
  := FreeAdj (ImpMeetInclusionF B).

(** The left adjoint acts on maps and takes free
    models to free models with the same generators. *)

(** 左伴随作用于模型映射，并把自由模型送到同一组生成元上的
    自由模型。 *)

Definition reach_map {B} {X Y : CCCModel B}
    (f : Hom[CCCModelCat B] X Y)
  : Hom[ImpMeetModelCat B] (ReachModel X) (ReachModel Y)
  := fmap (ReachModelF B) f.

Definition ReachModel_initial {B} {X : CCCModel B}
    (h : @is_initial (CCCModelCat B) X)
  : @is_initial (ImpMeetModelCat B) (ReachModel X)
  := left_adjoint_preserves_initial (ReachModelAdj B) h.

(** ** Order Laws for Model Maps

    Thinness turns preservation into equations of elements.
    Conversely the reverse bounds on operations suffice,
    since monotonicity and the universal maps give the
    forward comparisons. *)

(** ** 模型映射的序律

    薄性将保持性化为元素等式。反过来只需给出运算的反向界，
    因为单调性与泛箭头给出正向比较。 *)

Section ModelMaps.
Context {B : Type} {P Q : ImpMeetModel B}.
Let C := ImpMeetToModel P.
Let D := ImpMeetToModel Q.

Definition ImpMeetMapOfMonotone (f : P → Q)
    (m : is_monotone P Q f)
    (t : ⊤ ≤ f ⊤)
    (p : ∀ x y, f x ⊓ f y ≤ f (x ⊓ y))
    (e : ∀ x y, (f x ⇒ₕ f y) ≤ f (x ⇒ₕ y))
    (a : ∀ b, gen D b ≈S f (gen C b))
  : Hom[ImpMeetModelCat B] P Q.
Proof.
  refine (CCCModelMapOfIso (X := C) (Y := D)
    (ThinCCCF (@ThinF C D _ f m) t p e) _).
  intro b. destruct (fst (poset_equiv _ _) (a b)) as [i j].
  exists i, j. split; exact tt.
Defined.

Definition imp_meet_map_eq (F G : Hom[ImpMeetModelCat B] P Q)
  : F ≈ G ↔ ∀ x : P, F x ≈S G x.
Proof.
  split.
  - intros [[α i] h] x.
    exact (leq_antisym _ _ (α x) (i x).1).
  - intro h. unshelve eexists.
    + apply thin_nat_iso. intro x.
      destruct (fst (poset_equiv _ _) (h x)) as [i j].
      exists i, j. split; exact tt.
    + intro b. exact tt.
Defined.

Context (F : Hom[ImpMeetModelCat B] P Q).

Lemma imp_meet_map_gen (b : B)
  : F (gen C b) ≈S gen D b.
Proof.
  exact (leq_antisym _ _ (gen_iso F b).2.1 (gen_iso F b).1).
Qed.

Lemma imp_meet_map_top
  : F ⊤ ≈S (⊤ : Q).
Proof.
  apply leq_antisym; [apply leq_top |].
  exact (fct_terminal (F := F) 1).1.
Qed.

Lemma imp_meet_map_meet (x y : P)
  : F (x ⊓ y) ≈S F x ⊓ F y.
Proof.
  pose (i := fct_product_iso F x y).
  exact (leq_antisym _ _ i.1 i.2.1).
Qed.

Lemma imp_meet_map_imply (x y : P)
  : F (x ⇒ₕ y) ≈S (F x ⇒ₕ F y).
Proof.
  apply leq_antisym.
  - exact (fct_exp_cmp F x y).
  - exact (fct_exp (F := F) x y).1.
Qed.

End ModelMaps.
