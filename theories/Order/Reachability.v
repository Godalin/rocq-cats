From Cats.Order Require Export Heyting.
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

(** * Reachability and Implication

    Keep each arrow as a witness of comparison. Two objects
    agree when there are arrows both ways. Their composites
    need not be identities in the original category. *)

(** * 可达性与蕴含

    每条箭头都是比较见证。对象间双向存在箭头即视为相等，
    不要求它们在原范畴中的复合为恒等。 *)

Definition ReachPoset (C : Cat)
  : Poset.
Proof.
  refine (@PosetOfRelation C (@Hom C) _).
  split.
  - exact (λ _, id).
  - exact (λ _ _ _ f g, g ∘ f).
Defined.

Definition ReachPosetUnit (C : Cat)
  : Fct C (OrderCatAt (ReachPoset C))
  := @ThinF C (OrderCatAt (ReachPoset C)) _
    (λ X, X) (λ _ _ f, f).

(** Functors into a poset factor through the same
    monotone map. Natural isomorphism becomes exactly
    pointwise equality of these maps. *)

(** 到偏序的函子分解为底层单调映射。自然同构恰好对应
    这些映射的逐点相等。 *)

Section Factorization.
Context {C : Cat} {P : Poset}.

Definition reach_map_of_fct (F : Fct C (OrderCatAt P))
  : MonotoneMapS (ReachPoset C) P.
Proof.
  assert (m : is_monotone (ReachPoset C) P F).
  { exact (λ x y h, fmap F h). }
  exact (monotone_resp m; m).
Defined.

Definition ReachFactorF (g : MonotoneMapS (ReachPoset C) P)
  : Fct (OrderCatAt (ReachPoset C)) (OrderCatAt P)
  := @ThinF (OrderCatAt (ReachPoset C)) (OrderCatAt P) _
    g.1 g.2.

Definition reach_factorization (F : Fct C (OrderCatAt P))
    (g : MonotoneMapS (ReachPoset C) P)
  : ReachFactorF g ∘F ReachPosetUnit C ≅N F
    ↔ g ≈S reach_map_of_fct F.
Proof.
  split.
  - intros [α i] x. exact (leq_antisym _ _ (α x) (i x).1).
  - intro h. apply thin_nat_iso. intro x.
    destruct (fst (poset_equiv _ _) (h x)) as [i j].
    exists i, j. split; exact tt.
Defined.

End Factorization.

(** Terminal objects and products supply finite meets.
    The opposite constructions supply finite joins. *)

(** 终对象与积给出有限交，对偶构造给出有限并。 *)

Definition ReachPoset_HasTop (C : Cat) `{!HasTerminal C}
  : HasTop (ReachPoset C)
  := @Build_HasTop (ReachPoset C) _ 1 (λ _, !).

Definition ReachPoset_HasMeet (C : Cat) `{!HasProduct C}
  : HasMeet (ReachPoset C).
Proof.
  refine (@Build_HasMeet (ReachPoset C) _ (λ x y : C, (x × y)%ob) _).
  intros x y. split.
  - exact (π1[x,y], π2[x,y]).
  - exact (λ z f g, ⟨f, g⟩).
Defined.

Definition ReachPoset_HasBottom (C : Cat) `{!HasInitial C}
  : HasBottom (ReachPoset C)
  := @BottomOfLeast (ReachPoset C) _ (@Init C _) (@init C _).

Definition ReachPoset_HasJoin (C : Cat) `{!HasCoproduct C}
  : HasJoin (ReachPoset C).
Proof.
  pose (m := @ReachPoset_HasMeet (C^op) _).
  exact (@JoinOfUniversal (ReachPoset C) _ (@meet _ _ m)
    (@meet_universal _ _ m)).
Defined.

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

(** ** Models with Named Generators

    Use the full subcategory on implicative meet-semilattices
    with an assignment. Morphisms preserve the chosen operations
    and generators up to the specified equality. In a poset
    target this amounts to pointwise equality. *)

(** ** 带指定生成元的模型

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
