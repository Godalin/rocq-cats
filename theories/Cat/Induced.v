From Cats Require Export
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
From Cats Require Import
  Cat.CatCat
  Cat.Isomorphism.

(** * Categories Induced by an Object Map

    A map [j : O → C] selects a family of objects, possibly
    with repetitions. The induced category has objects [O] and
    uses the entire hom-setoid from [j X] to [j Y]. *)

(** * 由对象映射诱导的范畴

    映射 [j : O → C] 选取一族可以重复的对象。诱导范畴以 [O]
    为对象类型，从 [X] 到 [Y] 的态射广集就是从 [j X] 到 [j Y]
    的整个态射广集。 *)

#[program]
Definition InducedCat {C : Cat}
    (O : Type) (j : O → C)
  : Cat
  := MakeCat O
    {|CatHomSet X Y := HomSet (j X) (j Y)
    ; cat_id X := id
    ; cat_comp X Y Z := comp
    ; cat_comp_proper X Y Z := comp_proper
    |}.
Next Obligation. apply comp_id_r. Qed.
Next Obligation. apply comp_id_l. Qed.
Next Obligation. apply comp_assoc. Qed.

(** The inclusion acts identically on arrows. Its laws remain
    transparent when equality carries computational inverse data. *)

(** 嵌入函子在态射上恒等作用。当相等携带可计算的逆数据时，
    函子律仍保持透明。 *)

#[program]
Definition InducedInclusionF {C : Cat}
    (O : Type) (j : O → C)
  : Fct (InducedCat O j) C
  := MakeFct
    {|fobj := j
    ; fmap _ _ f := f
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. exact H. Defined.
Next Obligation. reflexivity. Defined.
Next Obligation. reflexivity. Defined.

(** The inclusion is fully faithful with identity preimages. *)

(** 嵌入函子全忠实，每条态射的原像就是它自身。 *)

Definition induced_inclusion_fully_faithful {C : Cat}
    (O : Type) (j : O → C)
  : is_fully_faithful (InducedInclusionF O j).
Proof.
  split.
  - intros X Y f. exists f. reflexivity.
  - intros X Y f g H. exact H.
Defined.

(** ** Factoring a Functor

    Factor [F] through the category induced by its object map.
    The first functor fixes objects and acts on arrows as [F] does.
    The inclusion then recovers [F] up to natural isomorphism. *)

(** ** 函子的分解

    通过 [F] 的对象映射诱导的范畴分解 [F]。第一个函子固定对象，
    在态射上沿用 [F] 的作用。再复合嵌入函子，所得函子与 [F]
    自然同构。 *)

#[program]
Definition InducedF {C D : Cat} (F : Fct C D)
  : Fct C (InducedCat C F)
  := MakeFct
    {|fobj X := X
    ; fmap _ _ f := fmap F f
    ; isFct :=
      {|fmap_proper X Y := fmap_proper (IsFct := isFct F)
      ; fmap_id X := fmap_id (IsFct := isFct F)
      ; fmap_comp X Y Z g f := fmap_comp (IsFct := isFct F) g f
      |}
    |}.

(** Identity arrows give the comparison in both directions. *)

(** 两个方向的比较分量都是恒等态射。 *)

#[program]
Definition InducedFactorN {C D : Cat} (F : Fct C D)
  : InducedInclusionF C F ∘F InducedF F ⇒ F
  := MakeNat {|nt X := id|} {|nat_naturality := _|}.
Next Obligation. rewrite comp_id_l, comp_id_r. reflexivity. Qed.

Definition InducedFactorIso {C D : Cat} (F : Fct C D)
  : InducedInclusionF C F ∘F InducedF F ≅N F.
Proof.
  exists (InducedFactorN F). intro X.
  exists id. split; apply comp_id_l.
Defined.

(** ** Representatives for an Induced Category

    Choose a representative [r X] and an isomorphism [j (r X) ≅ X]
    for each object [X]. These choices give a quasi-inverse to the
    inclusion and both natural isomorphisms of the equivalence. *)

(** ** 诱导范畴的对象代表

    为每个对象 [X] 选取代表 [r X] 和同构 [j (r X) ≅ X]。
    这些选择给出嵌入函子的拟逆及范畴等价所需的两个自然同构。 *)

Section Representatives.
Context {C : Cat} (O : Type) (j : O → C)
  (r : C → O) (ε : ∀ X, j (r X) ≅ X).

#[program]
Definition InducedRepresentativesF
  : Fct C (InducedCat O j)
  := MakeFct
    {|fobj := r
    ; fmap X Y f := (ε Y).2.1 ∘ f ∘ (ε X).1
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g H. rewrite H. reflexivity. Qed.
Next Obligation. rewrite comp_id_r. exact (fst (ε X).2.2). Qed.
Next Obligation.
  rewrite !comp_assoc, <- (comp_assoc (ε Y).1),
    (snd (ε Y).2.2), comp_id_l. reflexivity.
Qed.

(** The chosen isomorphisms are natural in the ambient category. *)

(** 选定的同构在环境范畴中自然。 *)

#[program]
Definition InducedCounitN
  : InducedInclusionF O j ∘F InducedRepresentativesF ⇒ IdF
  := MakeNat {|nt X := (ε X).1|} {|nat_naturality := _|}.
Next Obligation.
  rewrite <- !comp_assoc, (snd (ε Y).2.2), comp_id_l. reflexivity.
Qed.

Definition induced_counit_nat_iso
  : InducedInclusionF O j ∘F InducedRepresentativesF ≅N IdF.
Proof.
  exists InducedCounitN. intro X. exact (ε X).2.
Defined.

(** Evaluating the same isomorphisms at [j X] gives the
    comparison in the induced category. *)

(** 在 [j X] 处取同一组同构，得到诱导范畴中的比较。 *)

#[program]
Definition InducedUnitN
  : InducedRepresentativesF ∘F InducedInclusionF O j ⇒ IdF
  := MakeNat {|nt X := (ε (j X)).1|} {|nat_naturality := _|}.
Next Obligation.
  change ((ε (j Y)).1 ∘ ((ε (j Y)).2.1 ∘ f ∘ (ε (j X)).1)
    ≈ f ∘ (ε (j X)).1).
  rewrite <- !comp_assoc, (snd (ε (j Y)).2.2), comp_id_l.
  reflexivity.
Qed.

Definition induced_unit_nat_iso
  : InducedRepresentativesF ∘F InducedInclusionF O j
    ≅N IdF.
Proof.
  exists InducedUnitN. intro X. exact (ε (j X)).2.
Defined.

End Representatives.

(** ** Changing Presentations in an Induced Category

    Two families in one category may index the same objects
    up to isomorphism. Each comparison transports arrows by
    conjugation. The index maps need no inverse equations. *)

(** ** 更换诱导范畴中的呈现

    同一范畴中的两族对象可按不同方式索引同构的对象。
    比较同构以共轭搬运箭头，索引映射无需满足互逆方程。 *)

Section Presentations.
Context {C : Cat} {A B : Type} (J : A → C) (K : B → C)
    (r : A → B) (i : ∀ x, J x ≅ K (r x)).

#[program]
Definition InducedChangeF
  : Fct (InducedCat A J) (InducedCat B K)
  := MakeFct
    {|fobj := r
    ; fmap x y f := (i y).1 ∘ f ∘ (i x).2.1
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros f g h. rewrite h. reflexivity. Qed.
Next Obligation. rewrite comp_id_r. exact (snd (i X).2.2). Qed.
Next Obligation.
  rewrite !comp_assoc, <- (comp_assoc (i Y).2.1),
    (fst (i Y).2.2), comp_id_l. reflexivity.
Qed.

End Presentations.

(** Composing the comparison components gives the unit.
    Swapping the two presentations gives the counit. *)

(** 复合比较分量给出单位，交换两种呈现即得余单位。 *)

Section Comparison.
Context {C : Cat} {A B : Type} (J : A → C) (K : B → C)
    (r : A → B) (s : B → A)
    (i : ∀ x, J x ≅ K (r x)) (j : ∀ y, K y ≅ J (s y)).

Definition induced_change_unit
  : InducedChangeF K J s j ∘F InducedChangeF J K r i ≅N IdF.
Proof.
  unshelve notypeclasses refine
    (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
  - exact (λ x, (iso_trans (i x) (j (r x))).2.1).
  - intros x y f.
    change ((i y).2.1 ∘ (j (r y)).2.1
      ∘ ((j (r y)).1 ∘ ((i y).1 ∘ f ∘ (i x).2.1)
        ∘ (j (r x)).2.1)
      ≈ f ∘ ((i x).2.1 ∘ (j (r x)).2.1)).
    rewrite !comp_assoc, <- (comp_assoc (j (r y)).2.1),
      (fst (j (r y)).2.2), comp_id_l,
      <- (comp_assoc (i y).2.1), (fst (i y).2.2), comp_id_l.
    reflexivity.
  - intro x. exact (iso_symm (iso_trans (i x) (j (r x)))).2.
Defined.

End Comparison.

Definition InducedChangeIso {C : Cat} {A B : Type}
    (J : A → C) (K : B → C) (r : A → B) (s : B → A)
    (i : ∀ x, J x ≅ K (r x)) (j : ∀ y, K y ≅ J (s y))
  : InducedCat A J ≅[CatCat] InducedCat B K.
Proof.
  exists (InducedChangeF J K r i), (InducedChangeF K J s j).
  split; apply induced_change_unit.
Defined.
