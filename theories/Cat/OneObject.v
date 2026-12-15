From Cats Require Export
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.CatCat
  Cat.Groupoid.Core.
From Cats Require Import
  Cat.Induced.

(** * Strict One-Object Categories

    The object type comes with a chosen point and a contraction to it.
    Object paths are used only to change endpoints. All arrow equations
    use the original hom-setoid. *)

(** * 严格单对象范畴

    对象类型带有指定点及到该点的收缩。对象路径只用于调整端点，
    态射方程仍使用原有的 Hom 广集相等。 *)

Minks.Mixin HasSoleObj (C : Cat)
  :=
  { sole : C
  ; sole_path (X : C) : X = sole
  }.

Minks.Struct OneObj
  over category : Cat
  with  hasSoleObj as hasSoleObj : HasSoleObj.

Arguments sole _ {_}.
Arguments sole_path {_ _} _.

(** ** Comparing Endpoints

    Contractibility proves uniqueness of object paths locally. No
    uniqueness principle for arbitrary types is needed. *)

(** ** 比较端点

    可收缩性给出此处对象路径的唯一性，无需假设任意类型的路径唯一。 *)

Section Endpoints.
Context {C : Cat} `{H : !HasSoleObj C}.

Lemma sole_path_unique {X Y : C} (p q : X = Y) : p = q.
Proof.
  assert (K : ∀ (A B : C) (e : A = B),
    e = eq_trans (sole_path A) (eq_sym (sole_path B))).
  { intros A B e. destruct e. destruct (sole_path A). reflexivity. }
  exact (eq_trans (K _ _ p) (eq_sym (K _ _ q))).
Qed.

Definition sole_arrow {X Y : C} (f : Hom X Y)
  : Hom (sole C) (sole C)
  := match sole_path X in _ = A, sole_path Y in _ = B
      return Hom A B with
     | eq_refl, eq_refl => f
     end.

Lemma sole_arrow_end (f : Hom (sole C) (sole C))
  : sole_arrow f ≈ f.
Proof.
  unfold sole_arrow.
  rewrite (sole_path_unique (sole_path (sole C)) eq_refl).
  reflexivity.
Qed.

Global Instance sole_arrow_proper {X Y : C}
  : Proper (≈[X,Y] ==> ≈[sole C,sole C]) sole_arrow.
Proof.
  destruct (eq_sym (sole_path X)), (eq_sym (sole_path Y)).
  intros f g E. rewrite !sole_arrow_end. exact E.
Qed.

Lemma sole_arrow_id (X : C) : sole_arrow id[X] ≈ id.
Proof.
  destruct (eq_sym (sole_path X)). apply sole_arrow_end.
Qed.

Lemma sole_arrow_comp {X Y Z : C} (g : Hom Y Z) (f : Hom X Y)
  : sole_arrow (g ∘ f) ≈ sole_arrow g ∘ sole_arrow f.
Proof.
  destruct (eq_sym (sole_path X)), (eq_sym (sole_path Y)),
    (eq_sym (sole_path Z)).
  rewrite !sole_arrow_end. reflexivity.
Qed.

End Endpoints.

(** ** Functors with a Fixed Comparison

    Ordinary natural isomorphisms can conjugate endomorphisms by a
    nontrivial unit. Compare functors by their action at the chosen
    point, after identifying the endpoints by the given contraction. *)

(** ** 固定比较分量的函子

    普通自然同构可以通过非平凡可逆元共轭自态射。用指定收缩对齐端点，
    然后比较函子在指定点上的作用。 *)

Section Comparison.
Context {C D : OneObj}.

Definition one_map (F : Fct C D) (f : Hom (sole C) (sole C))
  := sole_arrow (fmap F f).

Definition one_fct_eq (F G : Fct C D)
  := ∀ f, one_map F f ≈ one_map G f.

Lemma one_map_fmap (F : Fct C D) {X Y : C} (f : Hom X Y)
  : one_map F (sole_arrow f) ≈ sole_arrow (fmap F f).
Proof.
  destruct (eq_sym (sole_path X)), (eq_sym (sole_path Y)).
  apply sole_arrow_proper. apply fmap_proper. apply sole_arrow_end.
Qed.

Global Instance one_map_proper (F : Fct C D)
  : Proper (≈[sole C,sole C] ==> ≈[sole D,sole D]) (one_map F).
Proof.
  intros f g E. unfold one_map. apply sole_arrow_proper.
  now apply fmap_proper.
Qed.

(** The comparison at any two objects is the transported identity. *)

(** 任意两个对象间的规范比较是沿对象路径运输的恒等态射。 *)

Definition sole_cmp (X Y : D) : Hom X Y
  := eq_to_hom (eq_trans (sole_path X) (eq_sym (sole_path Y))).

Lemma sole_cmp_id (X : D) : sole_cmp X X ≈ id.
Proof.
  unfold sole_cmp. rewrite (sole_path_unique _ eq_refl). reflexivity.
Qed.

Lemma sole_cmp_square {X Y X' Y' : D} (f : Hom X Y) (g : Hom X' Y')
  : sole_arrow f ≈ sole_arrow g ↔
      sole_cmp Y Y' ∘ f ≈ g ∘ sole_cmp X X'.
Proof.
  destruct (eq_sym (sole_path X)), (eq_sym (sole_path Y)),
    (eq_sym (sole_path X')), (eq_sym (sole_path Y')).
  rewrite !sole_arrow_end, !sole_cmp_id, comp_id_l, comp_id_r.
  split; trivial.
Qed.

Program Definition OneFctIso {F G : Fct C D} (H : one_fct_eq F G)
  : F ≅N G
  := (MakeNat {|nt X := sole_cmp (F X) (G X)|} {|nat_naturality := _|}; _).
Next Obligation.
  apply (fst (sole_cmp_square _ _)).
  rewrite <- !one_map_fmap. apply H.
Qed.
Next Obligation.
  intro X. unfold sole_cmp.
  exists (eq_to_hom (eq_sym
    (eq_trans (sole_path (F X)) (eq_sym (sole_path (G X)))))).
  split; [apply eq_to_hom_inv_l | apply eq_to_hom_inv_r].
Defined.

Lemma one_fct_eq_iso (F G : Fct C D)
  : one_fct_eq F G ↔
    ∃ i : F ≅N G, i.1 (sole C) ≈ sole_cmp (F (sole C)) (G (sole C)).
Proof.
  split.
  - intro H. exists (OneFctIso H). reflexivity.
  - intros [i E] f. apply (snd (sole_cmp_square _ _)).
    rewrite <- E. exact (nat_naturality i.1 f).
Qed.

End Comparison.

(** ** The Category of Strict Presentations

    The arrows are ordinary functors. Their equality retains the
    canonical comparison, so composition can use the original functors. *)

(** ** 严格呈现的范畴

    态射是普通函子。相等保留规范比较，复合沿用原有函子复合。 *)

Program Definition OneObjFctS (C D : OneObj) : SetC
  := MakeSetC (Fct C D) {|set_equiv := one_fct_eq|}.
Next Obligation.
  split.
  - intros F f. reflexivity.
  - intros F G E f. symmetry. apply E.
  - intros F G H E K f. transitivity (one_map G f); auto.
Qed.

Lemma one_map_comp {C D E : OneObj} (G : Fct D E) (F : Fct C D)
    (f : Hom (sole C) (sole C))
  : one_map (G ∘F F) f ≈ one_map G (one_map F f).
Proof. symmetry. exact (one_map_fmap G (fmap F f)). Qed.

Program Definition OneObjCat : Cat
  := MakeCat OneObj
    {|CatHomSet := OneObjFctS
    ; cat_id _ := IdF
    ; cat_comp _ _ _ := CompF
    |}.
Next Obligation.
  intros G G' EG F F' EF f. rewrite !one_map_comp.
  transitivity (one_map G (one_map F' f)).
  - apply one_map_proper. apply EF.
  - apply EG.
Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** Forgetting the chosen point also forgets the condition on the
    comparison. Every equality of pointed actions yields an ordinary
    natural isomorphism. *)

(** 遗忘指定点时也遗忘对比较分量的限制。指定点处的作用相等给出普通
    自然同构。 *)

Program Definition OneObjForgetF : Fct OneObjCat CatCat
  := MakeFct
    {|fobj C := (C : Cat)
    ; fmap _ _ F := F
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros F G E. exact (OneFctIso E). Defined.
Next Obligation. reflexivity. Defined.
Next Obligation. reflexivity. Defined.

(** ** Strict One-Object Groupoids

    The chosen point and arrow inverses belong to the same category.
    Functors preserve inverses by uniqueness. Equality of functors uses
    the canonical comparison at the chosen point as in [OneObjCat]. *)

(** ** 严格单对象群胚

    指定点和态射的逆属于同一个范畴。逆的唯一性保证函子保持逆。
    函子相等沿用 [OneObjCat] 在指定点处的规范比较。 *)

Minks.Struct OneObjGpd
  extends OneObj, Gpd.

Definition OneObjGpdCat : Cat
  := @InducedCat OneObjCat OneObjGpd OneObjGpdToOneObj.

Definition OneObjGpdForgetF : Fct OneObjGpdCat OneObjCat
  := @InducedInclusionF OneObjCat OneObjGpd OneObjGpdToOneObj.

Definition one_obj_gpd_forget_fully_faithful
  : is_fully_faithful OneObjGpdForgetF
  := @induced_inclusion_fully_faithful OneObjCat
       OneObjGpd OneObjGpdToOneObj.
