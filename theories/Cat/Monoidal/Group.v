From Cats Require Export
  Cat.Monoidal.Cartesian.
From Cats Require Import
  Algebra.Group.Morphism
  Cat.Induced
  Cat.Product.Transport.

Local Open Scope monoidal_scope.
Local Open Scope ob_scope.

(** * Internal Groups

    In a category with chosen finite products the two inverse diagrams
    compare a product with the constant unit arrow. The monoid already
    supplies the multiplication, unit and their laws. *)

(** * 内部群

    在选定有限积的范畴中，两条逆元图表把乘积与常值单位态射比较。
    乘法、单位元及其定律均由原有幺半群提供。 *)

Minks.Mixin IsGroupObj {C : Cat} `{HC : !HasCart C}
    (A : C) (i : Hom A A)
  extends @HasMonoidObj C _ A
  :=
  { group_obj_inv_l
      : monoid_obj_mul A ∘ ⟨i, id⟩ ≈ monoid_obj_unit A ∘ !
  ; group_obj_inv_r
      : monoid_obj_mul A ∘ ⟨id, i⟩ ≈ monoid_obj_unit A ∘ !
  }.

Minks.Mixin HasGroupObj {C : Cat} `{HC : !HasCart C} (A : C)
  extends @HasMonoidObj C _ A
  :=
  { group_obj_inv : Hom A A
  ; isGroupObj :: @IsGroupObj C HC A group_obj_inv hasMonoidObj
  }.

Arguments group_obj_inv_l {_ _ _ _ _} _.
Arguments group_obj_inv_r {_ _ _ _ _} _.
Arguments isGroupObj {_ _ _ _} _.

Minks.Struct GroupObj (C : Cat) `{HC : !HasCart C}
  extends @MonoidObj C _
  with  hasGroupObj
        : HasGroupObj [C, HC, monoidObject, hasMonoidObj].

Arguments GroupObjToMonoidObj {_ _} _.
Arguments GroupObjOfMonoidObj {_ _} _ _.
Arguments GroupObj_hasGroupObj {_ _} _.

Notation "'inv[' A ']'"
  := (@group_obj_inv _ _ _ _ (GroupObj_hasGroupObj A))
  (at level 0, format "inv[ A ]")
  : monoidal_scope.

(** ** Generalized Elements

    At each stage [X] the arrows into an internal monoid form a setoid
    monoid. Pairing supplies its multiplication and the terminal map
    supplies its constant unit. *)

(** ** 广义元素

    对任一对象 [X]，从它到内部幺半群的态射组成广集幺半群。
    配对给出乘法，终态射给出常值单位元。 *)

Section Elements.
Context {C : Cat} `{HC : !HasCart C} (X : C) (A : CartMonoid).

(** Evaluate a binary diagram on a generalized element. *)

(** 在广义元素处计算二元运算图表。 *)

Lemma element_mul_eval (u v w : Hom A A)
    (H : m[A] ∘ ⟨u,v⟩ ≈ w) (x : Hom X A)
  : m[A] ∘ ⟨u ∘ x,v ∘ x⟩ ≈ w ∘ x.
Proof.
  rewrite <- H, comp_assoc. apply comp_proper; [reflexivity |].
  symmetry. apply product_comp_r.
Qed.

Lemma element_unit_eval (x : Hom X A)
  : (e[A] ∘ ![A]) ∘ x ≈ e[A] ∘ !.
Proof.
  rewrite comp_assoc. apply comp_proper; [reflexivity | apply term_η].
Qed.

Program Definition ElementMagma : Magma
  := MakeMagma (HomSet X A)
    {|mul x y := m[A] ∘ ⟨x,y⟩
    ; mul_proper := _
    |}.
Next Obligation.
  intros f g E h k H. rewrite E, H. reflexivity.
Qed.

Program Definition ElementSemigroup : Semigroup
  := SemigroupOfMagma ElementMagma {|mul_assoc := _|}.
Next Obligation.
  change (m[A] ∘ ⟨m[A] ∘ ⟨x,y⟩,z⟩ ≈ m[A] ∘ ⟨x,m[A] ∘ ⟨y,z⟩⟩).
  pose proof (comp_proper _ _ (cartesian_monoid_assoc A)
    ⟨⟨x,y⟩,z⟩ _ (reflexivity _)) as H.
  rewrite !comp_assoc, product_assoc_pair, !product_comp_l,
    !comp_id_l in H. exact H.
Qed.

Program Definition ElementMonoid : Monoid
  := MonoidOfSemigroup ElementSemigroup
    {|mul_unit := e[A] ∘ !
    ; isUnit :=
      {|mul_unit_l := _
      ; mul_unit_r := _
      |}
    |}.
Next Obligation.
  change (m[A] ∘ ⟨e[A] ∘ !,x⟩ ≈ x).
  pose proof (element_mul_eval _ _ _ (cartesian_monoid_unit_l A) x)
    as H.
  rewrite element_unit_eval, !comp_id_l in H. exact H.
Qed.
Next Obligation.
  change (m[A] ∘ ⟨x,e[A] ∘ !⟩ ≈ x).
  pose proof (element_mul_eval _ _ _ (cartesian_monoid_unit_r A) x)
    as H.
  rewrite element_unit_eval, !comp_id_l in H. exact H.
Qed.

End Elements.

(** ** From Diagrams to Group Laws

    Postcomposition by the inverse is an inverse at every stage.
    Postcomposition by a monoid homomorphism preserves the pointwise
    operations, so the external uniqueness theorem applies. *)

(** ** 从图表到群律

    后合成取逆态射给出每个阶段上的逆。后合成幺半群同态保持逐点运算，
    因而可以应用外部的逆元唯一性定理。 *)

Section ElementGroups.
Context {C : Cat} `{HC : !HasCart C} (X : C).

Program Definition ElementGroup (A : GroupObj C) : Group
  := GroupOfMonoid (ElementMonoid X A)
    {|inv x := inv[A] ∘ x
    ; isInv :=
      {|mul_inv_l := _
      ; mul_inv_r := _
      |}
    |}.
Next Obligation.
  change (m[A] ∘ ⟨inv[A] ∘ x,x⟩ ≈ e[A] ∘ !).
  pose proof (element_mul_eval X A _ _ _
    (group_obj_inv_l (isGroupObj (GroupObj_hasGroupObj A))) x) as H.
  rewrite comp_id_l, element_unit_eval in H. exact H.
Qed.
Next Obligation.
  change (m[A] ∘ ⟨x,inv[A] ∘ x⟩ ≈ e[A] ∘ !).
  pose proof (element_mul_eval X A _ _ _
    (group_obj_inv_r (isGroupObj (GroupObj_hasGroupObj A))) x) as H.
  rewrite comp_id_l, element_unit_eval in H. exact H.
Qed.

#[program]
Definition element_monoid_map {A B : CartMonoid}
    (f : MonoidHomS A B)
  : MonoidMap (ElementMonoid X A) (ElementMonoid X B)
  := MakeMonoidMap (MakeFunS_resp {|resp_func x := f.1 ∘ x|})
    {|map_mul := _|} {|map_one := _|}.
Next Obligation.
  intros x y E. apply comp_proper; [reflexivity | exact E].
Qed.
Next Obligation.
  destruct f as [f [Hu Hm]].
  change (f ∘ (m[A] ∘ ⟨x,y⟩) ≈ m[B] ∘ ⟨f ∘ x,f ∘ y⟩).
  setoid_rewrite cartesian_tensor_map in Hm.
  rewrite <- comp_assoc, Hm, comp_assoc.
  apply comp_proper; [reflexivity | apply product_comp_l].
Qed.
Next Obligation.
  destruct f as [f [Hu Hm]].
  change (f ∘ (e[A] ∘ ![X]) ≈ e[B] ∘ !).
  rewrite <- comp_assoc, Hu. reflexivity.
Qed.

End ElementGroups.

(** A monoid homomorphism between group objects preserves the inverse.
    Evaluate the external preservation law at the identity arrow. *)

(** 群对象之间的幺半群同态自动保持逆。把广义元素的同态定理应用于
    源对象的恒等态射即可。 *)

Lemma group_obj_hom_inv {C : Cat} `{HC : !HasCart C}
    {A B : GroupObj C} (f : MonoidHomS A B)
  : f.1 ∘ inv[A] ≈ inv[B] ∘ f.1.
Proof.
  pose proof (@group_map_inv (ElementGroup A A) (ElementGroup A B)
    (element_monoid_map A f) id[A]) as H.
  change (f.1 ∘ (inv[A] ∘ id[A]) ≈ inv[B] ∘ (f.1 ∘ id[A])) in H.
  rewrite !comp_id_r in H. exact H.
Qed.

(** ** The Category of Internal Groups

    The forgetful functor to internal monoids is fully faithful.
    Its action on arrows and the chosen preimages are identities. *)

(** ** 内部群范畴

    到内部幺半群的遗忘函子全忠实。态射作用及所选原像都是恒等映射。 *)

Section GroupObjects.
Context (C : Cat) `{HC : !HasCart C}.

Definition GroupObjCat : Cat
  := @InducedCat (MonoidObjCat C) (GroupObj C) GroupObjToMonoidObj.

Definition GroupObjForgetF : Fct GroupObjCat (MonoidObjCat C)
  := @InducedInclusionF (MonoidObjCat C)
       (GroupObj C) GroupObjToMonoidObj.

Definition group_obj_forget_fully_faithful
  : is_fully_faithful GroupObjForgetF
  := @induced_inclusion_fully_faithful (MonoidObjCat C)
       (GroupObj C) GroupObjToMonoidObj.

End GroupObjects.
