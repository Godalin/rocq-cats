From Cats Require Export
  Algebra.Ring.Category
  Algebra.Monoid.Presentation
  Cat.Preadditive.
From Cats Require Import
  Cat.Restricted.

#[local]
Open Scope ring_scope.

(** * Rings and Preadditive Categories

    The product of endomorphisms is composition, in the order
    [g ⋅ f = g ∘ f]. Both distributive laws are bilinearity.
    Commutativity would be an extra condition. *)

(** * 环与预加性范畴

    自态射的乘法是复合，次序为 [g ⋅ f = g ∘ f]。
    两条分配律即双线性，乘法交换性仍是额外条件。 *)

Section Endomorphisms.
Context (C : Cat) `{!HasPreadditive C} (X : C).

#[program]
Definition EndRing
  : Ring
  := let A := HomGroup X X in
     RingOfMonoid (EndMonoid C X)
       (AbGroup_hasMagma A) (AbGroup_isSemigroup A)
       (AbGroup_hasUnit A) (AbGroup_hasInv A)
       (AbGroup_isCommMagma A)
       {|mul_add_l := _
       ; mul_add_r := _
       |}.
Next Obligation. apply comp_add_l. Qed.
Next Obligation. apply comp_add_r. Qed.

End Endomorphisms.

(** The only hom-set of a ring carries its original addition.
    Both structures share the original one-object category. *)

(** 环的唯一态射广集使用原来的加法。两个结构共享原单对象范畴。 *)

Minks.Struct OneObjPreadditive
  extends OneObj, PreadditiveCat.

#[program]
Definition RingOneObj (R : Ring)
  : OneObjPreadditive
  := OneObjPreadditiveOfOneObj (MonoidOneObj R)
    {|hom_add_group _ _ := _|}
    {|comp_add_l := _
    ; comp_add_r := _
    |}.
Next Obligation. apply mul_add_l. Qed.
Next Obligation. apply mul_add_r. Qed.

Definition OneObjRing (C : OneObjPreadditive)
  := EndRing C (sole C).

(** ** Homomorphisms and Additive Functors

    Restrict the existing monoid comparison on both sides. Ring
    homomorphisms preserve one. Equality of functors is tested
    at the chosen object, with the fixed endpoint comparison. *)

(** ** 同态与加性函子

    同时限制已有幺半群比较的两侧。环同态保持一。
    函子相等在指定对象处按固定的端点比较检验。 *)

#[program]
Definition OneObjPreadditiveCat
  : Cat
  := RestrictedCat (@PredicateRestriction OneObjCat OneObjPreadditive
       OneObjPreadditiveToOneObj
       (λ C D F, IsAdditiveF F) _ _).
Next Obligation. apply IdF_IsAdditiveF. Qed.
Next Obligation. apply CompF_IsAdditiveF; assumption. Qed.

(** Transport to the unique object preserves the chosen sum.
    Only endpoint paths are eliminated. *)

(** 运输到唯一对象保持选定的和，只需消去端点之间的路径。 *)

Lemma sole_arrow_add {C : OneObjPreadditive}
    {X Y : C}
    (f g : Hom X Y)
  : sole_arrow (f +ₕ g) ≈ sole_arrow f +ₕ sole_arrow g.
Proof.
  destruct (eq_sym (sole_path X)), (eq_sym (sole_path Y)).
  rewrite !sole_arrow_end. reflexivity.
Qed.

(** A single ring map gives an additive functor even when
    the two rings live at different universe levels. *)

(** 即使两个环处于不同的宇宙层级，单个环同态仍给出加性函子。 *)

#[program]
Definition RingMapF {R S : Ring} (f : RingMap R S)
  : AdditiveFct (RingOneObj R) (RingOneObj S)
  := MakeAdditiveFct _ _ (MonoidMapF f) _.
Next Obligation.
  constructor. intros A B x y. exact (map_add f x y).
Qed.

#[program]
Definition RingOneObjF
  : Fct RingCat OneObjPreadditiveCat
  := MakeFct
    {|fobj := RingOneObj
    ; fmap _ _ f := (RingMapF f; _)
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  exact (AdditiveFct_isAdditiveF _ _ (RingMapF f)).
Qed.
Next Obligation. intros f g E x. apply E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

#[program]
Definition OneObjRingF
  : Fct OneObjPreadditiveCat RingCat
  := MakeFct
    {|fobj := OneObjRing
    ; fmap C D f :=
        RingMapOfMonoidMap (one_monoid_map f.1) {|map_bop := _|}
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  unfold one_map. cbn.
  transitivity (sole_arrow (fmap f.1 x +ₕ fmap f.1 y)).
  - apply sole_arrow_proper. apply (fmap_add (IsAdditiveF := f.2)).
  - apply sole_arrow_add.
Qed.
Next Obligation. intros f g E x. apply E. Qed.
Next Obligation. intro x. apply sole_arrow_end. Qed.
Next Obligation. intro x. exact (one_map_comp f.1 g.1 x). Qed.

(** ** The Two Round Trips

    The ring comparison is the identity on elements. In the other
    direction the inclusion and its inverse are the original
    one-object functors, now with additivity evidence. *)

(** ** 两个往返

    环一侧的比较在元素上是恒等。另一侧沿用原单对象范畴的嵌入函子
    及其逆函子，并补上加性见证。 *)

#[program]
Definition ring_one_obj_iso
  : OneObjRingF ∘F RingOneObjF ≅N IdF
  := (MakeNat
        {|nt R := RingMapOfMonoidMap
            (monoid_one_obj_roundtrip_iso.1 R) {|map_bop := _|}|}
        {|nat_naturality := _|};
      λ R, (RingMapOfMonoidMap
        (monoid_one_obj_roundtrip_iso.2 R).1 {|map_bop := _|};
        (_, _))).
Next Obligation. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

#[program]
Definition one_obj_ring_iso
  : RingOneObjF ∘F OneObjRingF ≅N IdF
  := (MakeNat {|nt C := (EndMonoidInclusionF C (sole C); _)|}
        {|nat_naturality := _|};
      λ C, ((SoleEndF C; _); (_, _))).
Next Obligation. constructor. intros A B f g. reflexivity. Qed.
Next Obligation. intro x. apply sole_arrow_end. Qed.
Next Obligation.
  constructor. intros A B f g. exact (sole_arrow_add f g).
Qed.
Next Obligation. intro x. exact (sole_arrow_end (C := C) x). Qed.
Next Obligation. intro x. exact (sole_arrow_end (sole_arrow x)). Qed.

Definition ring_one_obj_equiv
  : RingCat ≃C OneObjPreadditiveCat
  := (RingOneObjF; (OneObjRingF; (ring_one_obj_iso, one_obj_ring_iso))).

(** The two comparisons obey the triangles inherited from monoids. *)

(** 两个比较满足从幺半群继承的三角恒等式。 *)

Lemma ring_one_obj_triangle (R : Ring)
  : fmap RingOneObjF (ring_one_obj_iso.1 R)
    ≈ one_obj_ring_iso.1 (RingOneObjF R).
Proof. intro x. reflexivity. Qed.

Lemma one_obj_ring_triangle
    (C : OneObjPreadditive)
  : fmap OneObjRingF (one_obj_ring_iso.1 C)
    ≈ ring_one_obj_iso.1 (OneObjRingF C).
Proof. intro x. apply sole_arrow_end. Qed.

(** Commutativity of the endomorphism ring is exactly commutativity
    of composition at the selected object. *)

(** 自同态环的交换性恰为选定对象处复合的交换性。 *)

Definition end_ring_comm {C : Cat}
    `{!HasPreadditive C} (X : C)
  : IsCommMagma (EndRing C X)
    ↔ ∀ f g : Hom X X, f ∘ g ≈ g ∘ f.
Proof.
  split.
  - intro H. exact (@comm _ _ H).
  - intro H. constructor. exact H.
Defined.
