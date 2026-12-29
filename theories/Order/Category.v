From Cats Require Export
  Order.Core
  Cat.Preorder.
From Cats.Set Require Import
  Subset.
From Cats Require Import
  Cat.CatCat
  Cat.Induced
  Cat.Logic.Natural.

Local Open Scope order_scope.

(** * Orders as Categories and as Objects

    The thin category of one preorder remembers every comparison as an
    arrow. The category of preorders instead has respectful monotone maps
    as arrows, with pointwise equality in the target setoid. *)

(** * 序作为范畴与作为对象

    一个预序对应的薄范畴以每个比较见证为箭头。预序范畴则以保相等的单调
    映射为箭头，使用目标广集中的逐点相等。 *)

(** The flexible version shares the ambient Hom equality
    bound with categories that need not be thin. *)

(** 可调版本与任意范畴共用态射相等的宇宙界。 *)

Definition OrderCatAt (P : Preorder)
  : Cat
  := PreorderThinCatAt (@leq P _).

Definition OrderCat (P : Preorder) : Cat
  := PreorderThinCat (@leq P _).

(** Two objects are isomorphic exactly when they compare both ways. *)

(** 两个对象同构当且仅当它们双向可比。 *)

Definition order_iso {P : Preorder} (x y : P)
  : x ≅[OrderCat P] y ↔ (x ≤ y ∧ y ≤ x).
Proof.
  split.
  - intros [h [k _]]. exact (h,k).
  - intros [h k]. exists h, k. split; exact tt.
Defined.

(** Antisymmetry identifies isomorphic objects up to specified equality. *)

(** 反对称性将同构对象识别到指定相等。 *)

Definition poset_iso {P : Poset} (x y : P)
  : x ≅[OrderCat P] y ↔ x ≈S y.
Proof.
  split.
  - intro i. exact (snd (poset_equiv x y) (fst (order_iso x y) i)).
  - intro E. exact (snd (order_iso x y) (fst (poset_equiv x y) E)).
Defined.

(** Arrow maps and monotonicity witnesses recover each other directly. *)

(** 态射映射与单调性见证可以直接互相恢复。 *)

Definition MonotoneF {P Q : Preorder} {f : P → Q}
    (H : is_monotone P Q f)
  : Fct (OrderCat P) (OrderCat Q)
  := PreorderF f H.

Definition fct_monotone {P Q : Preorder}
    (F : Fct (OrderCat P) (OrderCat Q))
  : is_monotone P Q F
  := λ x y h, fmap F h.

(** ** Subposets

    Restrict the order without comparing membership witnesses. *)

(** ** 子偏序

    限制原来的序，不比较隶属见证。 *)

Definition SubsetPoset (P : Poset) (U : P → Type)
  : Poset.
Proof.
  unshelve refine (MakePoset (SubsetS P U)
    {|leq (x y : SubsetS P U)
      := @leq P (Poset_hasOrder P) x.1 y.1|} _ _).
  - constructor.
    + intros x y e. exact (leq_of_equiv (S := P) x.1 y.1 e).
    + intros x y z h k. exact (leq_trans (S := P) x.1 y.1 z.1 h k).
  - constructor. intros x y h k.
    exact (leq_antisym (S := P) x.1 y.1 h k).
Defined.

(** ** The Category of Preorders

    Keep the equality witness of a respectful function separate from
    its monotonicity witness. Only the underlying values enter equality. *)

(** ** 预序范畴

    分开保存函数的保相等见证和单调性见证。映射的相等只比较底层取值。 *)

Global Instance is_monotone_proper (P Q : Preorder)
  : Proper (carrier_equiv (P →S Q) ==> iffT)
      (λ f : P →r Q, is_monotone P Q f).
Proof.
  intros f g E. split; intros H x y h.
  - rewrite <- (E x), <- (E y). exact (H x y h).
  - rewrite (E x), (E y). exact (H x y h).
Qed.

Definition MonotoneMapS (P Q : Preorder) : SetC
  := SubsetS (P →S Q) (λ f, is_monotone P Q f).

Definition monotone_id (P : Preorder) : MonotoneMapS P P
  := (id_resp; λ x y h, h).

Definition monotone_comp {P Q R : Preorder}
    (g : MonotoneMapS Q R) (f : MonotoneMapS P Q)
  : MonotoneMapS P R
  := (g.1 ∘r f.1; λ x y h, g.2 _ _ (f.2 x y h)).

Program Definition PreorderCat : Cat
  := MakeCat Preorder
    {|CatHomSet := MonotoneMapS
    ; cat_id := monotone_id
    ; cat_comp _ _ _ := monotone_comp
    |}.
Next Obligation.
  intros g g' Eg f f' Ef.
  exact (comp_resp_proper g.1 g'.1 Eg f.1 f'.1 Ef).
Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

(** Posets inherit the same maps and their pointwise equality. *)

(** 偏序沿用相同的映射及逐点相等。 *)

Definition PosetCat : Cat
  := @InducedCat PreorderCat Poset PosetToPreorder.

Definition PosetForgetF : Fct PosetCat PreorderCat
  := @InducedInclusionF PreorderCat Poset PosetToPreorder.

Definition poset_forget_fully_faithful
  : is_fully_faithful PosetForgetF
  := @induced_inclusion_fully_faithful
       PreorderCat Poset PosetToPreorder.

(** ** Recovering Maps into Posets

    For a poset target every functor of thin categories gives a
    respectful map. Natural isomorphism then detects exactly the
    pointwise equality of these maps. *)

(** ** 恢复到偏序的映射

    当目标为偏序时，薄范畴间的每个函子都给出保相等映射。自然同构恰好
    刻画这些映射的逐点相等。 *)

Section MapsIntoPosets.
Context {P : Preorder} {Q : Poset}.

Definition order_map_of_fct (F : Fct (OrderCat P) (OrderCat Q))
  : MonotoneMapS P Q
  := (monotone_resp (fct_monotone F); fct_monotone F).

Definition order_map_iso (F G : Fct (OrderCat P) (OrderCat Q))
  : F ≅N G ↔ order_map_of_fct F ≈S order_map_of_fct G.
Proof.
  split.
  - intros i x. apply leq_antisym.
    + exact (i.1 x).
    + exact (InvN i.1 i.2 x).
  - intro E. exact (PreorderNatIso F G
      (λ x, fst (poset_equiv (F x) (G x)) (E x))).
Defined.

(** The two round trips compare maps pointwise and functors naturally. *)

(** 两个往返分别按逐点相等和自然同构比较。 *)

Lemma order_map_roundtrip (f : MonotoneMapS P Q)
  : order_map_of_fct (MonotoneF f.2) ≈S f.
Proof. intro x. reflexivity. Qed.

Definition order_fct_roundtrip (F : Fct (OrderCat P) (OrderCat Q))
  : MonotoneF (order_map_of_fct F).2 ≅N F.
Proof.
  apply (snd (order_map_iso _ _)). intro x. reflexivity.
Defined.

End MapsIntoPosets.

(** ** Posets Embed Fully Faithfully into Categories

    Viewed in [CatCat], the comparison uses natural isomorphism for
    equality of functors. Fullness recovers the actual action on arrows
    via [order_map_of_fct]. *)

(** ** 偏序到范畴的完全忠实嵌入

    在 [CatCat] 中，函子按自然同构比较。满性通过 [order_map_of_fct]
    恢复原函子对箭头的作用。 *)

Program Definition PosetCatF : Fct PosetCat CatCat
  := MakeFct
    {|fobj P := OrderCat P
    ; fmap _ _ f := MonotoneF f.2
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation.
  intros f g E.
  exact (snd (order_map_iso (MonotoneF f.2) (MonotoneF g.2)) E).
Defined.
Next Obligation.
  apply (snd (order_map_iso _ _)). intro x. reflexivity.
Defined.
Next Obligation.
  apply (snd (order_map_iso _ _)). intro x. reflexivity.
Defined.

Definition poset_cat_fully_faithful : is_fully_faithful PosetCatF.
Proof.
  split.
  - intros P Q F. exists (order_map_of_fct F).
    exact (order_fct_roundtrip F).
  - intros P Q f g E.
    exact (fst (order_map_iso (MonotoneF f.2) (MonotoneF g.2)) E).
Defined.
