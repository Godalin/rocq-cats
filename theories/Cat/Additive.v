From Cats Require Export
  Cat.Preadditive
  Cat.Cartesian.Core
  Cat.Zero
  Cat.Product.Core
  Cat.Coproduct.Core.

(** * Additive Categories

    Choose a terminal object and binary products on the same
    category that carries the preadditive structure. Bilinearity
    makes the terminal object a zero object and the products
    biproducts, so these require no additional data. *)

(** * 加性范畴

    在同一个预加范畴上选定终对象和二元积。由复合的双线性，
    终对象是零对象，二元积是双积，无需额外指定这些数据。 *)

Minks.Struct AdditiveCat
  extends PreadditiveCat, CartCat
  exports HasAdditive [category].

(** ** Zero Objects and Binary Biproducts

    In a preadditive category the identity of a terminal object
    is zero. Independently, binary products admit injections
    obtained by filling the other coordinate with zero. *)

(** ** 零对象与二元双积

    在预加范畴中，终对象的恒等态射为零。
    对于二元积，在另一个坐标填零即可构造注入，无需终对象。 *)

Section AdditiveLimits.
Context {C : Cat} `{!HasPreadditive C}.

(** The two constructions of a zero arrow agree. *)

(** 加法零元与经过零对象的零态射一致。 *)

Lemma hom_zero_arrow {X Y : C} `{!HasZeroObj C}
  : @hom_zero C _ X Y ≈ zero_arrow.
Proof.
  transitivity (@hom_zero C _ ZeroObj Y ∘ @hom_zero C _ X ZeroObj).
  - symmetry. apply comp_hom_zero.
  - apply zero_arrow_factor. exact (fst zero_obj_universal).
Qed.

(** The identity on [T] is zero, so every arrow out of [T]
    vanishes by the right identity law. *)

(** [T] 上的恒等态射为零，由右单位律可知从 [T] 出发的态射均为零。 *)

Definition terminal_zero {T : C} (H : is_terminal T)
  : is_zero_obj T.
Proof.
  split; [| exact H].
  intro X. exists (@hom_zero C _ T X).
  split; [exact I |]. intros f _.
  change ((f : @Hom C T X) ≈ 0ₕ).
  assert (E : id[T] ≈ 0ₕ).
  { transitivity (H T).1.
    - apply (H T).2. exact I.
    - symmetry. apply (H T).2. exact I. }
  rewrite <- (@comp_id_r C T X f), E. apply comp_hom_zero.
Defined.

Definition Preadditive_HasZeroObj `{!HasTerminal C}
  : HasZeroObj C
  := Build_HasZeroObj C Term (terminal_zero terminal_universal).

Context `{!HasProduct C} {X Y : C}.

Definition biprod_inl
  : Hom X (X × Y)
  := ⟨id,0ₕ⟩.

Definition biprod_inr
  : Hom Y (X × Y)
  := ⟨0ₕ,id⟩.

(** The two coordinate projections followed by their injections
    sum to the identity. *)

(** 两个坐标分别投影再注入，所得态射之和是恒等态射。 *)

Lemma biprod_decomp
  : biprod_inl ∘ π1 +ₕ biprod_inr ∘ π2 ≈ id[X × Y].
Proof.
  unfold biprod_inl, biprod_inr.
  transitivity ⟨π1[X,Y],π2[X,Y]⟩.
  - apply product_pair_unique. split.
    + rewrite comp_add_l, !product_comp_β1.
      rewrite comp_id_l, hom_zero_comp.
      apply hom_add_zero_r.
    + rewrite comp_add_l, !product_comp_β2.
      rewrite comp_id_l, hom_zero_comp.
      apply hom_add_zero_l.
  - symmetry. apply product_pair_unique.
    split; apply comp_id_r.
Qed.

(** Restriction to the two summands determines an outgoing map. *)

(** 两个直和分量上的限制唯一确定从双积出发的态射。 *)

Lemma biprod_ext {Z : C} (f g : Hom (X × Y) Z)
    (L : f ∘ biprod_inl ≈ g ∘ biprod_inl)
    (R : f ∘ biprod_inr ≈ g ∘ biprod_inr)
  : f ≈ g.
Proof.
  rewrite <- (comp_id_r f), <- (comp_id_r g).
  rewrite <- biprod_decomp, !comp_add_l, <- !comp_assoc.
  rewrite L, R. reflexivity.
Qed.

(** Sum the two maps after precomposition with the projections. *)

(** 两条态射分别预合成相应投影后相加，即得余配对。 *)

Definition biprod_copair {Z : C} (f : Hom X Z) (g : Hom Y Z)
  : Hom (X × Y) Z
  := f ∘ π1 +ₕ g ∘ π2.

Lemma biprod_copair_l {Z : C} (f : Hom X Z) (g : Hom Y Z)
  : biprod_copair f g ∘ biprod_inl ≈ f.
Proof.
  unfold biprod_copair, biprod_inl.
  rewrite comp_add_r, !comp_assoc, product_β1, product_β2.
  rewrite comp_id_r, comp_hom_zero. apply hom_add_zero_r.
Qed.

Lemma biprod_copair_r {Z : C} (f : Hom X Z) (g : Hom Y Z)
  : biprod_copair f g ∘ biprod_inr ≈ g.
Proof.
  unfold biprod_copair, biprod_inr.
  rewrite comp_add_r, !comp_assoc, product_β1, product_β2.
  rewrite comp_id_r, comp_hom_zero. apply hom_add_zero_l.
Qed.

(** The same object with these injections is a coproduct. *)

(** 同一个对象配上这两个注入就给出了余积。 *)

Definition biprod_coproduct
  : is_coproduct X Y (X × Y) biprod_inl biprod_inr.
Proof.
  intros Z f g. exists (biprod_copair f g).
  split.
  - split; [apply biprod_copair_l | apply biprod_copair_r].
  - intros h [L R]. apply biprod_ext.
    + rewrite biprod_copair_l. exact L.
    + rewrite biprod_copair_r. exact R.
Defined.

End AdditiveLimits.

(** Choose the original product as the opposite product. *)

(** 选取原来的积作为反范畴中的积。 *)

Definition Preadditive_HasCoproduct {C : Cat}
    `{!HasPreadditive C} `{!HasProduct C}
  : HasCoproduct C
  :=
  {|hasOpProduct :=
    @Build_HasProduct (C^op) (@Prod C _)
      (@biprod_inl C _ _) (@biprod_inr C _ _)
      (@biprod_coproduct C _ _)
  |}.

#[global]
Instance AdditiveCat_HasZeroObj (C : AdditiveCat)
  : HasZeroObj C
  := Preadditive_HasZeroObj.

#[global]
Instance AdditiveCat_HasCoproduct (C : AdditiveCat)
  : HasCoproduct C
  := Preadditive_HasCoproduct.
