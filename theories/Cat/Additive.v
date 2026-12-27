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

(** ** Biproduct Equations

    The projections and injections form an identity matrix.
    The sum of the two coordinate endomorphisms is the identity. *)

(** ** 双积等式

    投影与注入的复合构成单位矩阵，两条坐标自态射之和为恒等态射。 *)

Definition is_biprod {C : Cat} `{!HasHomAddition C}
    {X Y P : C} (p : Hom P X) (q : Hom P Y)
    (i : Hom X P) (j : Hom Y P)
  := (p ∘ i ≈ id ∧ p ∘ j ≈ 0ₕ)
     ∧ (q ∘ i ≈ 0ₕ ∧ q ∘ j ≈ id)
     ∧ (i ∘ p +ₕ j ∘ q ≈ id).

(** Pair two arrows by summing their composites with the injections.
    The mediator computes independently of the equations. *)

(** 将两条态射分别与注入复合再相加得到配对。
    中介的计算不依赖于等式的证明。 *)

Definition biprod_is_product {C : Cat} `{!HasPreadditive C}
    {X Y P : C} {p : Hom P X} {q : Hom P Y}
    {i : Hom X P} {j : Hom Y P} (H : is_biprod p q i j)
  : is_product X Y P p q.
Proof.
  intros Z f g. exists (i ∘ f +ₕ j ∘ g).
  destruct H as [[A B] [[E G] S]]. split.
  - split; rewrite comp_add_l, <- !comp_assoc.
    + rewrite A, B, comp_id_l, hom_zero_comp. apply hom_add_zero_r.
    + rewrite E, G, comp_id_l, hom_zero_comp. apply hom_add_zero_l.
  - intros h [L R].
    rewrite <- (comp_id_l h) at 1.
    rewrite <- S, comp_add_r, !comp_assoc, L, R. reflexivity.
Defined.

(** The same equations give the coproduct in the opposite direction. *)

(** 在反范畴中应用同一组等式得到余积。 *)

Definition biprod_is_coproduct {C : Cat} `{!HasPreadditive C}
    {X Y P : C} {p : Hom P X} {q : Hom P Y}
    {i : Hom X P} {j : Hom Y P} (H : is_biprod p q i j)
  : is_coproduct X Y P i j.
Proof.
  refine (biprod_is_product (C := C^op) (i := p) (j := q) _).
  destruct H as [[A B] [[E G] S]].
  exact ((A, E), ((B, G), S)).
Defined.

(** ** Zero Objects and Binary Biproducts

    In a preadditive category the identity of a terminal object
    is zero. Independently, binary products admit injections
    obtained by filling the other coordinate with zero. *)

(** ** 零对象与二元双积

    在预加范畴中，终对象的恒等态射为零。
    对于二元积，在另一个坐标填零即可构造注入，无需终对象。 *)

Lemma terminal_id_zero {C : Cat} `{!HasHomAddition C}
    {T : C} (H : is_terminal T)
  : id[T] ≈ 0ₕ.
Proof.
  transitivity (H T).1.
  - apply (H T).2. exact I.
  - symmetry. apply (H T).2. exact I.
Qed.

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
  rewrite <- (@comp_id_r C T X f), (terminal_id_zero H).
  apply comp_hom_zero.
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

(** The chosen product satisfies all five biproduct equations. *)

(** 选定的积满足双积的全部五条等式。 *)

Lemma product_is_biprod
  : is_biprod π1[X,Y] π2[X,Y] biprod_inl biprod_inr.
Proof.
  repeat split.
  - apply product_β1.
  - apply product_β1.
  - apply product_β2.
  - apply product_β2.
  - apply biprod_decomp.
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
  : is_coproduct X Y (X × Y) biprod_inl biprod_inr
  := biprod_is_coproduct product_is_biprod.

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
