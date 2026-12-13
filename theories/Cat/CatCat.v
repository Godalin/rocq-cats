From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.

(** * Categories and Functors up to Natural Isomorphism

    Morphism equivalence retains a natural isomorphism as data. Consequently,
    an isomorphism in this category is an equivalence of categories, with
    chosen quasi-inverse functors and natural isomorphisms for the two
    composites. This is a one-dimensional shadow; all natural transformations
    are retained separately by the hom-categories in [CatBicat]. *)

(** * 按自然同构比较函子的范畴之范畴

    态射相等保留自然同构数据，因而此范畴中的同构是带拟逆函子及两个复合自然同构
    的范畴等价。这是一维影子；全部自然变换另由 [CatBicat] 的 Hom 范畴保留。 *)

Definition Cat_HasCat
  : HasCat Cat
  :=
  {|CatHomSet C D :=
      {|carrier := Fct C D
      ; carrier_equiv := NatIso
      ; carrier_setoid := NatIso_Equivalence
      |}
  ; cat_id _ := IdF
  ; cat_comp _ _ _ := CompF
  ; cat_comp_proper _ _ _ := CompF_proper
  ; cat_comp_id_r _ _ := CompF_id_r
  ; cat_comp_id_l _ _ := CompF_id_l
  ; cat_comp_assoc _ _ _ _ := CompF_assoc
  |}.

(** Pack the category of categories with the chosen structure. *)

(** 用选定的结构打包范畴的范畴。 *)

Canonical CatCat
  : Cat
  := MakeCat Cat Cat_HasCat.

(** Successively larger categories of categories contain smaller ones.
    Right-associated annotations use fresh universe instances and the
    object-type coercion at each level. *)

(** 逐层增大的范畴之范畴包含较小者；右结合的类型标注在每层使用新的宇宙实例，
    并通过强制转换取得对象类型。 *)

(* Set Printing Universes. *)
Check CatCat : CatCat : CatCat : CatCat.

Notation "C '≃C' D" := (C ≅[CatCat] D)
  (at level 70, no associativity) : cat_scope.

(** ** Opposite Categories *)

(** ** 反范畴 *)

(** A category is equivalent to its double opposite. *)

(** 范畴与其双重反范畴等价。 *)

Definition op_involution (C : Cat)
  : (C^op)^op ≃C C.
Proof.
  exists FromDoubleOpF, ToDoubleOpF. split.
  - unshelve notypeclasses refine
      (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
    + exact (λ X, id).
    + intros X Y f. simpl. carw.
    + intros X. exists id. split; apply comp_id_l.
  - unshelve notypeclasses refine
      (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
    + exact (λ X, id).
    + intros X Y f. simpl. carw.
    + intros X. exists id. split; apply comp_id_l.
Defined.

(** Taking opposites is a functor on categories with natural-isomorphism
    equality. *)

(** 在以自然同构比较函子的范畴之范畴中，取反构成函子。 *)

Program Definition OpCatF
  : Fct CatCat CatCat
  := MakeFct
    {|fobj := op
    ; fmap C D F := F^opF
    ; isFct :=
        {|fmap_proper C D := @OpF_proper C D
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. apply OpF_id. Defined.
Next Obligation. apply OpF_comp. Defined.

(** The double-opposite comparison is natural in the category. Its naturality
    compares functors by natural isomorphism. *)

(** 双重取反比较在范畴变量上自然，其自然性按函子的自然同构比较。 *)

Program Definition OpInvolutionN
  : (OpCatF ∘F OpCatF) ⇒ (@IdF CatCat)
  := MakeNat {|nt C := FromDoubleOpF (C := C)|} {|nat_naturality := _|}.
Next Obligation.
  unshelve notypeclasses refine
    (MakeNat {|nt := _|} {|nat_naturality := _|}; _).
  - exact (λ X, id).
  - intros A B g. simpl. carw.
  - intros A. exists id. split; apply comp_id_l.
Defined.

(** Double opposition is naturally isomorphic to the identity on CatCat. *)

(** 在 [CatCat] 上，双重取反自然同构于恒等。 *)

Definition op_involution_nat_iso
  : (OpCatF ∘F OpCatF) ≅N (@IdF CatCat).
Proof.
  exists OpInvolutionN. intros C. exact (op_involution C).2.
Defined.

(** Repackage a functor at the common law bounds used by [CatCat], keeping
    its object and morphism maps. Pointwise laws do not identify the input
    functor's auxiliary proof universes with those common bounds. *)

(** 在 [CatCat] 使用的共同定律界上重新组装函子，保留其对象及态射映射。逐点
    定律不把原函子的辅助证明宇宙与共同大小界合并。 *)

Program Definition CatCatHom@{o h p l m n +}
    {C D : Cat@{o h p l l}} (F : Fct@{o h p l m n o h p l} C D)
  : (@Hom CatCat) C D
  := MakeFct
    {|fobj X := F X
    ; fmap X Y f := fmap F f
    ; isFct :=
        {|fmap_proper X Y f g H :=
            @fmap_proper _ _ _ _ (@isFct C D F) X Y f g H
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. exact (@fmap_id _ _ _ _ (@isFct C D F) X). Qed.
Next Obligation. exact (@fmap_comp _ _ _ _ (@isFct C D F) X Y Z f g). Qed.
