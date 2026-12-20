From Cats Require Export Cat.Functor.Core.
From Cats Require Import
  Cat.Core
  Cat.Terminal
  Cat.Product.Core
  Cat.Product.Transport
  Cat.Functor.Product.

(** * Functors Preserving Finite Products

    Preservation concerns full universal properties. The canonical comparison
    and its inverse are derived, without equality of chosen objects. The
    binary-product arguments reuse [Cat.Functor.Product], whose
    weaker interface does not require terminal preservation. *)

(** * 保持有限积的函子

    保持性使用完整泛性质；规范比较及其逆由此导出，不要求选定对象原生相等。
    二元积论证复用 [Cat.Functor.Product]，其较弱接口不要求终对象
    保持性。 *)

Local Open Scope hom_scope.
Local Open Scope cat_scope.
Local Open Scope ob_scope.

(** Terminal preservation means the chosen source terminal remains terminal. *)

(** 终对象保持性要求来源选定的终对象的像仍为终对象。 *)

Minks.Mixin PreservesTerminal {C D : Cat} (F : Fct C D)
    `{TC : !HasTerminal C}
  :=
  { fct_terminal : is_terminal (F 1) }.

(** Binary-product preservation uses only the selected source cones. *)

(** 二元积保持性只依赖来源选定的积锥。 *)

Minks.Mixin PreservesProduct {C D : Cat} (F : Fct C D)
    `{PC : !HasProduct C}
  :=
  { fct_product X Y : is_product (F X) (F Y)
      (F (X × Y)) (fmap F π1) (fmap F π2)
  }.

(** Pack both witnesses over one functor. Fixing the functor gives the
    relative interface [IsCartF]. No choices on the target are needed. *)

(** 在同一个函子上打包两份见证。固定函子得到相对接口 [IsCartF]，
    无需在目标上选定结构。 *)

Minks.Struct CartFct {C D : Cat}
    `(TC : !HasTerminal C) `(PC : !HasProduct C)
  over cartFunctor : Fct C D
  with  preservesTerminal : PreservesTerminal [C, D, cartFunctor, TC],
        preservesProduct : PreservesProduct [C, D, cartFunctor, PC]
  exports IsCartF [cartFunctor].

Arguments IsCartF {_ _ _ _} _.
Arguments IsCartF_preservesTerminal {_ _ _ _ _} _.
Arguments IsCartF_preservesProduct {_ _ _ _ _} _.
Arguments CartFctToFct {_ _ _ _} _.
Arguments CartFctToIsCartF {_ _ _ _} _.
Arguments CartFctOfIsCartF {_ _ _ _} _ {_}, {_ _ _ _} _ _.
Arguments CartFct_preservesTerminal {_ _ _ _} _.
Arguments CartFct_preservesProduct {_ _ _ _} _.
Arguments MakeCartFct {_ _ _ _} _ _ _.

(** ** Product Comparisons

    Fix binary products on each side and a functor preserving the source
    products. Its comparison, pairing and naturality need no terminal object. *)

(** ** 积比较

    固定两侧的二元积和保持来源积的函子。积比较、配对与自然性都无需终对象。 *)

Section ProductComparisons.
Context {C D : Cat} (F : Fct C D)
  `{PC : !HasProduct C} `{PD : !HasProduct D}
  `{HF : !PreservesProduct F}.

(** The image product and the chosen target product are canonically isomorphic. *)

(** 像积与目标选定积之间具有规范同构。 *)

Definition fct_product_iso (X Y : C)
  : F (X × Y) ≅ (F X × F Y)
  := preserved_product_iso F fct_product X Y.

(** The inverse comparison is the mediator of the preserved product. *)

(** 逆向比较是保持积的泛中介。 *)

Definition fct_product_inv (X Y : C)
  : Hom (F X × F Y) (F (X × Y))
  := preserved_product_inv F fct_product X Y.

(** Both projections of the inverse comparison compute. *)

(** 逆向比较的两个投影均满足计算方程。 *)

Lemma fct_product_inv_β (X Y : C)
  : (fmap F π1 ∘ fct_product_inv X Y ≈ π1) ∧
    (fmap F π2 ∘ fct_product_inv X Y ≈ π2).
Proof. apply preserved_product_inv_β. Qed.

(** Pairing is preserved through the product comparison. *)

(** 配对通过积比较得到保持。 *)

Lemma fct_pair {X Y Z : C} (f : Hom Z X) (g : Hom Z Y)
  : fmap F ⟨f, g⟩ ≈ fct_product_inv X Y ∘ ⟨fmap F f, fmap F g⟩.
Proof. apply preserved_pair. Qed.

(** The inverse comparison is natural in both factors. *)

(** 逆向比较在两个因子上自然。 *)

Lemma fct_product_inv_natural {X Y X' Y' : C}
    (f : Hom X X') (g : Hom Y Y')
  : fmap F (f × g) ∘ fct_product_inv X Y
    ≈ fct_product_inv X' Y' ∘ (fmap F f × fmap F g).
Proof. apply preserved_product_inv_natural. Qed.

End ProductComparisons.

(** Identity preserves the chosen terminal independently of products. *)

(** 恒等函子保持选定终对象，无需积。 *)

Program Definition IdF_PreservesTerminal (C : Cat) `{TC : !HasTerminal C}
  : PreservesTerminal (@IdF C)
  := {|fct_terminal := terminal_universal|}.

(** Identity preserves the chosen products independently of a terminal. *)

(** 恒等函子保持选定积，无需终对象。 *)

Program Definition IdF_PreservesProduct (C : Cat) `{PC : !HasProduct C}
  : PreservesProduct (@IdF C)
  := {|fct_product X Y := product_universal|}.

(** Both choices together give finite-product preservation. *)

(** 两项选择合在一起给出有限积保持性。 *)

Program Definition IdF_IsCartF (C : Cat)
    `{TC : !HasTerminal C} `{PC : !HasProduct C}
  : IsCartF (@IdF C)
  :=
  {|IsCartF_preservesTerminal := IdF_PreservesTerminal C
  ; IsCartF_preservesProduct := IdF_PreservesProduct C
  |}.

(** The identity functor's inverse product comparison is the identity arrow. *)

(** 恒等函子的逆向积比较等于恒等箭头。 *)

Lemma id_fct_product_inv (C : Cat) `{PC : !HasProduct C} (X Y : C)
  : fct_product_inv IdF (HF := IdF_PreservesProduct C) X Y ≈ id.
Proof.
  symmetry. apply product_pair_unique. split; apply comp_id_r.
Qed.

(** Preservation extends to any terminal object by its unique isomorphism
    with the selected one. *)

(** 由任意终对象与选定终对象间的唯一同构，得到任意终对象的保持性。 *)

Definition cartesian_preserves_terminal {C D : Cat} (F : Fct C D)
    `{TC : !HasTerminal C} `{HF : !PreservesTerminal F}
    {T : C} (HT : is_terminal T)
  : is_terminal (F T).
Proof.
  pose (i := terminal_unique terminal_universal HT).
  pose (j := fct_is_iso F i.1 i.2).
  intros X. destruct (fct_terminal X) as [h Hh].
  exists (fmap F i.1 ∘ h). split; [exact I |].
  intros k _.
  assert (H : j.1 ∘ k ≈ h) by (apply Hh; exact I).
  rewrite <- H, <- comp_assoc, (snd j.2), comp_id_l. reflexivity.
Defined.

(** Preservation of a selected product implies preservation of every
    candidate product, without equality of chosen objects. *)

(** 保持选定积蕴含保持任意候选积，不要求选定对象相等。 *)

Definition cartesian_preserves_product {C D : Cat} (F : Fct C D)
    `{PC : !HasProduct C} `{HF : !PreservesProduct F}
    {X Y P : C} {p : Hom P X} {q : Hom P Y} (HP : is_product X Y P p q)
  : is_product (F X) (F Y) (F P) (fmap F p) (fmap F q)
  := preserved_product_cone F fct_product HP.

(** ** Composition of Preservation Witnesses

    Fix two composable functors. Each component uses only the corresponding
    choices on the source and intermediate categories. *)

(** ** 保持见证的复合

    固定两个可复合函子。各组件只使用来源与中间范畴上对应的选择。 *)

Section PreservationComposition.
Context {C D E : Cat} (F : Fct C D) (G : Fct D E).

(** Terminal preservation composes. *)

(** 终对象保持性可复合。 *)

Program Definition CompF_PreservesTerminal
    `{TC : !HasTerminal C} `{TD : !HasTerminal D}
    `{HF : !PreservesTerminal F} `{HG : !PreservesTerminal G}
  : PreservesTerminal (G ∘F F)
  := {|fct_terminal := cartesian_preserves_terminal G (fct_terminal (F := F))|}.

(** Binary-product preservation composes. *)

(** 二元积保持性可复合。 *)

Program Definition CompF_PreservesProduct
    `{PC : !HasProduct C} `{PD : !HasProduct D}
    `{HF : !PreservesProduct F} `{HG : !PreservesProduct G}
  : PreservesProduct (G ∘F F)
  := {|fct_product := preserved_product_comp F G fct_product fct_product|}.

(** Assemble the two composites over the same functor. *)

(** 在同一个复合函子上组装两份保持性见证。 *)

Program Definition CompF_IsCartF
    `{TC : !HasTerminal C} `{PC : !HasProduct C}
    `{TD : !HasTerminal D} `{PD : !HasProduct D}
    `{HF : !IsCartF F} `{HG : !IsCartF G}
  : IsCartF (G ∘F F)
  :=
  {|IsCartF_preservesTerminal := CompF_PreservesTerminal
  ; IsCartF_preservesProduct := CompF_PreservesProduct
  |}.

(** Inverse product comparisons compose through the second functor. *)

(** 逆向积比较通过第二个函子复合。 *)

Lemma fct_product_inv_comp
    `{PC : !HasProduct C} `{PD : !HasProduct D} `{PE : !HasProduct E}
    `{HF : !PreservesProduct F} `{HG : !PreservesProduct G}
    (X Y : C)
  : fct_product_inv (G ∘F F) (HF := CompF_PreservesProduct) X Y
    ≈ fmap G (fct_product_inv F X Y) ∘ fct_product_inv G (F X) (F Y).
Proof. apply preserved_product_inv_comp. Qed.

End PreservationComposition.

(** ** Bundled Cartesian Functors *)

(** ** 打包的笛卡尔函子 *)

(** The bundled identity reuses the existing preservation proof. Chosen
    functors are constructed explicitly, not selected by import. *)

(** 打包的恒等函子复用已有保持性证明；选定函子显式构造，不在导入时选取。 *)

Canonical IdCartF (C : Cat)
    (TC : HasTerminal C) (PC : HasProduct C)
  : @CartFct C C TC PC
  := MakeCartFct IdF (IdF_PreservesTerminal C) (IdF_PreservesProduct C).

(** Composition needs only the chosen source structures of its two factors.
    Its preservation evidence is the existing generic composition theorem. *)

(** 复合只需要两个因子的选定来源结构，保持性证据复用已有通用复合定理。 *)

Canonical CompCartF {C D E : Cat}
    {TC : HasTerminal C} {PC : HasProduct C}
    {TD : HasTerminal D} {PD : HasProduct D}
    (G : @CartFct D E TD PD) (F : @CartFct C D TC PC)
  : @CartFct C E TC PC
  := MakeCartFct (G ∘F F)
      (CompF_PreservesTerminal F G) (CompF_PreservesProduct F G).
