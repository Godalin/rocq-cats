From Cats Require Export
  Cat.Computational.Arrow.Pairing
  Cat.Computational.Arrow.Symmetric.
From Cats Require Import
  Cat.Isomorphism.

Local Open Scope computation_scope.
Local Open Scope monoidal_scope.

(** * Interchange and Fanout

    Fix an Arrow over cartesian values. Interchange on separate inputs is
    equivalent to exchanging two computations on one shared input. Only
    the ordinary input is copied. *)

(** * 交换律与扇出

    固定笛卡尔值范畴上的 Arrow。分开输入时的张量交换律等价于共享输入时
    两个计算的交换性。这里只复制普通输入。 *)

Section Interchange.
Context {C K : Cat} `{HC : !HasCart C}
  (A : @Arrow C K CartCat_HasMonoidal).

(** Precomposing each branch with a pure map factors through a single
    pure pairing, without changing the effect order. *)

(** 两支分别预合成纯映射可归结为一次纯配对，效应次序不变。 *)

Lemma arrow_fanout_arr_pre {W X X' Y Y' : C}
    (f : Hom (A X) (A X')) (g : Hom (A Y) (A Y'))
    (p : Hom W X) (q : Hom W Y)
  : (f ∘ arr[A; p]) &&&[A] (g ∘ arr[A; q])
    ≈ (f ***[A] g) ∘ arr[A; ⟨p, q⟩].
Proof.
  unfold arrow_fanout.
  rewrite <- arrow_split_pre, comp_assoc, <- fmap_comp,
    product_comp_l, !comp_id_r. reflexivity.
Qed.

(** Swapping both ends of a split reverses its execution order. This
    follows from separate naturality alone. *)

(** 在 split 两端交换因子得到反向执行次序。此式只需分别自然性。 *)

Lemma arrow_split_exchange {X X' Y Y' : C}
    (f : Hom (A X) (A X')) (g : Hom (A Y) (A Y'))
  : arr[A; σₚ[X'; Y']] ∘ (first[A; f; Y'] ∘ second[A; g; X])
    ≈ (g ***[A] f) ∘ arr[A; σₚ[X; Y]].
Proof.
  exact (comp_square _ _ _ _ _ _ _
    (@tensor_sym_natural_r _ _ (ArrowHasTensorSym A) Y Y' X g)
    (@tensor_sym_natural_l _ _ (ArrowHasTensorSym A) X X' Y' f)).
Qed.

(** If fanout commutes, feed it the two projections of a product and
    cancel the pure exchange on the results. *)

(** 若扇出可交换，给它传入积的两个投影，再消去结果上的纯交换。 *)

Program Definition Arrow_IsMagmoidal
    (H : ∀ {W X Y : C} (f : Hom (A W) (A X)) (g : Hom (A W) (A Y)),
      arr[A; σₚ[X; Y]] ∘ (f &&&[A] g) ≈ g &&&[A] f)
  : @IsMagmoidal _ (ArrowHasBinoidal A)
  := {|tensor_interchange := _|}.
Next Obligation.
  change (Hom (A X) (A X')) in f. change (Hom (A Y) (A Y')) in g.
  pose proof (H _ _ _ (f ∘ arr[A; π1[X,Y]]) (g ∘ arr[A; π2[X,Y]])) as E.
  rewrite !arrow_fanout_arr_pre, product_pair_η, fmap_id, comp_id_r in E.
  apply (iso_cancel_l (@TensorSymIso _ _ (ArrowHasTensorSym A) X' Y')).
  etransitivity; [exact (arrow_split_exchange f g) | symmetry; exact E].
Qed.

Context `{H : !@IsMagmoidal _ (ArrowHasBinoidal A)}.

(** With interchange, splitting respects exchange of the two inputs. *)

(** 有了张量交换律，split 保持两个输入的交换。 *)

Lemma arrow_split_comm {X X' Y Y' : C}
    (f : Hom (A X) (A X')) (g : Hom (A Y) (A Y'))
  : arr[A; σₚ[X'; Y']] ∘ (f ***[A] g)
    ≈ (g ***[A] f) ∘ arr[A; σₚ[X; Y]].
Proof.
  etransitivity; [| exact (arrow_split_exchange f g)].
  apply comp_proper; [reflexivity |].
  symmetry. exact (@tensor_interchange _ _ H X X' Y Y' f g).
Qed.

(** The diagonal is fixed by exchange, so the same law holds for fanout. *)

(** 对角映射在交换下不变，故扇出也满足相同的定律。 *)

Lemma arrow_fanout_comm {W X Y : C}
    (f : Hom (A W) (A X)) (g : Hom (A W) (A Y))
  : arr[A; σₚ[X; Y]] ∘ (f &&&[A] g) ≈ g &&&[A] f.
Proof.
  unfold arrow_fanout.
  rewrite <- comp_assoc, arrow_split_comm, comp_assoc, <- fmap_comp.
  apply comp_proper; [reflexivity |]. apply fmap_proper.
  change (⟨π2, π1⟩ ∘ ⟨id[W], id[W]⟩ ≈ ⟨id, id⟩).
  rewrite product_comp_r, product_β1, product_β2. reflexivity.
Qed.

(** Promote the chosen premonoidal category without changing the actions. *)

(** 保持选定的张量作用，将预幺半范畴提升为幺半范畴。 *)

Definition ArrowSymMonoidal
  : SymMonoidalCat
  := SymMonoidalCatOfSymPremonoidalCat (ArrowSymPremonoidal A) H.

End Interchange.
