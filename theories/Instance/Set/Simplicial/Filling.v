From Cats Require Export
  Instance.Set.Simplicial.Coskeletal
  Instance.Set.Sieve.Filling.
From Cats Require Import
  Cat.Functor.FiniteProducts
  Instance.Set.Product.

Local Open Scope nat_scope.

(** * Stability of Kan and Coskeletal Filling

    The general sieve-fiber constructions apply to horns and boundaries
    without rebuilding their matching or uniqueness arguments. All model
    choices below are supplied explicitly. Retractions use specified natural
    equality, and natural isomorphisms provide particular retractions. *)

(** * Kan 与余骨架填充的稳定性

    一般筛纤维构造适用于 horn 及边界，无须重做匹配或唯一性论证。下文的模型
    选择均显式给定。收缩使用指定自然相等，自然同构提供特定收缩。 *)

(** Transfer the selected filler of one horn along a natural retraction. *)

(** 沿自然收缩传递一个 horn 的选定填充。 *)

Program Definition retract_HasHornFillers@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}}
    (r : X ⇒ Y) (s : Y ⇒ X) (R : (r ∘Nv s) ≈N IdN)
    {n : nat} {i : Ordinal n} (H : HasHornFillers X n i)
  : HasHornFillers Y n i
  :=
  {|horn_fill h := sieve_filler_retract (HornSieve n i) r s R h
      (@horn_fill X n i H (s ∘Nv h))
  |}.

(** The positive-dimensional family is transported one chosen horn at a
    time. No respectful or functorial choice is imposed on that family. *)

(** 正维族逐个运输选定 horn，不对该族要求保相等或函子性选择。 *)

Program Definition retract_HasKanFillers@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}}
    (r : X ⇒ Y) (s : Y ⇒ X) (R : (r ∘Nv s) ≈N IdN)
    (H : HasKanFillers X)
  : HasKanFillers Y
  :=
  {|hasHornFillers n i := retract_HasHornFillers r s R
      (@hasHornFillers X H n i)
  |}.

(** The same retraction preserves every unique boundary fiber above k. *)

(** 同一收缩保持高于 k 的每个唯一边界纤维。 *)

Program Definition retract_IsCoskeletal@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}}
    (r : X ⇒ Y) (s : Y ⇒ X) (R : (r ∘Nv s) ≈N IdN)
    {k : nat} (H : IsCoskeletal X k)
  : IsCoskeletal Y k
  :=
  {|coskeletal_boundary_universal n b :=
      sieve_unique_filler_retract (BoundarySieve (S (k + n))) r s R
        (@coskeletal_boundary_universal X k H n) b
  |}.

(** Pair independently selected fillers of the two projected horn maps. *)

(** 配对两条投影 horn 映射各自独立选取的填充。 *)

Program Definition product_HasHornFillers@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}}
    {n : nat} {i : Ordinal n}
    (HX : HasHornFillers X n i) (HY : HasHornFillers Y n i)
  : HasHornFillers (@PointwiseProductF _ _ SetCat_HasProduct X Y) n i
  :=
  {|horn_fill h := sieve_filler_pair (HornSieve n i) h
      (@horn_fill X n i HX (PointwiseFstN (Δ^op) SetCat X Y ∘Nv h))
      (@horn_fill Y n i HY (PointwiseSndN (Δ^op) SetCat X Y ∘Nv h))
  |}.

(** Pointwise products of selected Kan models have selected Kan fillers. *)

(** 选定 Kan 模型的点态积具有选定 Kan 填充。 *)

Program Definition product_HasKanFillers@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}}
    (HX : HasKanFillers X) (HY : HasKanFillers Y)
  : HasKanFillers (@PointwiseProductF _ _ SetCat_HasProduct X Y)
  :=
  {|hasHornFillers n i := product_HasHornFillers
      (@hasHornFillers X HX n i) (@hasHornFillers Y HY n i)
  |}.

(** Unique filling in both factors gives unique filling in their product,
    using the same cutoff and the same chosen pointwise product. *)

(** 两个因子的唯一填充给出其积的唯一填充，使用同一截断维数及同一选定点态积。 *)

Program Definition product_IsCoskeletal@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}} {k : nat}
    (HX : IsCoskeletal X k) (HY : IsCoskeletal Y k)
  : IsCoskeletal (@PointwiseProductF _ _ SetCat_HasProduct X Y) k
  :=
  {|coskeletal_boundary_universal n b :=
      sieve_unique_filler_pair (BoundarySieve (S (k + n)))
        (@coskeletal_boundary_universal X k HX n)
        (@coskeletal_boundary_universal Y k HY n) b
  |}.

(** Natural isomorphisms supply the retraction and its chosen inverse. *)

(** 自然同构提供收缩及其选定逆。 *)

Definition nat_iso_HasKanFillers@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}}
    (e : X ≅N Y) (H : HasKanFillers X)
  : HasKanFillers Y
  := retract_HasKanFillers e.1 (nat_iso_is_iso e.1 e.2).1
      (snd (nat_iso_is_iso e.1 e.2).2) H.

(** The unique-boundary property is likewise invariant under natural
    isomorphism, without equality of the supplied choice records. *)

(** 唯一边界性质同样在自然同构下不变，不要求给定选择记录的相等。 *)

Definition nat_iso_IsCoskeletal@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}} {k : nat}
    (e : X ≅N Y) (H : IsCoskeletal X k)
  : IsCoskeletal Y k
  := retract_IsCoskeletal e.1 (nat_iso_is_iso e.1 e.2).1
      (snd (nat_iso_is_iso e.1 e.2).2) H.

(** Any two coskeletal choices give equal fillers for the same boundary.
    This compares all identity/composition routes of the preceding unique
    transports without identifying their choices or proof records. *)

(** 任意两份余骨架选择对同一边界给出相等填充。因而可比较前述唯一运输的
    恒等／复合路径，无须识别其选择或证明记录。 *)

Lemma coskeletal_fill_choices@{u p +}
    {X : Fct (Δ^op) SetCat@{u p _ _ _ _ _}} {k : nat}
    (H K : IsCoskeletal X k) (n : nat) (b : BoundaryS X (S (k + n)))
  : @coskeletal_fill_resp X k H n b ≈S @coskeletal_fill_resp X k K n b.
Proof.
  apply (that (@coskeletal_boundary_universal X k K n b).2).
  exact (@coskeletal_fill_β X k H n b).
Qed.

(** Natural isomorphism transports selected Kan structures in both
    directions. This is a pair of constructions, not equality of choices. *)

(** 自然同构双向运输选定 Kan 结构。这是一对构造，不是选择的相等。 *)

Definition nat_iso_kan_iff@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}} (e : X ≅N Y)
  : HasKanFillers X ↔ HasKanFillers Y
  := (nat_iso_HasKanFillers e,
      retract_HasKanFillers (nat_iso_is_iso e.1 e.2).1 e.1
        (fst (nat_iso_is_iso e.1 e.2).2)).

(** The same two directions preserve the chosen coskeletal cutoff. *)

(** 相同的两个方向保持选定余骨架截断维数。 *)

Definition nat_iso_coskeletal_iff@{u p +}
    {X Y : Fct (Δ^op) SetCat@{u p _ _ _ _ _}} (e : X ≅N Y) (k : nat)
  : IsCoskeletal X k ↔ IsCoskeletal Y k
  := (nat_iso_IsCoskeletal e,
      retract_IsCoskeletal (nat_iso_is_iso e.1 e.2).1 e.1
        (fst (nat_iso_is_iso e.1 e.2).2)).
