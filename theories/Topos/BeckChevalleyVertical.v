From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Logic.Natural
  Cat.Terminal
  Cat.Pullback
  Cat.Product.Core
  Cat.Exponential.Core
  Topos.Sub
  Topos.PredicateCategory
  Topos.ForallAlong
  Topos.Exists
  Topos.QuantifierComposition
  Topos.BeckChevalley.

(** * Vertical Beck–Chevalley Pasting

    Quantifier composition connects stacked square comparisons to the
    outer comparison. The existing pullback-pasting theorem supplies the
    outer witness; the actual forward and reverse paths are retained. *)

(** * 纵向 Beck–Chevalley 拼接

    量词复合将上下方形比较连接到外方形比较。已有拉回拼接定理提供外见证，
    同时保留实际正向与反向路径。 *)

(** ** Paths with Supplied Composition Comparisons

    Only terminal, classifier and pullback choices are fixed. Six
    arbitrary predicate functors and their two composition comparisons
    determine the boundaries, independently of quantifier formulas. *)

(** ** 给定复合比较的路径

    仅固定终对象、分类子及拉回选择。六个任意谓词函子及其两个复合比较
    确定边界，不依赖量词公式。 *)

Section VerticalPaths.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}.
Context {W X Y Z P Q : C}
  {k : Hom Z Y} {u : Hom P X} {a : Hom Q W}
  {F : Fct (PredicateCat X) (PredicateCat Y)}
  {G : Fct (PredicateCat W) (PredicateCat X)}
  {FG : Fct (PredicateCat W) (PredicateCat Y)}
  {V : Fct (PredicateCat P) (PredicateCat Z)}
  {B : Fct (PredicateCat Q) (PredicateCat P)}
  {VB : Fct (PredicateCat Q) (PredicateCat Z)}
  (CF : F ∘F G ≅N FG) (CV : V ∘F B ≅N VB)
  (α : PredicateReindexF k ∘F F ≅N V ∘F PredicateReindexF u)
  (β : PredicateReindexF u ∘F G ≅N B ∘F PredicateReindexF a).

(** Expand the first composite, cross both squares, then contract the
    second composite, retaining every associator. *)

(** 展开第一个复合，穿过两个方形后收缩第二个复合，保留每个结合比较。 *)

Definition PredicateBCVerticalN
  : PredicateReindexF k ∘F FG ⇒ VB ∘F PredicateReindexF a
  := (CV.1 ∘Nr PredicateReindexF a)
      ∘Nv InvN (CompF_assoc V B (PredicateReindexF a)).1
        (CompF_assoc V B (PredicateReindexF a)).2
      ∘Nv (V ∘Nl β.1)
      ∘Nv (CompF_assoc V (PredicateReindexF u) G).1
      ∘Nv (α.1 ∘Nr G)
      ∘Nv InvN (CompF_assoc (PredicateReindexF k) F G).1
        (CompF_assoc (PredicateReindexF k) F G).2
      ∘Nv (PredicateReindexF k ∘Nl InvN CF.1 CF.2).

(** Reverse the same seven boundaries using the given inverse components. *)

(** 用给定逆分量反转同一组七个边界。 *)

Definition PredicateBCVerticalInvN
  : VB ∘F PredicateReindexF a ⇒ PredicateReindexF k ∘F FG
  := (PredicateReindexF k ∘Nl CF.1)
      ∘Nv (CompF_assoc (PredicateReindexF k) F G).1
      ∘Nv (InvN α.1 α.2 ∘Nr G)
      ∘Nv InvN (CompF_assoc V (PredicateReindexF u) G).1
        (CompF_assoc V (PredicateReindexF u) G).2
      ∘Nv (V ∘Nl InvN β.1 β.2)
      ∘Nv (CompF_assoc V B (PredicateReindexF a)).1
      ∘Nv (InvN CV.1 CV.2 ∘Nr PredicateReindexF a).

(** Store both paths in the existing natural-isomorphism interface. *)

(** 将两条路径保存在既有自然同构接口中。 *)

Definition PredicateBCVerticalIso
  : PredicateReindexF k ∘F FG ≅N VB ∘F PredicateReindexF a.
Proof.
  exists PredicateBCVerticalN. intros p.
  exists (PredicateBCVerticalInvN p). split; exact tt.
Defined.

(** General inversion computes to the stored reverse path. *)

(** 一般取逆计算为所存反向路径。 *)

Definition predicate_bc_vertical_inv_data (p : Hom W Ω)
  : InvN PredicateBCVerticalIso.1 PredicateBCVerticalIso.2 p
    = PredicateBCVerticalInvN p
  := eq_refl.

End VerticalPaths.

(** ** Quantifier Specializations

    Add the product and relative exponential choices of both quantifiers.
    Stack two supplied pullbacks, and reuse [pullback_comp] for the outer
    square. No new limit or quantifier choice is made. *)

(** ** 量词特化

    增加两种量词的积与相对指数选择。纵向拼接两个给定拉回，并复用
    [pullback_comp] 得到外方形；不作新的极限或量词选择。 *)

Section VerticalQuantifiers.
Context {C : Cat} `{HT : !HasTerminal C}
  `{HC : !HasSubObjClassifier HT} `{PB : !HasPullback C}
  `{HP : !HasProduct C} `{HX : !HasExponential HP}.
Context {W X Y Z P Q : C}
  {f : Hom X Y} {g : Hom W X} {k : Hom Z Y}
  {u : Hom P X} {v : Hom P Z} {a : Hom Q W} {b : Hom Q P}
  (H : is_pullback f k P u v) (K : is_pullback g u Q a b).

(** Retain the vertically pasted forall comparison and its reverse. *)

(** 保留纵向拼接的全称比较及其逆。 *)

Definition PredicateForallBCVerticalIso
  : PredicateReindexF k ∘F PredicateForallAlongF (f ∘ g)
    ≅N PredicateForallAlongF (v ∘ b) ∘F PredicateReindexF a
  := PredicateBCVerticalIso (PredicateForallAlongCompIso g f)
      (PredicateForallAlongCompIso b v) (PredicateForallBCIso H)
      (PredicateForallBCIso K).

(** The direct outer-square comparison agrees with the forward path. *)

(** 直接外方形比较与正向路径一致。 *)

Theorem predicate_forall_bc_vertical
  : PredicateForallBCVerticalIso.1
    ≈N (PredicateForallBCIso (pullback_comp H K)).1.
Proof. apply preorder_nat_eq. Qed.

(** The stored reverse path agrees with the direct inverse comparison. *)

(** 所存反向路径与直接逆比较一致。 *)

Theorem predicate_forall_bc_vertical_inv
  : InvN PredicateForallBCVerticalIso.1 PredicateForallBCVerticalIso.2
    ≈N InvN (PredicateForallBCIso (pullback_comp H K)).1
      (PredicateForallBCIso (pullback_comp H K)).2.
Proof. apply preorder_nat_eq. Qed.

(** Retain the vertically pasted exists comparison and its reverse. *)

(** 保留纵向拼接的存在比较及其逆。 *)

Definition PredicateExistsBCVerticalIso
  : PredicateReindexF k ∘F PredicateExistsF (f ∘ g)
    ≅N PredicateExistsF (v ∘ b) ∘F PredicateReindexF a
  := PredicateBCVerticalIso (PredicateExistsCompIso g f)
      (PredicateExistsCompIso b v) (PredicateExistsBCIso H)
      (PredicateExistsBCIso K).

(** The direct outer-square comparison agrees with the forward path. *)

(** 直接外方形比较与正向路径一致。 *)

Theorem predicate_exists_bc_vertical
  : PredicateExistsBCVerticalIso.1
    ≈N (PredicateExistsBCIso (pullback_comp H K)).1.
Proof. apply preorder_nat_eq. Qed.

(** The stored reverse path agrees with the direct inverse comparison. *)

(** 所存反向路径与直接逆比较一致。 *)

Theorem predicate_exists_bc_vertical_inv
  : InvN PredicateExistsBCVerticalIso.1 PredicateExistsBCVerticalIso.2
    ≈N InvN (PredicateExistsBCIso (pullback_comp H K)).1
      (PredicateExistsBCIso (pullback_comp H K)).2.
Proof. apply preorder_nat_eq. Qed.

End VerticalQuantifiers.
