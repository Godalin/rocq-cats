From Cats Require Import
  STLC.TermEmbedding
  STLC.TermPresheaf
  STLC.TypeCategory
  STLC.Category
  Cat.Core
  Cat.Natural
  Cat.Induced
  Cat.Functor.Core
  Cat.Functor.FullyFaithful.
From Cats.Set.Category Require Import Core.

(** * Reflecting Given Term Isomorphisms into Syntax *)

(** * 将给定项同构反射到语法 *)

(** ** The existing indexed-image inverse on isomorphisms

    Use the accepted representation and its actual Type-valued fullness
    witness. The general inverse functor and isomorphism preservation
    supply the data and inverse laws below. No source hom-set, object
    representative outside the image, or semantic model is changed. *)

(** ** 已有索引像逆在同构上的作用

    使用已接收表示及其实际 Type 值满性见证。通用逆函子与同构保持给出下方
    数据及逆律。不改变源 Hom、像外对象代表或语义模型。 *)

Section TermIsoReflection.
Universes b e l.
Context {B : Type@{b}}.
Let C := CtxCat@{b e l} B.
Let T := TyCat@{b e l} B.
Let N := FctCat (C^op) SetCat@{b e _ l}.
Let P (A : Ty B) : Fct (C^op) SetCat@{b e _ l} := TmSubstitutionPsh A.
Let F : Fct T N := TermSyntaxF.
Let H : is_fully_faithful F := term_syntax_fully_faithful.
Let I := FullyFaithfulInverseF F H.

(** Reflect a given natural isomorphism with the exact generic preimages
    of its forward and supplied inverse transformations. *)

(** 用正向及所给逆自然变换的确切通用原像反射给定自然同构。 *)

Definition TermSyntaxIsoOfNat (A U : Ty B) (α : P A ≅N P U) : A ≅[T] U.
Proof.
  exists (@fmap _ _ I A U α.1).
  exact (@fct_is_iso (InducedCat T F) T I A U α.1 (nat_iso_is_iso α.1 α.2)).
Defined.

(** Image an existing syntax isomorphism, retaining its specified inverse. *)

(** 映射已有语法同构，保留其指定逆。 *)

Definition TermSyntaxIsoImage (A U : Ty B) (σ : A ≅[T] U) : P A ≅N P U
  := (fmap F σ.1; is_iso_nat_iso (fmap F σ.1) (fct_is_iso F σ.1 σ.2)).

(** Image after reflection recovers the original forward natural map by
    the already proved generic image/preimage path. *)

(** 反射后映射由已证明通用像/原像路径恢复原正向自然映射。 *)

Lemma term_iso_image_forward (A U : Ty B) (α : P A ≅N P U)
  : (TermSyntaxIsoImage A U (TermSyntaxIsoOfNat A U α)).1 ≈N α.1.
Proof. exact (fully_faithful_image_preimage F H α.1). Qed.

(** The inverse image path also retains the given inverse, not a default
    or equality between the isomorphism records. *)

(** 逆的像路径也保留所给逆，而非默认值或同构记录之间的相等。 *)

Lemma term_iso_image_inverse (A U : Ty B) (α : P A ≅N P U)
  : InvN (TermSyntaxIsoImage A U (TermSyntaxIsoOfNat A U α)).1
      (TermSyntaxIsoImage A U (TermSyntaxIsoOfNat A U α)).2 ≈N InvN α.1 α.2.
Proof.
  transitivity (fmap F (TermSyntaxIsoOfNat A U α).2.1).
  - intros Γ. reflexivity.
  - exact (fully_faithful_image_preimage F H (InvN α.1 α.2)).
Qed.

(** Reflection after imaging recovers the actual forward substitution in
    specified source equality. *)

(** 映射后反射按指定源相等恢复实际正向代换。 *)

Lemma term_iso_reflect_forward (A U : Ty B) (σ : A ≅[T] U)
  : (TermSyntaxIsoOfNat A U (TermSyntaxIsoImage A U σ)).1 ≈ σ.1.
Proof. exact (fully_faithful_preimage_image F H σ.1). Qed.

(** The source inverse path uses only pointwise equality of the given
    inverse components before the existing preimage/image law. *)

(** 源逆路径先仅使用所给逆分量的逐点相等，再使用已有原像/像律。 *)

Lemma term_iso_reflect_inverse (A U : Ty B) (σ : A ≅[T] U)
  : (TermSyntaxIsoOfNat A U (TermSyntaxIsoImage A U σ)).2.1 ≈ σ.2.1.
Proof.
  transitivity (fully_faithful_preimage F H (fmap F σ.2.1)).
  - apply fully_faithful_preimage_proper. intros Γ. reflexivity.
  - exact (fully_faithful_preimage_image F H σ.2.1).
Qed.

End TermIsoReflection.
