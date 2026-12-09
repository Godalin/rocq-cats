From Cats Require Export
  Cat.Monoidal.Bifct.
From Cats Require Import
  Cat.Bicategory.Core.

Local Open Scope bicat_scope.

(** * Endomorphism Monoidal Categories

    Horizontal composition supplies the tensor of [B(X,X)]. All coherence
    is inherited from the bicategory, without a new strictness assumption.
    This construction does not require products or a terminal object in
    the hom-category. *)

(** * 自同态幺半范畴

    水平复合给出 [B(X,X)] 的张量，全部相干性继承自双范畴，不增加严格性假设，
    也不要求 Hom 范畴具有积或终对象。 *)

Section Endomorphisms.
Context (B : Bicat) (X : B).

Let T := comp1F X X X.

(** Horizontal composition tensors endomorphisms, with the right factor acting first. *)

(** 水平复合给出自同态的张量，其中右因子先作用。 *)

Global Instance Endo_HasBinoidal
  : HasBinoidal (HomCat X X)
  := BifctHasBinoidal T.

(** The derived tensor of two cells agrees with horizontal composition. *)

(** 两个胞腔的导出张量与水平复合相等。 *)

Lemma endomorphism_tensor_map {f f' g g' : Cell1 X X}
    (β : Cell2 g g') (α : Cell2 f f')
  : tensor_map β α ≈ comp2_h β α.
Proof. apply bifct_sequence. Qed.

(** The bicategory associator, organized as a natural transformation on
    triples of endomorphisms. *)

(** 将双范畴结合子组织为自同态三元组上的自然变换。 *)

Program Definition EndoAssociatorN
  : Tensor3LF T ⇒ Tensor3RF T
  :=
  {|nt '((h, g), f) := associator h g f
  |}.
Next Obligation.
  destruct X0 as [[h g] f0], Y as [[h' g'] f1],
    f as [[γ β] α]. cbn.
  exact (associator_naturality γ β α).
Qed.

(** Use the given inverse associator and pentagon on the same tensor. *)

(** 在同一张量上使用给定的逆结合子与五边形律。 *)

Global Program Instance Endo_HasTensorAssoc
  : HasTensorAssoc (HomCat X X)
  := BifctHasAssoc T (EndoAssociatorN; λ '((h, g), f), associator_iso h g f) _.
Next Obligation.
  intros W X0 Y Z. exact (bicat_pentagon W X0 Y Z).
Qed.

(** The bicategory left unitor is natural on the endohom category. *)

(** 双范畴左单位子在自同态范畴上自然。 *)

Program Definition EndoUnitorLN
  : AtLF T (𝟙₁ X) ⇒ IdF
  :=
  {|nt f := left_unitor f
  |}.
Next Obligation. exact (left_unitor_naturality f). Qed.

(** The bicategory right unitor is natural on the endohom category. *)

(** 双范畴右单位子在自同态范畴上自然。 *)

Program Definition EndoUnitorRN
  : AtRF T (𝟙₁ X) ⇒ IdF
  :=
  {|nt f := right_unitor f
  |}.
Next Obligation. exact (right_unitor_naturality f). Qed.

(** The identity cell and the two bicategory unitors supply the unit component. *)

(** 恒等胞腔与双范畴的左右单位子给出单位组件。 *)

Global Instance Endo_HasTensorUnitors
  : HasTensorUnitors (HomCat X X)
  := BifctHasUnitors T (𝟙₁ X)
    (EndoUnitorLN; λ f, left_unitor_iso f)
    (EndoUnitorRN; λ f, right_unitor_iso f).

(** The triangle is exactly the bicategory triangle. *)

(** 三角形律正是原双范畴的三角形律。 *)

Global Program Instance Endo_IsPremonoidal
  : IsPremonoidal (HomCat X X)
  := {|tensor_triangle := _|}.
Next Obligation. exact (bicat_triangle X0 Y). Qed.

(** Name the monoidal interface assembled from these components. *)

(** 为从上述组件装配出的幺半接口命名。 *)

Definition Endo_HasMonoidal
  : HasMonoidal (HomCat X X)
  := _.

(** Pack the endohom category with horizontal composition as its tensor. *)

(** 将自同态范畴打包为以水平复合为张量的幺半范畴。 *)

Definition EndoMonoidalCat
  : MonoidalCat
  := MakeMonoidalCat (HomCat X X) _ _ _ _ _.

End Endomorphisms.
