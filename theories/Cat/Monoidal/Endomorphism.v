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

(** ** Endomorphisms in a Semibicategory

    The composition bifunctor and pentagon suffice for a semigroupal
    structure on each endomorphism category. *)

(** ** 半双范畴中的自同态

    复合双函子与五边形律足以在各自同态范畴上给出半群性张量结构。 *)

Section SemigroupalEndomorphisms.
Context (B : Semibicat) (X : B).

Let T := comp1F X X X.

(** In horizontal composition the right factor acts first. *)

(** 水平复合给出自同态的张量，其中右因子先作用。 *)

Global Instance Endo_HasBinoidal
  : HasBinoidal (HomCat X X)
  := Bifct_HasBinoidal T.

(** The derived tensor of two cells agrees with horizontal composition. *)

(** 两个胞腔的导出张量与水平复合相等。 *)

Lemma endomorphism_tensor_map {f f' g g' : X →₁ X}
    (β : g ⇒₂ g') (α : f ⇒₂ f')
  : tensor_map β α ≈ comp2_h β α.
Proof. apply bifct_sequence. Qed.

(** The bicategory associator, organized as a natural transformation on
    triples of endomorphisms. *)

(** 将双范畴结合子组织为自同态三元组上的自然变换。 *)

Program Definition EndoAssociatorN
  : Tensor3LF T ⇒ Tensor3RF T
  := MakeNat {|nt '((h, g), f) := associator h g f|} {|nat_naturality := _|}.
Next Obligation.
  destruct X0 as [[h g] f0], Y as [[h' g'] f1],
    f as [[γ β] α]. cbn.
  exact (associator_naturality γ β α).
Qed.

(** Use the given inverse associator and pentagon on the same tensor. *)

(** 在同一张量上使用给定的逆结合子与五边形律。 *)

Global Program Instance Endo_HasTensorAssoc
  : HasTensorAssoc (HomCat X X)
  := Bifct_HasTensorAssoc T
    (EndoAssociatorN; λ '((h, g), f), associator_iso h g f) _.
Next Obligation.
  intros W X0 Y Z. exact (bicat_pentagon W X0 Y Z).
Qed.

(** Package the tensor and associator without choosing a unit. *)

(** 打包张量和结合子，无需选取单位。 *)

Definition EndoSemigroupalCat
  : SemigroupalCat
  := MakeSemigroupalCat (HomCat X X) _ _ _.

End SemigroupalEndomorphisms.

(** ** Units in a Bicategory

    Identity one-cells and the two unitors extend the same tensor. *)

(** ** 双范畴中的单位

    恒等一胞和两个单位子扩展同一张量。 *)

Section Endomorphisms.
Context (B : Bicat) (X : B).

Let T := comp1F X X X.

(** The bicategory left unitor is natural on the endohom category. *)

(** 双范畴左单位子在自同态范畴上自然。 *)

Program Definition EndoUnitorLN
  : AtLF T (𝟙₁ X) ⇒ IdF
  := MakeNat {|nt f := unitor_l f|} {|nat_naturality := _|}.
Next Obligation. exact (unitor_l_naturality f). Qed.

(** The bicategory right unitor is natural on the endohom category. *)

(** 双范畴右单位子在自同态范畴上自然。 *)

Program Definition EndoUnitorRN
  : AtRF T (𝟙₁ X) ⇒ IdF
  := MakeNat {|nt f := unitor_r f|} {|nat_naturality := _|}.
Next Obligation. exact (unitor_r_naturality f). Qed.

(** The identity cell and the two unitors supply the unit component. *)

(** 恒等胞腔与双范畴的左右单位子给出单位组件。 *)

Global Instance Endo_HasTensorUnitors
  : HasTensorUnitors (HomCat X X)
  := Bifct_HasTensorUnitors T (𝟙₁ X)
    (EndoUnitorLN; λ f, unitor_l_iso f)
    (EndoUnitorRN; λ f, unitor_r_iso f).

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
