From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Coend.IndexReversal
  Cat.Diagram.Core
  Cat.Preorder
  Instance.Bool.Group
  Instance.Set.Core
  Instance.Set.Coend
  Instance.Set.End.

(** A complete wedge evaluates its supplied legs and uses the dinaturality
    component stored on those exact legs. *)

Section WedgeChoices.
Context {C D : Cat} (F : Fct ((C^op) ×C C) D) (W : D)
  (legs : WedgeLegs F W) (H K : IsWedge F W legs).

Let κ : Wedge F W := MakeWedge legs H.

Example wedge_evaluates (X : C)
  : κ X = legs X
  := eq_refl.

Example wedge_uses_its_component {X Y : C} (f : Hom X Y)
  : wedge_comm κ f = wedge_comm H f
  := eq_refl.

Fail Check (eq_refl : isWedge κ = K).

End WedgeChoices.

(** Generated ends and coends over a small index retain their computational
    witnesses, including descent after reversal of the index. *)

Module SetoidModel.
Definition C := CodiscreteCat@{Set Set Set Set} unit.
Definition D := SetCat@{Set Set _ _}.
Definition F : Fct ((C^op) ×C C) D := ConstF ((C^op) ×C C) BoolS.

Program Definition κ : Wedge F BoolS
  := MakeWedge (λ _, id_resp) {|wedge_comm := _|}.
Next Obligation. intros x. reflexivity. Qed.

Definition HE : HasEnd D F := SetCat_End C F.
#[local] Existing Instance HE.

Example end_lift_computes (b : bool)
  : (πend[F] tt) (end⟨κ⟩ b) = b.
Proof. reflexivity. Qed.

Definition μ : Cowedge F BoolS
  := CowedgeOf (F := F) (W := BoolS)
      (λ _, id_resp) (λ _ _ _ _, eq_refl).

Definition HC : HasCoend D F := SetCat_Coend C F.
#[local] Existing Instance HC.

Example coend_descent_computes (b : bool)
  : coend⟨μ⟩ (ιcoend[F] tt b) = b.
Proof. reflexivity. Qed.

Example reversed_descent_computes (b : bool)
  : @coend_desc (C^op) D (BifunctorIndexOpF F) CoendIndexOp _
      (cowedge_index_op μ)
      (@coend_cowedge (C^op) D (BifunctorIndexOpF F) CoendIndexOp tt b)
    = b.
Proof. reflexivity. Qed.

End SetoidModel.
