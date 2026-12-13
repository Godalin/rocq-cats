From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural
  Cat.Adjunction.
From Cats Require Import
  Cat.Diagram.Core
  Cat.Limit.Core.

(** * Limits as Right Adjoints to the Diagonal

    Functoriality of the selected limits is derived from their universal
    properties. No separate coherence choices for limit maps are stored. *)

(** * 极限作为对角函子的右伴随

    选定极限的函子性由泛性质导出，不额外存储极限映射的相干选择。 *)

Section ChosenLimits.
Context {J C : Cat} `{HL : !HasLimitsOfShape C J}.

(** The universal-mediator operation as a respectful hom-setoid map. *)

(** 泛中介运算作为 Hom 广集间的保相等映射。 *)

Program Definition limit_lift_resp {X : @Ob C} {D : Fct J C}
  : @HomSet (FctCat J C) (ConstF J X) D →r HomSet X (lim D)
  := MakeFunS_resp {|resp_func := limit_lift|}.

(** The inverse hom correspondence sends an arrow to the precomposed limiting
    cone. *)

(** Hom 对应的逆将箭头送到预合成后的极限锥。 *)

Program Definition limit_cone_resp {X : @Ob C} {D : Fct J C}
  : HomSet X (lim D) →r @HomSet (FctCat J C) (ConstF J X) D
  := MakeFunS_resp {|resp_func f := πlim[D] ∘Cone f|}.
Next Obligation. intros f g H j. cbn. rewrite H. reflexivity. Defined.

(** The diagonal functor is left adjoint to the selected-limit functor. *)

(** 对角函子左伴随于选定极限函子。 *)

Definition LimAdj
  : Δ[J,C] ⊣ LimF.
Proof.
  refine (AdjOfHom Δ[J,C] LimF
    (λ X D, limit_lift_resp) (λ X D, limit_cone_resp) _ _ _ _).
  - intros X D κ. apply limit_β.
  - intros X D f. apply limit_η.
  - intros X Y D κ f.
    change (lim⟨ κ ∘Cone f ⟩ ≈ lim⟨ κ ⟩ ∘ f). apply limit_lift_comp.
  - intros X D E α κ.
    change (lim⟨ α ∘Nv κ ⟩ ≈ limit_map α ∘ lim⟨ κ ⟩). apply limit_lift_map.
Defined.

End ChosenLimits.

(** Conversely, the counit of a diagonal adjunction supplies limiting cones.
    This constructs chosen limits explicitly; it is not a global instance. *)

(** 反过来，对角伴随的余单位给出极限锥；选定极限通过显式构造获得，不注册为全局
    实例。 *)

Section DiagonalAdjunction.
Context {J C : Cat} {R : Fct (FctCat J C) C} (A : Δ[J,C] ⊣ R).

(** The counit of a diagonal adjunction selects a limit of one diagram. *)

(** 对角伴随的余单位为单个图式选择极限。 *)

Program Definition DiagAdjLim (D : Fct J C)
  : HasLimit C D
  :=
  {|Lim := R D
  ; limit_cone := adj_counit A D
  |}.
Next Obligation.
  intros X κ. exists (κ^♯[A]). refine {|this := _
                                      ; that := _
                                      |}.
  - intros j.
    exact (transitivity (symmetry (unadjunct_counit A (κ^♯[A]) j))
      (adj_β A κ j)).
  - intros f H. symmetry. apply (snd (adjunct_iff A κ f)).
    transitivity (adj_counit A D ∘Nv fmap Δ[J,C] f).
    + symmetry. exact H.
    + exact (symmetry (unadjunct_counit A f)).
Defined.

(** A right adjoint to the diagonal supplies limits of its entire shape. *)

(** 对角函子的右伴随给出该形状的全部选定极限。 *)

Program Definition DiagAdjLims
  : HasLimitsOfShape C J
  :=
  {|hasLimit := DiagAdjLim
  |}.

End DiagonalAdjunction.

(** Chosen limits of a shape correspond to a chosen right adjoint of its
    diagonal. *)

(** 某形状的选定极限与其对角函子的选定右伴随对应。 *)

Theorem limits_iff_diagonal_right_adjoint (J C : Cat)
  : HasLimitsOfShape C J ↔ ∃ R : Fct (FctCat J C) C, Δ[J,C] ⊣ R.
Proof.
  split.
  - intros HL. exists (@LimF J C HL). exact (@LimAdj J C HL).
  - intros [R A]. exact (DiagAdjLims A).
Defined.
