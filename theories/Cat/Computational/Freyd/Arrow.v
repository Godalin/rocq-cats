From Cats Require Export
  Cat.Computational.Freyd.Context
  Cat.Computational.Arrow.Core.
From Cats Require Import
  Cat.Monoidal.Cartesian.

Local Open Scope computation_scope.

(** * Reconstructing Computational Arrows

    Pure inclusion and the transported left action recover Arrow. The
    computation category is the actual value-indexed Freyd category, not
    an assertion about unused ambient objects. All laws reuse the general
    boundary equations, with no new coherence assumptions. *)

(** * 重建计算 Arrow

    纯嵌入及运输后的左作用恢复 Arrow。计算范畴为实际按值索引的 Freyd
    范畴，不主张涉及未使用的环境对象。全部定律复用一般边界方程，不增加
    相干假设。 *)

Section Reconstruction.
Context {C K : Cat} (F : FreydCat C K).
Let HF := hasFreyd F.
Let HT : HasTerminal C := @hasValueTerminal C K F HF.
Let HP : HasProduct C := @hasValueProduct C K F HF.
Local Existing Instances HF HT HP.
Let D
  : Cat
  := FreydComputations F.

(** The reconstructed action is conjugation by the selected tensor
    boundaries. Its witnesses and inverse boundary maps stay transparent. *)

(** 重建作用为沿选定张量边界的共轭，其见证及反向边界映射保持透明。 *)

Program Definition FreydArrow
  : @Arrow C D (CartCat_HasMonoidal (C := C))
  := MakeArrow (FreydPureF F)
    {|arrow_context X Y Z f := freyd_context F Z f
    ; arrow_context_proper X Y Z :=
        @fmap_proper _ _ _ _ (@isFct D D (FreydContextF F Z)) X Y
    ; arrow_context_comp X Y W Z g f :=
        @fmap_comp _ _ _ _ (@isFct D D (FreydContextF F Z)) X Y W g f
    |}.
Next Obligation.
  etransitivity; [exact (freyd_context_pure F Z f) |].
  pose proof (@cartesian_tensor_map C (MakeHasCart C HT HP)
    Z Z X Y id[Z] f) as H. symmetry in H.
  exact (@fmap_proper _ _ _ _ (@isFct C K F) _ _ _ _ H).
Qed.
Next Obligation.
  pose proof (freyd_context_natural F f h) as H.
  change (fmap (FreydPureF F)
      (tensor_map (IM := HasMonoidal_interchange CartCat_HasMonoidal) h id[Y])
        ∘ freyd_context F Z f
    ≈ freyd_context F W f ∘ fmap (FreydPureF F)
      (tensor_map (IM := HasMonoidal_interchange CartCat_HasMonoidal) h id[X])).
  etransitivity.
  - apply (@comp_proper D); [| reflexivity].
    exact (@fmap_proper C D _ _ (@isFct C D (FreydPureF F)) _ _ _ _
      (@cartesian_tensor_map C (MakeHasCart C HT HP) Z W Y Y h id[Y])).
  - etransitivity; [exact H |].
    apply (@comp_proper D); [reflexivity |].
    symmetry.
    exact (@fmap_proper C D _ _ (@isFct C D (FreydPureF F)) _ _ _ _
      (@cartesian_tensor_map C (MakeHasCart C HT HP) Z W X X h id[X])).
Qed.
Next Obligation. exact (freyd_context_unit F f). Qed.
Next Obligation. exact (freyd_context_assoc F Z W f). Qed.

End Reconstruction.
