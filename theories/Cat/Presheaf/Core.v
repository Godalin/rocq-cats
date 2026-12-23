From Cats Require Import
  Cat.Core
  Cat.Functor.Core
  Cat.Natural.
From Cats.Set.Category Require Import
  Core
  Hom
  Lift.
From Cats Require Import Cat.Yoneda.

(** * The Category of Presheaves *)

(** * 预层范畴 *)

(** Presheaves are contravariant setoid-valued functors with natural
    transformations. *)

(** 预层是反变广集值函子，其态射为自然变换。 *)

Definition Psh (C : Cat) := FctCat (C^op) SetCat.

(** ** The Yoneda Embedding

    Fix a category [C]. Map its objects to contravariant representables and
    prove that the resulting presheaf embedding is fully faithful. *)

(** ** Yoneda 嵌入

    固定范畴 [C]，将对象映为反变可表函子，并证明得到的预层嵌入全忠实。 *)

Section YonedaEmbedding.
Context {C : Cat}.

(** The Yoneda embedding sends an object to its contravariant representable. *)

(** Yoneda 嵌入将对象送到其反变可表函子。 *)

Program Canonical Embedding
  : Fct C (Psh C)
  := MakeFct
    {|fobj := ℎ2F
    ; fmap X Y f := f _*N
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation. apply nt_comp_post_id. Qed.
Next Obligation. apply nt_comp_post_comp. Qed.

(** A natural transformation between representables is determined by its value
    on the identity. Keep the inverse transparent. *)

(** 可表函子之间的自然变换由其在恒等态射处的值决定；逆映射保持透明。 *)

Theorem embedding_hom_iso {X Y : C}
  : @is_iso SetCat _ _ (fmap_resp Embedding (X := X) (Y := Y)).
Proof.
  unshelve notypeclasses refine (MakeFunS_resp {|resp_func := _|}; _).
  - exact (λ α, α X id).
  - intros α β H. exact (H X id).
  - split.
    + intros f. exact (comp_id_r f).
    + intros α Z h. change (α X id ∘ h ≈ α Z h).
      transitivity (α Z (id ∘ h)).
      * symmetry. exact (nat_naturality α h id).
      * apply func_proper. apply comp_id_l.
Defined.

(** The Yoneda embedding is fully faithful by the representable hom
    correspondence. *)

(** 由可表函子的 Hom 对应，Yoneda 嵌入全忠实。 *)

Theorem embedding_fully_faithful
  : is_fully_faithful Embedding.
Proof.
  apply (snd (fct_fully_faithful_iff_hom_iso Embedding)).
  intros X Y. apply embedding_hom_iso.
Defined.

End YonedaEmbedding.

(** * Yoneda Embedding into Larger Value Universes *)

(** * 进入更大值宇宙的 Yoneda 嵌入 *)

(** Lift representables into an independently chosen pair of value universes.
    This covers small categories with large presheaves. *)

(** 将可表函子提升到独立选择的一对值宇宙；适用于小范畴上的较大预层。 *)

Program Definition RaisedEmbedding@{u p +} {C : Cat}
  : Fct C (FctCat (C^op) SetCat@{u p _ _})
  := MakeFct
    {|fobj X := LiftF ∘F Hom(-,X)
    ; fmap X Y f := LiftF ∘Nl f _*N
    ; isFct :=
        {|fmap_proper := _
        ; fmap_id := _
        ; fmap_comp := _
        |}
    |}.
Next Obligation.
  intros f g H Z [h].
  exact (Lift (comp_proper f g H h h (reflexivity h))).
Qed.
Next Obligation.
  intros Z [h]. exact (Lift (comp_id_l h)).
Qed.
Next Obligation.
  intros W [h]. exact (Lift (comp_assoc f g h)).
Qed.

(** Raising values preserves full faithfulness. Yoneda reconstruction gives
    fullness. Evaluation at the identity recovers the original arrow. *)

(** 提升值保持全忠实性；Yoneda 重构给出满性，恒等处求值恢复原箭头而给出忠实性。 *)

Theorem raised_embedding_fully_faithful@{u p +} {C : Cat}
  : is_fully_faithful
      (RaisedEmbedding : Fct C (FctCat (C^op) SetCat@{u p _ _})).
Proof.
  split.
  - intros X Y α. exists (lower (presheaf_yoneda_resp (X := X) α)).
    exact (presheaf_yoneda_η α).
  - intros X Y f g H.
    transitivity (f ∘ id). symmetry. apply comp_id_r.
    transitivity (g ∘ id).
    + exact (lower (H X (Lift id))).
    + apply comp_id_r.
Defined.
