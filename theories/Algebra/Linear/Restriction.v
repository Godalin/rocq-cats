From Cats Require Export
  Algebra.Linear.Presentation.

(** * Restriction of Scalars

    Along a ring map [f] from [R] to [S], an [S]-module becomes
    an [R]-module by letting [a] act as [f a]. The additive group
    of vectors stays fixed. On representations this is just
    precomposition with [RingMapF f]. *)

(** * 限制标量

    沿环同态 [f : RingMap R S]，让 [a] 通过 [f a] 作用，
    就把 [S] 上的模变成 [R] 上的模。向量的加法群保持不变。
    在表示的视角下，这就是与 [RingMapF f] 预复合。 *)

Section ScalarRestriction.
Context {R S : Ring} (f : RingMap R S).

Definition RestrictScalars (V : LModule S)
  : LModule R
  := ModuleOfRepresentation
      (MakeAdditiveFct _ _ (ModuleActionF V ∘F RingMapF f) _).

(** An [S]-linear map already commutes with every [f a]. *)

(** [S] 线性映射已经与每个 [f a] 的作用交换。 *)

#[program]
Definition RestrictLinear {V W : LModule S} (g : LinearMap V W)
  : LinearMap (RestrictScalars V) (RestrictScalars W)
  := LinearMapOfMagmaMap g {|map_scale := _|}.
Next Obligation. exact (map_scale (f := g) (f a) x). Qed.

(** Restriction preserves the underlying maps and their pointwise
    addition, so the functor is faithful and additive. *)

(** 限制标量保留底层映射及其逐点加法，因此所得函子忠实且加性。 *)

#[program]
Definition RestrictScalarsF
  : Fct (ModuleCat S) (ModuleCat R)
  := MakeFct
    {|fobj := RestrictScalars
    ; fmap _ _ := RestrictLinear
    ; isFct :=
      {|fmap_proper := _
      ; fmap_id := _
      ; fmap_comp := _
      |}
    |}.
Next Obligation. intros g h E x. apply E. Qed.
Next Obligation. intro x. reflexivity. Qed.
Next Obligation. intro x. reflexivity. Qed.

#[global]
Instance RestrictScalarsF_IsAdditiveF
  : IsAdditiveF RestrictScalarsF.
Proof. constructor. intros V W g h x. reflexivity. Qed.

Lemma restrict_scalars_faithful
  : is_faithful RestrictScalarsF.
Proof. intros V W g h E. exact E. Qed.

(** The ring map itself is linear from the regular [R]-module
    to the regular [S]-module with scalars restricted along [f]. *)

(** 限制正则 [S] 模的标量后，环同态 [f] 本身就是从正则 [R] 模
    到这个模的线性映射。 *)

#[program]
Definition RingMapLinear
  : LinearMap (RegularModule R) (RestrictScalars (RegularModule S))
  := LinearMapOfMagmaMap (ring_add_map f) {|map_scale := _|}.
Next Obligation. exact (map_bop (f := f) a x). Qed.

End ScalarRestriction.
