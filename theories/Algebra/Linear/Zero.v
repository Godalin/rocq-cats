From Cats Require Export
  Algebra.Linear.Category
  Algebra.Group.Zero.

(** * The Zero Module

    Over any ring the singleton admits a unique scalar action.
    The outgoing map is the constant zero linear map. *)

(** * 零模

    对任意环，单点群上的数乘唯一。出射是取常值零的线性映射。 *)

Section ZeroModules.
Context (R : Ring).

Definition ZeroModule
  : LModule R
  := MakeLModule R TrivialAbGroup
    {|scale (_ : R) (_ : TrivialAbGroup) := tt
    ; scale_proper _ _ _ _ _ _ := tt
    ; scale_one _ := tt
    ; scale_mul _ _ _ := tt
    ; scale_add _ _ _ := tt
    ; scale_sum _ _ _ := tt
    |}.

Definition ZeroModule_zero
  : @is_zero_obj (ModuleCat R) ZeroModule.
Proof.
  split.
  - intro V.
    unshelve eexists (@LinearMapOfMagmaMap R ZeroModule V
      (fst TrivialMonoid_zero V).1 _).
    + constructor. intros. symmetry. apply scale_zero_r.
    + split; [exact I |]. intros f _ []. exact (linear_map_zero f).
  - intro V.
    unshelve eexists (@LinearMapOfMagmaMap R V ZeroModule
      (TrivialMagma_terminal V).1 _).
    + constructor. intros. exact tt.
    + split; [exact I |]. intros f _ x. exact tt.
Defined.

#[global]
Instance ModuleCat_HasZeroObj
  : HasZeroObj (ModuleCat R)
  := Build_HasZeroObj (ModuleCat R) ZeroModule ZeroModule_zero.

End ZeroModules.
