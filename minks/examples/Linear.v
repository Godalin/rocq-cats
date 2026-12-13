From Stdlib Require Import Utf8.
From Minks Require Import all.
From MinksExamples Require Import Algebra.

Set Universe Polymorphism.
Local Open Scope ring_scope.

(** * Modules and vector spaces

    A left action relates two independent setoids. Even for a ring acting
    on itself, the two base keys select different operations. On vectors
    [x * y] denotes the abelian group operation (addition). On scalars
    [a *[R] b] denotes ring multiplication. *)

Minks.Mixin HasScalarAction (R : Ring) (V : AbGroup)
  :=
  { scale : R → V → V
  ; scale_proper : ∀ a b x y, a ≈ b → x ≈ y → scale a x ≈ scale b y
  ; scale_one : ∀ x, scale 1[R] x ≈ x
  ; scale_mul : ∀ a b x, scale (a *[R] b) x ≈ scale a (scale b x)
  ; scale_add : ∀ a b x, scale (a +[R] b) x ≈ scale a x * scale b x
  ; scale_sum : ∀ a x y, scale a (x * y) ≈ scale a x * scale a y
  }.

(** The first base supplies the implicit view to the additive group.
    The scalar ring is selected explicitly. A bare export fixes both. *)

Minks.Struct LeftModule
  over vectors : AbGroup, scalars : Ring
  with  hasScalarAction : HasScalarAction [scalars, vectors]
  exports ModuleOn.

(** A vector space is a module whose existing scalar ring is a field.
    Expand just the two missing components of the field. *)

Minks.Struct VectorSpace
  extends LeftModule
  with  [scalarComm, scalarInverse] : IsField [scalars].

(** The field is recovered from the very ring used by the action. *)

Definition ScalarField (V : VectorSpace) : Field
  := FieldOfIsField (VectorSpace_scalars V)
       (MakeIsField _ (VectorSpace_scalarComm V) (VectorSpace_scalarInverse V)).

(** Multiplication gives the regular left module of a ring. The group
    operation on [RngAddGroup R] is the selected addition of [R]. *)

Program Definition RegularAction (R : Ring)
  : HasScalarAction R (RngAddGroup R)
  :=
  {|scale a x := a *[R] x
  ; scale_proper := @mul_proper _ _ (Ring_hasMul R)
  ; scale_one := @mul_unit_l _ _ _ _ (Ring_isUnitAt R)
  ; scale_mul := @mul_assoc _ _ _ (Ring_isSemigroup R)
  ; scale_add := mul_add_r R _ _ _
  ; scale_sum := mul_add_l R _ _ _
  |}.

Definition RegularModule (R : Ring) : LeftModule
  := MakeLeftModule (RngAddGroup R) R (RegularAction R).

(** Every field is a vector space over itself, with no second ring. *)

Definition SelfSpace (K : Field) : VectorSpace
  := VectorSpaceOfLeftModule (RegularModule K)
       (Field_isMulComm K) (Field_hasFieldInverse K).
